//! `lift mutants <example>`: how good are the vectors?
//!
//! "Conformant on 752 vectors" says little if the vectors would also have passed a
//! wrong model. This plants one small error at a time in a model that passes, runs
//! the example's vectors against each, and reports how many are caught and which
//! are not. An error that slips through is a missing vector, or an edit that changes
//! no answer inside the input range; only a person can tell which.

use crate::compare::{self, FloatCompare};
use crate::domain::Inputs;
use crate::examples::Example;
use crate::jobs;
use crate::leanrt::{self, Candidate, LeanEnv, Limited};
use crate::oracle::Answers;
use crate::report::Verdict;
use crate::vectors::SEED;
use std::collections::HashSet;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Duration;

/// How long a planted error may run, given how long the real model took: it may loop
/// forever, and several run at once.
pub fn limit(model: Duration) -> Duration {
    Duration::from_secs(10) + 10 * model
}

/// One edited model.
#[derive(Clone, Debug, PartialEq)]
pub struct Mutant {
    pub line: usize,
    /// `old → new`, as in the source.
    pub edit: String,
    pub text: String,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fate {
    Caught,
    /// Crashed or still running at the limit: nobody would take it for correct, so
    /// it counts as caught, but the report says so.
    Died,
    /// Accepted like the real model.
    Slipped,
    /// Lean refuses it, so no vector is needed.
    NotLean,
}

// ---- Editing ---------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Debug)]
enum Kind {
    Word,
    Number,
    Symbol,
}

#[derive(Clone, Copy, Debug)]
struct Token<'a> {
    kind: Kind,
    at: usize,
    text: &'a str,
}

/// Longest first, so that `<` is never read out of `<<<` or `←` out of `<-`.
const SYMBOLS: [&str; 15] =
    ["<<<", ">>>", "&&&", "|||", ":=", "=>", "<-", "->", "<=", ">=", "==", "!=", "&&", "||", "++"];

/// The tokens of the model, comments left out.
fn tokens(src: &str) -> Vec<Token<'_>> {
    let mut out = Vec::new();
    let mut i = 0;
    while let Some(c) = src[i..].chars().next() {
        let rest = &src[i..];
        let word = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '.' | '!' | '?');
        let take = |f: &dyn Fn(char) -> bool| rest.find(|c| !f(c)).unwrap_or(rest.len());
        let (kind, len) = if rest.starts_with("--") {
            i += rest.find('\n').unwrap_or(rest.len());
            continue;
        } else if rest.starts_with("/-") {
            i += rest.find("-/").map_or(rest.len(), |e| e + 2);
            continue;
        } else if c.is_whitespace() {
            i += c.len_utf8();
            continue;
        } else if c.is_ascii_digit() {
            let whole = take(&|c| c.is_ascii_digit());
            let frac = rest[whole..].strip_prefix('.').map_or(0, |r| r.find(|c: char| !c.is_ascii_digit()).unwrap_or(r.len()));
            (Kind::Number, if frac > 0 { whole + 1 + frac } else { whole })
        } else if c.is_alphabetic() || c == '_' {
            (Kind::Word, take(&word))
        } else {
            (Kind::Symbol, SYMBOLS.iter().find(|s| rest.starts_with(**s)).map_or(c.len_utf8(), |s| s.len()))
        };
        out.push(Token { kind, at: i, text: &rest[..len] });
        i += len;
    }
    out
}

/// What each operator may become.
fn swaps(token: &str) -> &'static [&'static str] {
    match token {
        "UInt.add" => &["UInt.sub", "UInt.mul"],
        "UInt.sub" => &["UInt.add"],
        "UInt.mul" => &["UInt.add"],
        "UInt.div" => &["UInt.mul", "UInt.sub"],
        "+" => &["-"],
        "-" => &["+"],
        "*" => &["+"],
        "/" => &["*"],
        "<<<" => &[">>>"],
        ">>>" => &["<<<"],
        "&&&" => &["|||"],
        "|||" => &["&&&"],
        "&&" => &["||"],
        "||" => &["&&"],
        "≤" | "<=" => &["<", ">"],
        "<" => &["≤", "≥"],
        "≥" | ">=" => &[">", "<"],
        ">" => &["≥", "≤"],
        "=" => &["≠"],
        "==" => &["!="],
        "≠" => &["="],
        "!=" => &["=="],
        _ => &[],
    }
}

/// Every model that differs from `src` by one small edit inside the namespace
/// `Candidate`: another operator or comparison, a number one off, the operands of a
/// subtraction or division exchanged, one parameter in the place of another.
pub fn mutants(src: &str) -> Vec<Mutant> {
    let start = src.find("namespace Candidate").unwrap_or(0);
    let end = src.find("end Candidate").unwrap_or(src.len());
    let toks: Vec<Token> = tokens(&src[start..end]).into_iter().map(|t| Token { at: t.at + start, ..t }).collect();
    let mut seen = HashSet::from([src.to_string()]);
    let mut out = Vec::new();
    let mut edit = |from: usize, to: usize, new: String| {
        let text = format!("{}{new}{}", &src[..from], &src[to..]);
        if seen.insert(text.clone()) {
            let line = src[..from].matches('\n').count() + 1;
            out.push(Mutant { line, edit: format!("{} → {new}", &src[from..to]), text });
        }
    };
    // One token or one parenthesis from token `i`: an operand. Returns its last token.
    let operand = |i: usize| -> Option<usize> {
        if toks.get(i)?.text != "(" {
            return (toks[i].kind != Kind::Symbol).then_some(i);
        }
        let mut depth = 0;
        for (j, t) in toks.iter().enumerate().skip(i) {
            depth += (t.text == "(") as i32 - (t.text == ")") as i32;
            if depth == 0 {
                return Some(j);
            }
        }
        None
    };
    let stop = |i: usize| toks[i].at + toks[i].text.len();

    let mut params: Vec<Vec<&str>> = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        let t = toks[i];
        if t.text == "def" {
            // The header: names, and the groups of parameters of one type.
            params.clear();
            i += 1;
            while i < toks.len() && toks[i].text != ":=" {
                if toks[i].text == "(" {
                    let names = toks[i + 1..].iter().take_while(|t| t.kind == Kind::Word);
                    params.push(names.map(|t| t.text).collect());
                }
                i += 1;
            }
            i += 1;
            continue;
        }
        for new in swaps(t.text) {
            edit(t.at, stop(i), new.to_string());
        }
        // The two operands of a call `f a b`, as source ranges.
        let call = |i: usize| -> Option<(usize, usize, usize, usize)> {
            let a = operand(i + 1)?;
            let b = operand(a + 1)?;
            Some((toks[i + 1].at, stop(a), toks[a + 1].at, stop(b)))
        };
        match t.text {
            "UInt.le" | "UInt.ge" => {
                if let Some((a0, a1, b0, b1)) = call(i) {
                    let (a, b) = (&src[a0..a1], &src[b0..b1]);
                    let other = if t.text == "UInt.le" { "UInt.ge" } else { "UInt.le" };
                    edit(t.at, b1, format!("!({other} {a} {b})")); // ≤ to <, ≥ to >
                    edit(t.at, b1, format!("!({} {a} {b})", t.text)); // ≤ to >, ≥ to <
                }
            }
            "UInt.sub" | "UInt.div" => {
                if let Some((a0, a1, b0, b1)) = call(i) {
                    edit(t.at, b1, format!("{} {} {}", t.text, &src[b0..b1], &src[a0..a1]));
                }
            }
            _ => {}
        }
        match t.kind {
            Kind::Number if t.text.contains('.') => {
                let x: f64 = t.text.parse().unwrap_or(0.0);
                for y in [x + 1.0, x - 1.0] {
                    if y >= 0.0 {
                        edit(t.at, stop(i), format!("{y:?}"));
                    }
                }
            }
            Kind::Number => {
                if let Ok(n) = t.text.parse::<u64>() {
                    for m in [n.checked_add(1), n.checked_sub(1)].into_iter().flatten() {
                        edit(t.at, stop(i), m.to_string());
                    }
                }
            }
            Kind::Word => {
                for p in params.iter().filter(|g| g.contains(&t.text)).flatten() {
                    if *p != t.text {
                        edit(t.at, stop(i), p.to_string());
                    }
                }
            }
            Kind::Symbol => {}
        }
        i += 1;
    }
    out
}

// ---- Running ---------------------------------------------------------------

/// Run every mutant of the model at `runner` on the vectors, several at a time.
/// `answers` are the source's, which does not change; `limit` is for one mutant.
#[allow(clippy::too_many_arguments)]
pub fn run(
    ex: &Example,
    runner: &Path,
    lean_path: &Path,
    inputs: &Inputs,
    answers: &Answers,
    float: Option<FloatCompare>,
    limit: Duration,
    work: &Path,
) -> Result<Vec<(Mutant, Fate)>, String> {
    let src = std::fs::read_to_string(runner).map_err(|e| format!("cannot read {}: {e}", runner.display()))?;
    let all = mutants(&src);
    let next = AtomicUsize::new(0);
    let fates: Mutex<Vec<Option<Result<Fate, String>>>> = Mutex::new(vec![None; all.len()]);
    let threads = jobs::at_once(jobs::SMALL);
    std::thread::scope(|s| {
        for t in 0..threads {
            let (all, next, fates) = (&all, &next, &fates);
            s.spawn(move || {
                let dir = work.join(format!("mutants-{t}"));
                let _ = std::fs::create_dir_all(&dir);
                loop {
                    // The first thread never waits, so the work always ends.
                    while t > 0 && next.load(Ordering::Relaxed) < all.len() && !jobs::room(jobs::SMALL) {
                        std::thread::sleep(Duration::from_millis(200));
                    }
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    let Some(m) = all.get(i) else { break };
                    let fate = one(ex, m, lean_path, inputs, answers, float, limit, &dir);
                    fates.lock().unwrap()[i] = Some(fate);
                }
                let _ = std::fs::remove_dir_all(&dir);
            });
        }
    });
    let fates = fates.into_inner().unwrap();
    all.into_iter().zip(fates).map(|(m, f)| Ok((m, f.expect("every mutant was run")?))).collect()
}

#[allow(clippy::too_many_arguments)]
fn one(
    ex: &Example,
    m: &Mutant,
    lean_path: &Path,
    inputs: &Inputs,
    answers: &Answers,
    float: Option<FloatCompare>,
    limit: Duration,
    dir: &Path,
) -> Result<Fate, String> {
    let runner = dir.join("Mutant.lean");
    std::fs::write(&runner, &m.text).map_err(|e| format!("cannot write a mutant: {e}"))?;
    let candidate = Candidate { runner, env: LeanEnv::Support(lean_path.to_path_buf()) };
    Ok(match leanrt::run_limited(&candidate, &inputs.vectors, dir, limit)? {
        Limited::Refused => Fate::NotLean,
        Limited::Died => Fate::Died,
        Limited::Answers(lean) => {
            let cmp = compare::compare(&inputs.vectors, answers, &lean, ex.profile, float);
            if Verdict::assess(&cmp, SEED).accepted() { Fate::Slipped } else { Fate::Caught }
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn edits(body: &str) -> Vec<String> {
        mutants(&format!("namespace Candidate\n{body}\nend Candidate\n")).into_iter().map(|m| m.edit).collect()
    }

    #[test]
    fn one_small_edit_each() {
        let e = edits("def f (a b : U64) : Res U64 := do\n  if UInt.le a b then UInt.sub b a else UInt.ofNat 64 1");
        for want in [
            "UInt.le a b → !(UInt.ge a b)",
            "UInt.le a b → !(UInt.le a b)",
            "UInt.sub → UInt.add",
            "UInt.sub b a → UInt.sub a b",
            "1 → 0",
            "1 → 2",
            "a → b",
        ] {
            assert!(e.iter().any(|x| x == want), "no `{want}` in {e:?}");
        }
        let n = e.len();
        assert_eq!(e.iter().filter(|x| *x == "a → b").count(), 2, "{e:?}"); // two uses, not the header
        let texts: HashSet<String> = mutants("namespace Candidate\ndef f (a b : U64) := a + b\nend Candidate").into_iter().map(|m| m.text).collect();
        assert_eq!(texts.len(), 3); // +, a→b, b→a
        assert!(n > 10);
    }

    #[test]
    fn symbols_comments_and_the_rest_of_the_file_are_left_alone() {
        let src = "def g := 1 + 1\nnamespace Candidate\n/-- 1 + 1 -/\ndef f (x : Float) : Float :=\n  let y := x - 3.0 -- 2 + 2\n  (y <<< 1)\nend Candidate\ndef h := 1 + 1\n";
        let m = mutants(src);
        let e: Vec<(usize, &str)> = m.iter().map(|m| (m.line, m.edit.as_str())).collect();
        assert_eq!(
            e,
            [(5, "- → +"), (5, "3.0 → 4.0"), (5, "3.0 → 2.0"), (6, "<<< → >>>"), (6, "1 → 2"), (6, "1 → 0")]
        );
        assert!(m.iter().all(|m| m.text.starts_with("def g := 1 + 1\n") && m.text.ends_with("def h := 1 + 1\n")));
    }

    #[test]
    fn nested_operands_are_taken_whole() {
        let e = edits("def f (a b : U64) : Res U64 := UInt.div (UInt.lit (2)) b");
        assert!(e.iter().any(|x| x == "UInt.div (UInt.lit (2)) b → UInt.div b (UInt.lit (2))"), "{e:?}");
    }
}
