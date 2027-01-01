//! The postconditions written in Lean (`lean/LeanLift/Post.lean`): one definition per
//! function, which `lift verify` evaluates on the source's answers and the theorems of
//! `lift prove` state. The file's text is part of this binary, so both use the same.

use crate::leanrt::{self, Candidate, LeanEnv};
use crate::vectors::Vector;
use std::collections::HashMap;
use std::path::Path;

pub const LEAN: &str = include_str!("../lean/LeanLift/Post.lean");

/// What Lean said about the source's answers.
#[derive(Clone, Debug)]
pub struct Judged {
    /// The definition, `LeanLift.Post.<function>`.
    pub name: String,
    /// The first line of its doc comment.
    pub says: String,
    /// Input → does the source's answer satisfy it. An answer that is no number
    /// (`OVERFLOW`) has no entry.
    pub held: HashMap<String, bool>,
}

/// The doc line of `fn_name`'s definition and the number of its arguments, the result
/// included. `None` if the file defines nothing of that name.
fn find(fn_name: &str) -> Option<(&'static str, usize)> {
    let (before, after) = LEAN.split_once(&format!("\nabbrev {fn_name} ("))?;
    let doc = before[before.rfind("/--")? + 3..].lines().next()?;
    let binders = after.split_once(':')?.0;
    Some((doc.trim_end_matches("-/").trim(), binders.split_whitespace().count()))
}

pub fn exists(fn_name: &str) -> bool {
    find(fn_name).is_some()
}

/// Ask Lean whether each of the source's answers is right. `None` if `fn_name` has no
/// postcondition in Lean. Fails closed: an answer Lean says nothing about is an error.
pub fn judge(
    fn_name: &str,
    vectors: &[Vector],
    values: &HashMap<String, String>,
    work_dir: &Path,
) -> Result<Option<Judged>, String> {
    let Some((says, arity)) = find(fn_name) else { return Ok(None) };
    let name = format!("LeanLift.Post.{fn_name}");
    // One line per answer: the arguments, then the answer.
    let mut keys = Vec::new();
    let mut lines = Vec::new();
    for v in vectors {
        if let Some(r) = values.get(&v.key()).and_then(|r| r.parse().ok()) {
            keys.push(v.key());
            lines.push(Vector::new([&v.args[..], &[r]].concat()));
        }
    }
    let mut held = HashMap::new();
    if !lines.is_empty() {
        let runner = work_dir.join("Post.lean");
        std::fs::write(&runner, judge_source(&name, arity))
            .map_err(|e| format!("cannot write {}: {e}", runner.display()))?;
        let candidate = Candidate { runner, env: LeanEnv::Support("lean".into()) };
        let said = leanrt::run(&candidate, &lines, work_dir)
            .map_err(|e| format!("{name} could not be evaluated: {}", e.0))?;
        for (key, line) in keys.into_iter().zip(&lines) {
            let ok = match said.get(&line.key()).map(String::as_str) {
                Some("true") => true,
                Some("false") => false,
                other => return Err(format!("{name} on {}: expected true or false, got {other:?}", line.key())),
            };
            held.insert(key, ok);
        }
    }
    Ok(Some(Judged { name, says: says.to_string(), held }))
}

/// A Lean program that prints `<line> => true|false` for each line of numbers.
fn judge_source(name: &str, arity: usize) -> String {
    let xs: Vec<String> = (0..arity).map(|i| format!("x{i}")).collect();
    format!(
        "{LEAN}\ndef main : IO Unit := do\n  \
           let path := (← IO.getEnv \"LEANLIFT_VECTORS\").getD \"vectors.txt\"\n  \
           for line in (← IO.FS.lines path) do\n    \
             match (line.splitOn \" \").map String.toNat? with\n    \
             | [{}] => IO.println s!\"{{line}} => {{decide ({name} {})}}\"\n    \
             | _ => pure ()\n",
        xs.iter().map(|x| format!("some {x}")).collect::<Vec<_>>().join(", "),
        xs.join(" ")
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::examples;

    #[test]
    fn definitions_are_found_by_function_name() {
        assert_eq!(find("isqrt"), Some(("r·r ≤ n < (r+1)²", 2)));
        assert_eq!(find("bisect_sqrt"), Some(("lo·lo ≤ n < (lo+eps+1)²", 3)));
        assert_eq!(find("quantize_rne"), Some(("q representable, |q−n| ≤ ulp/2", 3)));
        assert_eq!(find("avg"), None);
        // The engine puts the text inside files of its own.
        assert!(!LEAN.lines().any(|l| l.starts_with("import") || l.starts_with("open")));
    }

    /// Every example about such a function takes the arguments in the same number, and
    /// its theorem, if it has one, states this definition and not a copy of it.
    #[test]
    fn proofs_state_the_shared_definition() {
        let mut stated = 0;
        for ex in examples::NAMES.iter().filter_map(|n| examples::lookup(n)) {
            let Some((_, arity)) = find(ex.fn_name) else {
                assert!(!ex.profile.judged_in_lean(), "{} has no postcondition in Lean", ex.name);
                continue;
            };
            assert!(ex.profile.judged_in_lean(), "{}", ex.name);
            assert_eq!(arity, ex.signature.args.len() + 1, "{}", ex.name);
            if let Some(frag) = ex.proof_frag {
                let text = std::fs::read_to_string(&frag).unwrap();
                let statement = text.split_once("\ntheorem ").unwrap().1.split_once(":= by").unwrap().0;
                let want = format!("⦃ r => LeanLift.Post.{} ", ex.fn_name);
                assert!(statement.contains(&want), "{}: {statement}", frag.display());
                stated += 1;
            }
        }
        assert_eq!(stated, 3);
    }
}
