//! `lift propose` — a model writes Lean proofs, the kernel decides (L3 "by agent",
//! SPEC §8 `repair(candidate, ProofGoal)`, docs/PLAN-proofs.md §I.2).
//!
//! The theorem statement is fixed: it comes from a file, and the model is asked
//! only for the text after `:=`. Each attempt goes through four steps, and the
//! first that fails is what the model hears next:
//!
//!   1. extract   the proof from the reply (fences, thinking, a restated theorem);
//!   2. parse     it must be ONE term with no banned token (`ProofGate parse`);
//!   3. elaborate Lean compiles `theorem T … :=` + the body, under a time limit;
//!   4. verify    a separate process compares the result with the repository's own
//!                statement and re-checks it in the kernel (`ProofGate verify`).
//!
//! Goals come from `goals.toml` manifests, which say where each goal is from and
//! whether it is public or private. Private manifests live outside this checkout
//! and so does everything written about them. See docs/PROPOSE.md.

use crate::frontend;
use crate::gate::{self, Native};
use crate::harness::{self, Lane};
use crate::loaded::{Loaded, Said};
use crate::models::toml;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{exit, Command, Stdio};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

// ─── Goals ──────────────────────────────────────────────────────────────────

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Visibility {
    Public,
    Private,
}

impl Visibility {
    fn name(self) -> &'static str {
        match self {
            Visibility::Public => "public",
            Visibility::Private => "private",
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Env {
    /// The source file compiles on its own with core Lean.
    Core,
    /// The source is a fragment over a def that Charon + Aeneas extract.
    Aeneas { crate_dir: PathBuf, entry: String },
}

#[derive(Clone, Debug)]
pub struct Goal {
    pub id: String,
    pub tier: u8,
    pub visibility: Visibility,
    pub repo: String,
    pub env: Env,
    pub source: PathBuf,
    pub theorem: String,
    /// The published goal this one is a fresh variant of (memorization check).
    pub twin_of: Option<String>,
}

/// Read a manifest. `visibility` and `repo` are required and hold for the whole
/// file, so one folder is never half public. A private manifest inside
/// `checkout` is an error: it would be one `git add` away from being published.
pub fn load_manifest(path: &Path, checkout: &Path) -> Result<Vec<Goal>, String> {
    let at = |e: String| format!("{}: {e}", path.display());
    let text = fs::read_to_string(path).map_err(|e| at(e.to_string()))?;
    let doc = toml::parse(&text).map_err(&at)?;
    let top = |k: &str| -> Result<Option<String>, String> {
        doc.scalar(k).map(|v| v.as_str(k).map(str::to_string)).transpose().map_err(&at)
    };
    let visibility = match top("visibility")?.as_deref() {
        Some("public") => Visibility::Public,
        Some("private") => Visibility::Private,
        Some(v) => return Err(at(format!("visibility must be public or private, found `{v}`"))),
        None => return Err(at("missing `visibility = \"public\"` or `\"private\"`".into())),
    };
    let repo = top("repo")?.ok_or_else(|| at("missing `repo` (where these goals come from)".into()))?;
    let dir = path.canonicalize().map_err(|e| at(e.to_string()))?;
    let dir = dir.parent().unwrap_or(Path::new("/")).to_path_buf();
    if visibility == Visibility::Private && inside(&dir, checkout) {
        return Err(at("private goals must live outside the leanlift checkout".into()));
    }
    let root = dir.join(top("root")?.unwrap_or_else(|| ".".into()));

    let mut goals = Vec::new();
    for t in doc.table("goal") {
        let get = |k: &str| -> Result<Option<String>, String> {
            t.get(k).map(|v| v.as_str(k).map(str::to_string)).transpose().map_err(&at)
        };
        let id = get("id")?.ok_or_else(|| at("a goal has no `id`".into()))?;
        let need = |k: &str| get(k)?.ok_or_else(|| at(format!("goal `{id}`: missing `{k}`")));
        if !id.chars().all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_') {
            return Err(at(format!("goal id `{id}`: use letters, digits, `-` and `_`")));
        }
        let env = match need("env")?.as_str() {
            "core" => Env::Core,
            "aeneas" => Env::Aeneas { crate_dir: root.join(need("crate")?), entry: need("entry")? },
            e => return Err(at(format!("goal `{id}`: env must be core or aeneas, found `{e}`"))),
        };
        goals.push(Goal {
            tier: need("tier")?.parse().map_err(|_| at(format!("goal `{id}`: tier is a number")))?,
            visibility,
            repo: repo.clone(),
            env,
            source: root.join(need("source")?),
            theorem: need("theorem")?,
            twin_of: get("twin_of")?,
            id,
        });
    }
    Ok(goals)
}

/// `p`, which need not exist yet, as an absolute path without links or `..`.
fn absolute(p: &Path) -> PathBuf {
    let mut base = std::env::current_dir().unwrap_or_default().join(p);
    let mut tail = Vec::new();
    loop {
        if let Ok(c) = base.canonicalize() {
            return tail.iter().rev().fold(c, |a: PathBuf, t| a.join(t));
        }
        match (base.file_name().map(|n| n.to_os_string()), base.parent()) {
            (Some(n), Some(up)) => {
                tail.push(n);
                base = up.to_path_buf();
            }
            _ => return p.to_path_buf(),
        }
    }
}

/// Is `p` inside `checkout`, or inside any other copy of this repository (a second
/// clone, a worktree, a folder that was moved after the build)?
pub fn inside(p: &Path, checkout: &Path) -> bool {
    let p = absolute(p);
    let is_leanlift = |d: &Path| {
        fs::read_to_string(d.join("Cargo.toml"))
            .is_ok_and(|t| t.lines().any(|l| l.trim() == "name = \"leanlift\""))
    };
    p.starts_with(absolute(checkout)) || p.ancestors().any(is_leanlift)
}

// ─── Splitting a Lean file around one theorem ───────────────────────────────

/// A theorem cut out of its file.
#[derive(Debug, Clone, PartialEq)]
pub struct Split {
    /// Everything before it, comments removed (they can give the proof away).
    pub context: String,
    /// `set_option … in` lines that belong to it.
    pub options: String,
    /// `theorem T … :=`
    pub head: String,
    /// The repository's own proof. Never shown to the model.
    pub body: String,
}

/// Remove `--` and nested `/- -/` comments, leaving string literals alone.
pub fn strip_comments(s: &str) -> String {
    let c: Vec<char> = s.chars().collect();
    let (mut out, mut i, mut depth, mut in_str) = (String::new(), 0, 0usize, false);
    while i < c.len() {
        let two = (c[i], c.get(i + 1).copied().unwrap_or(' '));
        if depth == 0 && in_str {
            out.push(c[i]);
            if c[i] == '\\' && i + 1 < c.len() {
                i += 1;
                out.push(c[i]);
            } else if c[i] == '"' {
                in_str = false;
            }
            i += 1;
        } else if two == ('/', '-') {
            depth += 1;
            i += 2;
        } else if depth > 0 && two == ('-', '/') {
            depth -= 1;
            i += 2;
        } else if depth > 0 {
            i += 1;
        } else if two == ('-', '-') {
            while i < c.len() && c[i] != '\n' {
                i += 1;
            }
        } else {
            in_str = c[i] == '"';
            out.push(c[i]);
            i += 1;
        }
    }
    // Drop the trailing blanks and the runs of empty lines that are left.
    let mut text = String::new();
    let mut blank = true;
    for l in out.lines().map(str::trim_end) {
        if l.is_empty() && blank {
            continue;
        }
        blank = l.is_empty();
        text.push_str(l);
        text.push('\n');
    }
    text
}

/// The name a line declares, if it opens a theorem at column 0.
fn theorem_name(line: &str) -> Option<&str> {
    let rest = line.strip_prefix("theorem ")?.trim_start();
    Some(rest.split(|c: char| c.is_whitespace() || "({[:".contains(c)).next().unwrap_or(""))
}

/// Byte offset of the `:=` that separates a statement from its proof: the first
/// one outside brackets.
fn proof_sep(decl: &str) -> Option<usize> {
    let mut depth = 0i32;
    for (i, ch) in decl.char_indices() {
        match ch {
            '(' | '{' | '[' | '⟨' | '⦃' => depth += 1,
            ')' | '}' | ']' | '⟩' | '⦄' => depth -= 1,
            ':' if depth == 0 && decl[i..].starts_with(":=") => return Some(i),
            _ => {}
        }
    }
    None
}

/// Line range of the declaration that starts at `start`: up to the next
/// non-empty line at column 0.
fn decl_end(lines: &[&str], start: usize) -> usize {
    (start + 1..lines.len())
        .find(|&i| lines[i].chars().next().is_some_and(|c| !c.is_whitespace()))
        .unwrap_or(lines.len())
}

pub fn split_theorem(src: &str, name: &str) -> Result<Split, String> {
    let text = strip_comments(src);
    let lines: Vec<&str> = text.lines().collect();
    let hits: Vec<usize> =
        (0..lines.len()).filter(|&i| theorem_name(lines[i]) == Some(name)).collect();
    let [start] = hits[..] else {
        return Err(format!("found {} theorems named `{name}`, expected one", hits.len()));
    };
    let mut first = start;
    while first > 0 && lines[first - 1].starts_with("set_option ") && lines[first - 1].ends_with(" in")
    {
        first -= 1;
    }
    let decl = lines[start..decl_end(&lines, start)].join("\n");
    let sep = proof_sep(&decl).ok_or_else(|| format!("`{name}` has no `:=`"))?;
    Ok(Split {
        context: lines[..first].join("\n") + "\n",
        options: lines[first..start].iter().map(|l| format!("{l}\n")).collect(),
        head: format!("{} :=", decl[..sep].trim_end()),
        body: decl[sep + 2..].trim_matches('\n').trim_end().to_string(),
    })
}

/// The `open`/`namespace`/`universe`/`variable` lines still in force at the end
/// of `context`, and the namespace itself.
pub fn scope_of(context: &str) -> (String, String) {
    let mut stack: Vec<Vec<String>> = vec![vec![]];
    let mut ns: Vec<Option<String>> = Vec::new();
    for l in context.lines() {
        let mut w = l.split_whitespace();
        match (if l.starts_with(char::is_whitespace) { None } else { w.next() }, w.next()) {
            (Some("namespace"), Some(n)) => {
                stack.push(vec![l.to_string()]);
                ns.push(Some(n.to_string()));
            }
            (Some("section"), _) => {
                stack.push(vec![l.to_string()]);
                ns.push(None);
            }
            (Some("end"), _) if stack.len() > 1 => {
                stack.pop();
                ns.pop();
            }
            (Some("open" | "universe" | "variable"), _) if !l.ends_with(" in") => {
                stack.last_mut().unwrap().push(l.to_string())
            }
            _ => {}
        }
    }
    let scope = stack.concat().iter().map(|l| format!("{l}\n")).collect();
    (scope, ns.into_iter().flatten().collect::<Vec<_>>().join("."))
}

/// The context as the model sees it: earlier theorems keep their statement and
/// lose their proof, so a neighbour's proof cannot be copied.
pub fn hide_proofs(context: &str) -> String {
    let lines: Vec<&str> = context.lines().collect();
    let (mut out, mut i) = (String::new(), 0);
    while i < lines.len() {
        let end = if theorem_name(lines[i]).is_some() { decl_end(&lines, i) } else { i + 1 };
        let decl = lines[i..end].join("\n");
        match theorem_name(lines[i]).and_then(|_| proof_sep(&decl)) {
            Some(sep) => out.push_str(&format!("{} := …\n", decl[..sep].trim_end())),
            None => out.push_str(&(decl + "\n")),
        }
        i = end;
    }
    out
}

// ─── The model's side: prompt and reply ─────────────────────────────────────

const RULES: &str = "\
Reply with ONE code block that holds only the proof: the text that goes after `:=`, \
starting with `by`.
The statement is fixed. Do not change or repeat it, and add no other declaration.
Not allowed: sorry, admit, native_decide, bv_decide, new axioms, set_option, run_tac.
A separate program checks the proof in the Lean kernel; nothing else counts.";

const CORE_NOTES: &str = "\
Environment: Lean 4 core only. There is no Mathlib: use `omega`, `simp`, `decide`, \
`induction`, `cases`, `rcases`, `obtain`, `exact`, `constructor`, and core `Nat` lemmas.";

/// General tactics only: nothing here names an invariant or a lemma of one goal.
const AENEAS_NOTES: &str = "\
Environment: Lean 4 with Mathlib and the Aeneas library. The definitions were extracted \
from Rust. Machine integers are `Std.U32`, `Std.U64` (`x.val : Nat`), every operation returns \
a `Result`, and `f x ⦃ r => P r ⦄` means: f x succeeds with some r, and P r holds.
- `unfold f`, then `step as ⟨x, hx⟩` (older name `progress as`) advances one operation and \
gives its specification as hx; it leaves a side goal when it cannot show that there is no overflow.
- `split` / `split_ifs with h` for an `if`; `scalar_tac` for linear facts about machine \
integers; `omega` for Nat.
- `simp only [Aeneas.Std.WP.spec_ok]` turns `ok v ⦃ r => P r ⦄` into `P v`.
- A Rust loop is `loop body init`. `apply loop.spec_decr_nat (measure := fun s => …) \
(inv := fun s => …)` leaves one goal for the body (it keeps inv and lowers the measure, or \
finishes with the postcondition) and one for the initial state. Use `simp only [f_loop.body]` \
to open the body.";

pub fn first_prompt(env: &Env, context: &str, sp: &Split) -> String {
    format!(
        "Prove this Lean 4 theorem.\n\n{RULES}\n\n{}\n\nAlready in scope (`…` marks a proof that \
         is left out):\n```lean\n{}```\n\nTheorem:\n```lean\n{}{}\n```\n",
        if *env == Env::Core { CORE_NOTES } else { AENEAS_NOTES },
        context,
        sp.options,
        sp.head
    )
}

/// One failed attempt, as the model hears about it.
pub struct Failure {
    pub stage: Stage,
    pub proof: String,
    pub message: String,
}

pub fn repair_prompt(first: &str, attempt: usize, max: usize, last: &Failure, again: bool) -> String {
    let same = if again {
        "You have sent this same proof before. Take a different approach.\n\n"
    } else {
        ""
    };
    format!(
        "{first}\nThis is attempt {attempt} of {max}. Your last proof was rejected ({}).\n\n{same}\
         Your last proof (line 1 is its first line):\n```lean\n{}\n```\n\nWhat Lean said:\n{}\n\n\
         Send the whole corrected proof.\n",
        last.stage.name(),
        last.proof,
        last.message
    )
}

/// The proof in a model's reply, or `None` if there is none. A restated theorem
/// is cut off at its `:=`: the proof is checked against our statement anyway.
pub fn extract_proof(reply: &str, theorem: &str) -> Option<String> {
    let text = harness::strip_thinking(&harness::strip_ansi(reply));
    let blocks = harness::fenced_blocks(&text);
    let pick = if blocks.is_empty() {
        // Without a code block, take the text only if it is a proof and not prose.
        let t = text.trim_start();
        let proof = t.starts_with("by") || t.starts_with(":=") || t.starts_with("theorem ");
        proof.then(|| t.to_string())?
    } else {
        blocks.into_iter().rev().find(|b| !b.trim().is_empty())?
    };
    let lines: Vec<&str> = pick.lines().collect();
    let body = match lines.iter().position(|l| theorem_name(l.trim_start()) == Some(theorem)) {
        Some(i) => {
            let decl = lines[i..].join("\n");
            decl[proof_sep(&decl)? + 2..].to_string()
        }
        None => {
            let t = pick.trim_start_matches(['\n', '\r']);
            t.trim_start().strip_prefix(":=").map_or(t.to_string(), str::to_string)
        }
    };
    let body = body.trim_matches('\n').trim_end();
    // `by` on the first line may carry the indentation of a longer line.
    let body = if body.trim_start().starts_with("by") { body.trim_start() } else { body };
    (!body.trim().is_empty()).then(|| body.to_string())
}

/// Tactics sent without the leading `by`.
fn with_by(body: &str) -> String {
    format!("by\n{}", body.lines().map(|l| format!("  {l}")).collect::<Vec<_>>().join("\n"))
}

// ─── The kernel's side ──────────────────────────────────────────────────────

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stage {
    NoProof,
    Parse,
    Banned,
    Elaborate,
    Timeout,
    Verify,
    Proved,
}

impl Stage {
    fn name(self) -> &'static str {
        match self {
            Stage::NoProof => "no proof in the reply",
            Stage::Parse => "not one complete proof",
            Stage::Banned => "uses something not allowed",
            Stage::Elaborate => "Lean error",
            Stage::Timeout => "time limit",
            Stage::Verify => "final check",
            Stage::Proved => "proved",
        }
    }
}

/// How to start Lean, and where its modules are.
#[derive(Clone)]
pub struct LeanCmd {
    /// `["lean"]`, or `["lake", "env", "lean"]` if asking Lake once did not work.
    argv: Vec<String>,
    /// What `lake env` sets, with [`HERE`] for the goal's folder.
    vars: Vec<(String, String)>,
    /// Directory to start it in (Aeneas's `backends/lean`, which pins the toolchain).
    cwd: Option<PathBuf>,
    gate: PathBuf,
    /// The gate as a program; `None` interprets it.
    native: Option<Native>,
    /// `lean/Rehearse.lean` as a program; `None` does without.
    rehearse: Option<Native>,
    timeout: Duration,
    /// Command prefix for the one step that elaborates a model's text.
    sandbox: Vec<String>,
}

/// Stands for a goal's folder in what Lake is asked.
const HERE: &str = "/leanlift-goal-folder";

/// The environment `lake env` gives a program in `cwd`. Lake reads the configuration of
/// every package each time, about as long as a check takes, so it is asked once.
fn lake_env(cwd: &Path) -> Option<&'static Vec<(String, String)>> {
    static VARS: OnceLock<Option<Vec<(String, String)>>> = OnceLock::new();
    VARS.get_or_init(|| {
        let out = Command::new("lake").args(["env", "env", "-0"]).current_dir(cwd).env("LEAN_PATH", HERE)
            .stdin(Stdio::null()).output().ok().filter(|o| o.status.success())?;
        let text = String::from_utf8(out.stdout).ok()?;
        let vars: Vec<(String, String)> = text.split('\0').filter_map(|l| l.split_once('='))
            .filter(|(k, v)| std::env::var(k).ok().as_deref() != Some(*v))
            .map(|(k, v)| (k.to_string(), v.to_string())).collect();
        let has = |k: &str, part: &str| vars.iter().any(|(n, v)| n == k && v.contains(part));
        (has("LEAN_PATH", HERE) && has("LEAN", "")).then_some(vars)
    }).as_ref()
}

impl LeanCmd {
    fn new(env: &Env, gate: &Path, timeout: Duration) -> Result<LeanCmd, String> {
        let words = |s: &str| s.split_whitespace().map(str::to_string).collect::<Vec<_>>();
        let cwd = (*env != Env::Core).then(|| frontend::aeneas_install().join("backends/lean"));
        let vars = cwd.as_deref().and_then(lake_env).cloned().unwrap_or_default();
        let argv = match (env, vars.iter().find(|(k, _)| k == "LEAN")) {
            (Env::Core, _) => words("lean"),
            (_, Some((_, lean))) => vec![lean.clone()],
            _ => words("lake env lean"),
        };
        let gate = gate.canonicalize().map_err(|e| format!("{}: {e}", gate.display()))?;
        let start = || {
            let mut c = Command::new(&argv[0]);
            c.args(&argv[1..]).current_dir(cwd.as_deref().unwrap_or(Path::new(".")));
            c
        };
        let native = gate::native(&gate, &[], &start);
        let rehearse = native.as_ref().and_then(|_| gate::native(&gate.with_file_name("Rehearse.lean"), &[], &start));
        Ok(LeanCmd { argv, vars, cwd, gate, native, rehearse, timeout, sandbox: words(&std::env::var("LEANLIFT_SANDBOX").unwrap_or_default()) })
    }

    /// Run Lean; `Ok(None)` means it ran out of time and was killed.
    fn run(&self, dir: &Path, sandbox: bool, args: &[&str]) -> Result<Option<(i32, String)>, String> {
        let prefix: &[String] = if sandbox { &self.sandbox } else { &[] };
        let mut c = Command::new(prefix.iter().chain(&self.argv).next().unwrap());
        c.args(prefix.iter().chain(&self.argv).skip(1)).args(args);
        self.finish(c, dir)
    }

    /// The folder and environment of everything that is started for a goal.
    fn place(&self, c: &mut Command, dir: &Path) {
        let here = dir.to_string_lossy();
        c.current_dir(self.cwd.as_deref().unwrap_or(dir))
            .env("LEAN_PATH", dir)
            .envs(self.vars.iter().map(|(k, v)| (k, v.replace(HERE, &here))));
    }

    fn finish(&self, mut c: Command, dir: &Path) -> Result<Option<(i32, String)>, String> {
        use std::os::unix::process::CommandExt;
        let log = dir.join("lean.out");
        let out = fs::File::create(&log).map_err(|e| format!("{}: {e}", log.display()))?;
        let err = out.try_clone().map_err(|e| e.to_string())?;
        self.place(&mut c, dir);
        let mut child = c
            .stdin(Stdio::null())
            .stdout(out)
            .stderr(err)
            .process_group(0) // so that `lake env`'s own child dies with it
            .spawn()
            .map_err(|e| format!("cannot start {:?}: {e}", c.get_program()))?;
        let start = Instant::now();
        loop {
            if let Some(st) = child.try_wait().map_err(|e| e.to_string())? {
                let text = fs::read(&log).map_err(|e| e.to_string())?;
                return Ok(Some((st.code().unwrap_or(-1), String::from_utf8_lossy(&text).into_owned())));
            }
            if start.elapsed() > self.timeout {
                let _ = Command::new("kill").args(["-KILL", "--", &format!("-{}", child.id())]).status();
                let _ = child.wait();
                return Ok(None);
            }
            std::thread::sleep(Duration::from_millis(5));
        }
    }

    fn gate(&self, dir: &Path, args: &[&str]) -> Result<Result<String, String>, String> {
        let ran = match &self.native {
            Some(n) => {
                let mut c = n.command();
                c.args(args);
                self.finish(c, dir)?
            }
            None => {
                let gate = self.gate.to_string_lossy();
                self.run(dir, false, &[&["--run", &gate], args].concat())?
            }
        };
        let Some((code, text)) = ran else {
            return Ok(Err(format!("time: the check was stopped after {} seconds", self.timeout.as_secs())));
        };
        gate_says(&text).ok_or_else(|| format!("the proof check failed to run (exit {code}):\n{text}"))
    }
}

fn gate_says(text: &str) -> Option<Result<String, String>> {
    if let Some(ok) = text.lines().find_map(|l| l.strip_prefix("GATE ok")) {
        return Some(Ok(ok.trim().to_string()));
    }
    let i = text.find("GATE reject ")?;
    Some(Err(text[i + "GATE reject ".len()..].trim().to_string()))
}

/// The programs that have this goal's context loaded. They save the import, which is most
/// of an attempt when the context brings Mathlib. Neither can accept a proof.
#[derive(Default)]
struct Kept {
    /// `ProofGate parser`, which never elaborates a model's text.
    parser: Option<Loaded>,
    /// `Rehearse`, which does, in the sandbox if there is one.
    rehearse: Option<Loaded>,
}

/// A goal with its context compiled, ready for attempts.
pub struct Ready {
    dir: PathBuf,
    lean: LeanCmd,
    /// `None`: there is one attempt and it should pass, so loading would not pay.
    kept: Option<RefCell<Kept>>,
    scope: String,
    full_name: String,
    split: Split,
    first: String,
}

/// Module name of the compiled context (one fixed name, one directory per goal).
const CTX: &str = "LeanLiftCtx";

impl Ready {
    /// `text` is the whole source: for an Aeneas goal, header + extracted def + fragment.
    fn new(goal: &Goal, text: &str, dir: &Path, lean: LeanCmd, keep: bool) -> Result<Ready, String> {
        let split = split_theorem(text, &goal.theorem)?;
        fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let dir = dir.canonicalize().map_err(|e| e.to_string())?;
        let (scope, ns) = scope_of(&split.context);
        let first = first_prompt(&goal.env, &hide_proofs(&split.context), &split);
        let full_name =
            if ns.is_empty() { goal.theorem.clone() } else { format!("{ns}.{}", goal.theorem) };
        let kept = keep.then(RefCell::default);
        let r = Ready { dir, lean, kept, scope, full_name, split, first };
        r.write("prompt.txt", &r.first)?;
        r.write(&format!("{CTX}.lean"), &r.split.context)?;
        r.compile(CTX, "the context")?;
        r.write("Scope.lean", &r.scope)?;
        r.write("Ref.lean", &r.file("by sorry"))?;
        r.load();
        r.compile("Ref", "the statement")?;
        Ok(r)
    }

    /// Start the kept programs that are not running; they load while other work goes on.
    fn load(&self) {
        let (Some(kept), Some(gate)) = (&self.kept, &self.lean.native) else { return };
        let mut kept = kept.borrow_mut();
        if kept.parser.is_none() {
            let mut c = gate.command();
            c.args(["parser", CTX, &self.path("Scope.lean")]);
            self.lean.place(&mut c, &self.dir);
            kept.parser = Loaded::start(c);
        }
        if let (None, Some(n)) = (&kept.rehearse, &self.lean.rehearse) {
            let mut c = n.command_after(&self.lean.sandbox);
            c.arg(CTX);
            self.lean.place(&mut c, &self.dir);
            kept.rehearse = Loaded::start(c);
        }
    }

    /// What the loaded parser says about `body`. `None`: ask a new one.
    fn parse_loaded(&self, body: &str) -> Option<Result<String, String>> {
        let mut kept = self.kept.as_ref()?.borrow_mut();
        let said = kept.parser.as_mut()?.ask(body, self.lean.timeout);
        let Said::Done(text, _) = said else { kept.parser = None; return None };
        gate_says(&text)
    }

    /// Why the loaded Lean refuses `src`. `None`: it does not, or could not be asked.
    fn refused_loaded(&self, src: &str) -> Option<(Stage, String)> {
        let mut kept = self.kept.as_ref()?.borrow_mut();
        match kept.rehearse.as_mut()?.ask(src, self.lean.timeout) {
            Said::Done(_, v) if v == "ok" => None,
            Said::Done(_, v) if v == "errors" => Some((Stage::Elaborate, fs::read_to_string(format!("{src}.said")).ok()?)),
            Said::TimedOut => { kept.rehearse = None; Some((Stage::Timeout, String::new())) }
            _ => { kept.rehearse = None; None }
        }
    }

    fn path(&self, f: &str) -> String {
        self.dir.join(f).to_string_lossy().into_owned()
    }

    fn write(&self, f: &str, text: &str) -> Result<(), String> {
        fs::write(self.dir.join(f), text).map_err(|e| format!("{}: {e}", self.path(f)))
    }

    /// `-R`: Lean wants a module's source under its root, and it is not started here.
    fn compile(&self, module: &str, what: &str) -> Result<(), String> {
        let (o, src) = (self.path(&format!("{module}.olean")), self.path(&format!("{module}.lean")));
        match self.lean.run(&self.dir, false, &["-R", &self.path(""), "-o", &o, &src])? {
            Some((0, _)) => Ok(()),
            Some((_, text)) => Err(format!("{what} does not compile:\n{text}")),
            None => Err(format!("{what} ran out of time")),
        }
    }

    /// The theorem with `body`, as its own module on top of the context. The body
    /// starts on a new line so that its columns match what `parse` saw.
    fn file(&self, body: &str) -> String {
        format!("import {CTX}\n{}{}{}\n{body}\n", self.scope, self.split.options, self.split.head)
    }

    /// Put one proof through parse, elaborate and verify.
    fn check(&self, proof: &str) -> Result<(Stage, String), String> {
        self.write("body.txt", proof)?;
        let (scope, body) = (self.path("Scope.lean"), self.path("body.txt"));
        self.load();
        let parsed = match self.parse_loaded(&body) {
            Some(r) => r,
            None => self.lean.gate(&self.dir, &["parse", CTX, &scope, &body])?,
        };
        if let Err(why) = parsed {
            let stage = if why.starts_with("banned:") { Stage::Banned } else { Stage::Parse };
            return Ok((stage, why));
        }
        let text = self.file(proof);
        self.write("Prop.lean", &text)?;
        let (olean, src) = (self.path("Prop.olean"), self.path("Prop.lean"));
        let _ = fs::remove_file(&olean); // never verify an earlier attempt's result
        // The loaded Lean can only refuse. What it lets through starts again from nothing.
        let refused = match self.refused_loaded(&src) {
            Some(r) => Some(r),
            None => match self.lean.run(&self.dir, true, &["-R", &self.path(""), "-o", &olean, &src])? {
                None => Some((Stage::Timeout, String::new())),
                Some((0, _)) => None,
                Some((_, out)) => Some((Stage::Elaborate, out)),
            },
        };
        match refused {
            Some((Stage::Timeout, _)) => {
                let s = self.lean.timeout.as_secs();
                return Ok((Stage::Timeout, format!("Lean was stopped after {s} seconds.")));
            }
            Some((stage, out)) => {
                let before = text[..text.len() - proof.len() - 1].lines().count();
                return Ok((stage, lean_errors(&out, &src, before)));
            }
            None => {}
        }
        let r = self.path("Ref.olean");
        Ok(match self.lean.gate(&self.dir, &["verify", CTX, &r, &olean, &self.full_name])? {
            Ok(axioms) => (Stage::Proved, axioms),
            Err(why) => (Stage::Verify, why),
        })
    }
}

/// Lean's errors with line numbers counted from the proof's first line. Unsolved
/// goals are part of the message, so this is also the open proof goal. Warnings
/// are dropped and the text is capped: the prompt must fit a small window.
pub fn lean_errors(out: &str, file: &str, before: usize) -> String {
    let mut msgs: Vec<String> = Vec::new();
    let mut keep = false;
    for l in out.lines() {
        let head = l.strip_prefix(file).and_then(|r| r.strip_prefix(':')).and_then(|r| {
            let mut p = r.splitn(3, ':');
            Some((p.next()?.parse::<usize>().ok()?, p.next()?, p.next()?.trim_start()))
        });
        match head {
            Some((line, col, msg)) => {
                keep = msg.starts_with("error");
                if keep {
                    let at = if line > before { format!("line {}", line - before) } else { "statement".into() };
                    msgs.push(format!("{at}, column {col}: {msg}"));
                }
            }
            None if keep => {
                let m = msgs.last_mut().unwrap();
                m.push('\n');
                m.push_str(l);
            }
            None => {}
        }
    }
    if msgs.is_empty() {
        return cap(out, 3000);
    }
    let more = msgs.len().saturating_sub(4);
    let mut s = msgs.iter().take(4).map(|m| cap(m, 2000)).collect::<Vec<_>>().join("\n");
    if more > 0 {
        s.push_str(&format!("\n(and {more} more errors)"));
    }
    s
}

fn cap(s: &str, n: usize) -> String {
    match s.char_indices().nth(n) {
        Some((i, _)) => format!("{}\n[cut]", &s[..i]),
        None => s.to_string(),
    }
}

// ─── The loop ───────────────────────────────────────────────────────────────

pub struct Attempt {
    pub stage: Stage,
    pub proof: String,
    pub message: String,
}

/// Propose → check → repair, at most `max` times. `ask` is the model.
pub fn run_loop(
    first: &str,
    theorem: &str,
    max: usize,
    ask: &mut dyn FnMut(&str) -> Result<String, String>,
    check: &mut dyn FnMut(&str) -> Result<(Stage, String), String>,
) -> Result<Vec<Attempt>, String> {
    let mut done: Vec<Attempt> = Vec::new();
    let mut prompt = first.to_string();
    for n in 1..=max {
        let reply = ask(&prompt)?;
        let (stage, proof, message) = match extract_proof(&reply, theorem) {
            None => (Stage::NoProof, String::new(), "Your reply held no proof.".to_string()),
            Some(p) => {
                let (mut stage, mut message) = check(&p)?;
                let mut p = p;
                if stage == Stage::Parse && !p.starts_with("by") {
                    let q = with_by(&p);
                    let (s, m) = check(&q)?;
                    if s != Stage::Parse {
                        (stage, message, p) = (s, m, q);
                    }
                }
                (stage, p, message)
            }
        };
        let again = done.iter().any(|a| a.proof == proof);
        done.push(Attempt { stage, proof: proof.clone(), message: message.clone() });
        if stage == Stage::Proved {
            break;
        }
        prompt = repair_prompt(first, n + 1, max, &Failure { stage, proof, message }, again);
    }
    Ok(done)
}

/// Share of `a`'s 5-token runs that also occur in `b`: 1.0 when `a` is copied
/// from `b`. `None` when `a` is too short to tell (a two-tactic proof is the same
/// for everybody).
pub fn overlap(a: &str, b: &str) -> Option<f64> {
    fn runs(s: &str) -> Vec<Vec<String>> {
        let s = strip_comments(s);
        let mut t: Vec<String> = Vec::new();
        let mut word = false;
        for c in s.chars() {
            let w = c.is_alphanumeric() || "_.'".contains(c);
            if w && word {
                t.last_mut().unwrap().push(c);
            } else if !c.is_whitespace() {
                t.push(c.to_string());
            }
            word = w;
        }
        t.windows(5).map(<[String]>::to_vec).collect()
    }
    let (a, b) = (runs(a), runs(b).into_iter().collect::<HashSet<_>>());
    (a.len() >= 20).then(|| a.iter().filter(|r| b.contains(*r)).count() as f64 / a.len() as f64)
}

// ─── Command line ───────────────────────────────────────────────────────────

const PUBLIC_GOALS: &str = "examples/propose/goals.toml";
const GATE: &str = "lean/ProofGate.lean";

fn usage() -> ! {
    eprintln!(
        "usage: lift propose [--goals <goals.toml>]… [--only <id,id,…>] [--env core|aeneas]\n\
         \x20                   [--lane <name>] [--max-iters N] [--repeats N] [--timeout <seconds>]\n\
         \x20                   [--out <dir>]   |   --list   |   --selfcheck\n\
         \x20 --goals      manifest to read, repeatable (default {PUBLIC_GOALS});\n\
         \x20              private manifests must be outside this checkout (docs/PROPOSE.md)\n\
         \x20 --list       say what each goal is, where it is from, public or private; run nothing\n\
         \x20 --selfcheck  put the repository's own proofs through the checks; no model is called\n\
         \x20 --lane       claude | gemma | ollama | qwen | lh | cmd (default claude)\n\
         \x20 defaults     --max-iters 8 --repeats 1 --timeout 300 --out propose-out\n\
         \x20 LEANLIFT_SANDBOX  command prefix for the step that compiles a model's proof"
    );
    exit(2)
}

struct Opts {
    manifests: Vec<PathBuf>,
    only: Option<Vec<String>>,
    env: Option<String>,
    lane: String,
    max_iters: usize,
    repeats: usize,
    timeout: u64,
    out: PathBuf,
    list: bool,
    selfcheck: bool,
}

fn parse_args(a: &[String]) -> Opts {
    let mut o = Opts {
        manifests: vec![],
        only: None,
        env: None,
        lane: std::env::var("LEANLIFT_LANE").ok().filter(|s| !s.is_empty()).unwrap_or("claude".into()),
        max_iters: 8,
        repeats: 1,
        timeout: 300,
        out: "propose-out".into(),
        list: false,
        selfcheck: false,
    };
    let mut it = a.iter();
    while let Some(f) = it.next() {
        let mut val = || it.next().cloned().unwrap_or_else(|| usage());
        match f.as_str() {
            "--goals" => o.manifests.push(val().into()),
            "--only" => o.only = Some(val().split(',').map(str::to_string).collect()),
            "--env" => o.env = Some(val()),
            "--lane" => o.lane = val(),
            "--max-iters" => o.max_iters = val().parse().ok().filter(|n| *n > 0).unwrap_or_else(|| usage()),
            "--repeats" => o.repeats = val().parse().ok().filter(|n| *n > 0).unwrap_or_else(|| usage()),
            "--timeout" => o.timeout = val().parse().unwrap_or_else(|_| usage()),
            "--out" => o.out = val().into(),
            "--list" => o.list = true,
            "--selfcheck" => o.selfcheck = true,
            _ => usage(),
        }
    }
    if o.manifests.is_empty() {
        o.manifests.push(PUBLIC_GOALS.into());
    }
    o
}

fn select(o: &Opts, checkout: &Path) -> Result<Vec<Goal>, String> {
    let mut goals: Vec<Goal> = Vec::new();
    for m in &o.manifests {
        goals.extend(load_manifest(m, checkout)?);
    }
    let mut seen = HashSet::new();
    if let Some(g) = goals.iter().find(|g| !seen.insert(g.id.clone())) {
        return Err(format!("two goals are called `{}`", g.id));
    }
    if let Some(only) = &o.only {
        if let Some(id) = only.iter().find(|id| !seen.contains(*id)) {
            return Err(format!("no goal is called `{id}`"));
        }
        goals.retain(|g| only.contains(&g.id));
    }
    if let Some(e) = &o.env {
        goals.retain(|g| (g.env == Env::Core) == (e == "core"));
    }
    goals.sort_by_key(|g| g.tier);
    if goals.is_empty() {
        return Err("no goals selected".into());
    }
    // Prompts, proofs and logs quote the goal, so they follow it.
    if !o.list && goals.iter().any(|g| g.visibility == Visibility::Private) && inside(&o.out, checkout) {
        return Err("private goals: give --out a folder outside the leanlift checkout".into());
    }
    Ok(goals)
}

/// The goal's whole source. Aeneas extractions are shared between goals.
fn source_text(g: &Goal, out: &Path, seen: &mut HashMap<String, String>) -> Result<String, String> {
    let frag = fs::read_to_string(&g.source).map_err(|e| format!("{}: {e}", g.source.display()))?;
    let Env::Aeneas { crate_dir, entry } = &g.env else { return Ok(frag) };
    let key = format!("{}#{entry}", crate_dir.display());
    if !seen.contains_key(&key) {
        let work = out.join("extract").join(entry);
        fs::create_dir_all(&work).map_err(|e| e.to_string())?;
        let work = work.canonicalize().map_err(|e| e.to_string())?;
        seen.insert(key.clone(), frontend::extract_rust_def(crate_dir, entry, &work)?);
    }
    Ok(format!("{}{}\n\n{frag}", crate::prove::AENEAS_HEADER, seen[&key]))
}

struct Row {
    goal: Goal,
    repeat: usize,
    /// `None`: the goal could not be set up or the model could not be asked.
    attempts: Option<Vec<Attempt>>,
    error: String,
    overlap: Option<f64>,
    seconds: f64,
}

impl Row {
    fn proved(&self) -> bool {
        self.attempts.as_ref().is_some_and(|a| a.last().is_some_and(|a| a.stage == Stage::Proved))
    }

    fn json(&self, lane: &str) -> String {
        let js = harness::json_string;
        let a = self.attempts.as_deref().unwrap_or(&[]);
        let axioms = a.last().filter(|_| self.proved()).map_or("", |x| x.message.as_str());
        format!(
            "{{\"goal\":{},\"tier\":{},\"visibility\":{},\"repo\":{},\"theorem\":{},\"twin_of\":{},\
             \"lane\":{},\"repeat\":{},\"proved\":{},\"attempts\":{},\"stages\":[{}],\"axioms\":{},\
             \"overlap\":{},\"seconds\":{:.1},\"error\":{}}}",
            js(&self.goal.id),
            self.goal.tier,
            js(self.goal.visibility.name()),
            js(&self.goal.repo),
            js(&self.goal.theorem),
            self.goal.twin_of.as_deref().map_or("null".into(), js),
            js(lane),
            self.repeat,
            self.proved(),
            a.len(),
            a.iter().map(|x| js(x.stage.name())).collect::<Vec<_>>().join(","),
            js(axioms.trim_start_matches("axioms:").trim()),
            self.overlap.map_or("null".into(), |o| format!("{o:.2}")),
            self.seconds,
            js(&self.error),
        )
    }
}

fn list(goals: &[Goal]) {
    println!("{:<22} {:>4}  {:<8} {:<7} {:<34} {:<26} variant of", "goal", "tier", "who sees", "env", "repository", "theorem");
    for g in goals {
        println!(
            "{:<22} {:>4}  {:<8} {:<7} {:<34} {:<26} {}",
            g.id,
            g.tier,
            g.visibility.name(),
            if g.env == Env::Core { "core" } else { "aeneas" },
            g.repo,
            g.theorem,
            g.twin_of.as_deref().unwrap_or("-")
        );
    }
}

pub fn main(a: Vec<String>) -> ! {
    let o = parse_args(&a);
    match run(&o) {
        Ok(code) => exit(code),
        Err(e) => {
            eprintln!("error: {e}");
            exit(2)
        }
    }
}

/// The lanes of `lift verify`, except that Claude gets no tools: with them it could
/// read the published proofs, here or on the web. `LEANLIFT_CLAUDE_MODEL` pins it.
fn proof_lane(name: &str) -> Result<Lane, String> {
    match name {
        "claude" => {
            let mut argv = vec!["claude", "-p", "--safe-mode", "--strict-mcp-config", "--tools", ""];
            argv.push("--no-session-persistence");
            let model = std::env::var("LEANLIFT_CLAUDE_MODEL").unwrap_or_default();
            if !model.is_empty() {
                argv.extend(["--model", &model]);
            }
            Ok(Lane::Cmd { argv: argv.into_iter().map(str::to_string).collect() })
        }
        "skill" => Err("lane skill: SKILL.md describes translation, not proof".into()),
        _ => Lane::resolve(name),
    }
}

fn run(o: &Opts) -> Result<i32, String> {
    let checkout = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let checkout = if checkout.is_dir() { checkout } else { PathBuf::from(".") };
    let goals = select(o, &checkout)?;
    if o.list {
        list(&goals);
        return Ok(0);
    }
    let lane = if o.selfcheck {
        None
    } else {
        match proof_lane(&o.lane) {
            Ok(l) => Some(l),
            Err(why) => {
                eprintln!("  {why}");
                println!("  propose: SKIPPED (lane `{}` not available)", o.lane);
                return Ok(0);
            }
        }
    };
    let lane_id = lane.as_ref().map_or("selfcheck".into(), Lane::id);
    fs::create_dir_all(&o.out).map_err(|e| format!("{}: {e}", o.out.display()))?;
    let private = goals.iter().filter(|g| g.visibility == Visibility::Private).count();
    eprintln!("  propose: {} goals ({private} private), lane {lane_id}", goals.len());

    // Where the model's program starts: a folder with nothing to read.
    let empty = o.out.join("empty");
    fs::create_dir_all(&empty).map_err(|e| e.to_string())?;
    let empty = empty.canonicalize().map_err(|e| e.to_string())?;

    let mut rows: Vec<Row> = Vec::new();
    let mut extracted = HashMap::new();
    for g in &goals {
        let start = Instant::now();
        let dir = o.out.join("goals").join(&g.id);
        let ready = source_text(g, &o.out, &mut extracted).and_then(|text| {
            let lean = LeanCmd::new(&g.env, &checkout.join(GATE), Duration::from_secs(o.timeout))?;
            Ready::new(g, &text, &dir, lean, !o.selfcheck)
        });
        for repeat in 1..=if o.selfcheck { 1 } else { o.repeats } {
            let start = if repeat == 1 { start } else { Instant::now() };
            let res = ready.as_ref().map_err(Clone::clone).and_then(|r| match &lane {
                None => {
                    let (stage, message) = r.check(&r.split.body)?;
                    Ok(vec![Attempt { stage, proof: r.split.body.clone(), message }])
                }
                Some(l) => {
                    // One cache per repeat: a rerun resumes, a repeat asks again.
                    let cache = o.out.join("cache").join(format!("r{repeat}"));
                    run_loop(
                        &r.first,
                        &g.theorem,
                        o.max_iters,
                        &mut |p| harness::query_in(&cache, l, p, &r.dir, Some(&empty)),
                        &mut |p| r.check(p),
                    )
                }
            });
            let (attempts, error) = match res {
                Ok(a) => (Some(a), String::new()),
                Err(e) => (None, e),
            };
            let mut row = Row { goal: g.clone(), repeat, attempts, error, overlap: None, seconds: 0.0 };
            if let (Some(a), Ok(r)) = (&row.attempts, &ready) {
                for (i, t) in a.iter().enumerate() {
                    let _ = fs::write(
                        r.dir.join(format!("r{repeat}-attempt{}.txt", i + 1)),
                        format!("{}\n\n{}\n\n{}\n", t.stage.name(), t.proof, t.message),
                    );
                }
                if row.proved() {
                    let p = &a.last().unwrap().proof;
                    r.write(&format!("r{repeat}-proved.lean"), &r.file(p))?;
                    row.overlap = lane.as_ref().and_then(|_| overlap(p, &r.split.body));
                }
            }
            row.seconds = start.elapsed().as_secs_f64();
            println!(
                "  {}  {:<22} tier {} r{repeat}  {}",
                if row.proved() { "proved " } else if row.attempts.is_some() { "open   " } else { "ERROR  " },
                g.id,
                g.tier,
                match &row.attempts {
                    Some(a) => format!("{} attempt(s), last: {}", a.len(), a.last().map_or("-", |x| x.stage.name())),
                    None => row.error.lines().take(3).collect::<Vec<_>>().join(" | "),
                }
            );
            rows.push(row);
            let all: String = rows.iter().map(|r| r.json(&lane_id) + "\n").collect();
            fs::write(o.out.join("results.jsonl"), all).map_err(|e| e.to_string())?;
        }
    }
    summary(&rows);
    let errors = rows.iter().any(|r| r.attempts.is_none());
    Ok(if errors { 2 } else if rows.iter().all(Row::proved) { 0 } else { 1 })
}

/// Goals are counted, not runs: at temperature 0 repeats are near copies.
fn summary(rows: &[Row]) {
    let mut ids: Vec<&Goal> = Vec::new();
    for r in rows {
        if !ids.iter().any(|g| g.id == r.goal.id) {
            ids.push(&r.goal);
        }
    }
    let of = |id: &str| rows.iter().filter(move |r| r.goal.id == id).collect::<Vec<_>>();
    let all = |id: &str| of(id).iter().all(|r| r.proved());
    let any = |id: &str| of(id).iter().any(|r| r.proved());
    println!("\n  goals proved in every repeat (in at least one):");
    let mut tiers: Vec<u8> = ids.iter().map(|g| g.tier).collect();
    tiers.dedup();
    for t in tiers {
        let g: Vec<_> = ids.iter().filter(|g| g.tier == t).collect();
        let n = |f: &dyn Fn(&str) -> bool| g.iter().filter(|g| f(&g.id)).count();
        println!("    tier {t}: {}/{} ({})", n(&all), g.len(), n(&any));
    }
    let pairs: Vec<_> = ids
        .iter()
        .filter_map(|g| Some((g, ids.iter().find(|o| Some(&o.id) == g.twin_of.as_ref())?)))
        .collect();
    if !pairs.is_empty() {
        println!("  published goal / its fresh variant:");
        for (v, p) in &pairs {
            let w = |id: &str| format!("{}/{}", of(id).iter().filter(|r| r.proved()).count(), of(id).len());
            println!("    {:<22} {}   {:<22} {}", p.id, w(&p.id), v.id, w(&v.id));
        }
    }
    let close: Vec<String> = rows
        .iter()
        .filter(|r| r.overlap.is_some_and(|o| o >= 0.6))
        .map(|r| format!("{} r{} ({:.0}%)", r.goal.id, r.repeat, r.overlap.unwrap() * 100.0))
        .collect();
    if !close.is_empty() {
        println!("  close to the published proof, count apart: {}", close.join(", "));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const FILE: &str = "\
import Foo
open A B
namespace N
/-- doc -- with a dash -/
def s := \"-- not a comment\"
theorem lem (h : a := b) : P := by
  secret_tactic
-- the invariant is lo ≤ hi
set_option maxHeartbeats 100 in
theorem T (x : Nat) :
    f x ⦃ r => g (k := r) ⦄ := by
  apply foo (m := 1)

  done

#print axioms T
";

    #[test]
    fn splits_a_theorem_and_keeps_its_options() {
        let s = split_theorem(FILE, "T").unwrap();
        assert_eq!(s.head, "theorem T (x : Nat) :\n    f x ⦃ r => g (k := r) ⦄ :=");
        assert_eq!(s.body, " by\n  apply foo (m := 1)\n\n  done");
        assert_eq!(s.options, "set_option maxHeartbeats 100 in\n");
        assert!(s.context.contains("\"-- not a comment\""));
        assert!(!s.context.contains("invariant") && !s.context.contains("dash"));
        assert_eq!(scope_of(&s.context), ("open A B\nnamespace N\n".into(), "N".into()));
        assert!(split_theorem(FILE, "U").is_err());
    }

    #[test]
    fn the_prompt_shows_neither_the_proof_nor_a_neighbours() {
        let s = split_theorem(FILE, "T").unwrap();
        let p = first_prompt(&Env::Core, &hide_proofs(&s.context), &s);
        assert!(p.contains("theorem lem (h : a := b) : P := …"));
        for hidden in ["secret_tactic", "apply foo", "invariant is lo"] {
            assert!(!p.contains(hidden), "prompt leaks `{hidden}`");
        }
    }

    #[test]
    fn scope_closes_with_end() {
        let (s, ns) = scope_of("namespace A\nopen X\nend A\nopen Y\nnamespace B\nsection\nend\n");
        assert_eq!((s.as_str(), ns.as_str()), ("open Y\nnamespace B\n", "B"));
    }

    #[test]
    fn finds_the_proof_in_a_reply() {
        let x = |s: &str| extract_proof(s, "T");
        assert_eq!(x("<think>hm ```no```</think>Here:\n```lean\nby\n  simp\n```\nDone.").unwrap(), "by\n  simp");
        assert_eq!(x("```lean\ntheorem T (x := 1) : P := by\n  simp\n```").unwrap(), "by\n  simp");
        assert_eq!(x("```\n:= by simp\n```").unwrap(), "by simp");
        assert_eq!(x("by omega").unwrap(), "by omega");
        assert_eq!(x("```lean\n```"), None);
        assert_eq!(x("I am not sure."), None);
        assert_eq!(x(""), None);
    }

    #[test]
    fn errors_count_from_the_proof_and_drop_warnings() {
        let out = "/w/P.lean:4:2: warning: unused\nnoise\n/w/P.lean:7:4: error: unsolved goals\n⊢ P\n/w/P.lean:2:0: error: bad";
        assert_eq!(
            lean_errors(out, "/w/P.lean", 5),
            "line 2, column 4: error: unsolved goals\n⊢ P\nstatement, column 0: error: bad"
        );
    }

    #[test]
    fn overlap_tells_a_copy_from_a_different_proof() {
        let a = "by\n  intro n hs\n  induction n using Nat.strongRecOn with\n  | _ n IH => exact IH (rank s) (by have := decr s s' h; omega) s rfl";
        let b = "by\n  refine fun s => ?_\n  cases hP : P s <;> simp_all [foo, bar, baz]\n  exact Nat.rec (fun _ => Or.inl rfl) (fun _ _ => Or.inr trivial) s";
        assert_eq!(overlap(a, a), Some(1.0));
        assert!(overlap(a, b).unwrap() < 0.1);
        assert_eq!(overlap("by simp", "by simp"), None);
    }

    /// The loop feeds the failure back, stops at the first proof, and says so when
    /// a model repeats itself.
    #[test]
    fn loop_repairs_then_stops() {
        let mut prompts: Vec<String> = Vec::new();
        let mut replies = ["by bad", "by bad", "nothing", "by good", "by never"].iter();
        let a = run_loop(
            "FIRST",
            "T",
            8,
            &mut |p| {
                prompts.push(p.into());
                Ok(format!("```lean\n{}\n```", replies.next().unwrap()))
            },
            &mut |p| {
                Ok(match p {
                    "by good" => (Stage::Proved, String::new()),
                    "by bad" => (Stage::Elaborate, "line 1: OPEN GOAL".into()),
                    _ => (Stage::Parse, "?".into()),
                })
            },
        )
        .unwrap();
        assert_eq!(a.len(), 4);
        assert_eq!(a[3].stage, Stage::Proved);
        assert!(prompts[1].starts_with("FIRST") && prompts[1].contains("OPEN GOAL"));
        assert!(!prompts[1].contains("sent this same proof"));
        assert!(prompts[2].contains("sent this same proof"));
    }

    #[test]
    fn loop_gives_up_at_the_limit() {
        let a = run_loop("F", "T", 3, &mut |_| Ok("by x".into()), &mut |_| {
            Ok((Stage::Elaborate, "no".into()))
        });
        assert_eq!(a.unwrap().len(), 3);
    }

    #[test]
    fn claude_gets_no_tools() {
        let Ok(Lane::Cmd { argv }) = proof_lane("claude") else { panic!() };
        let at = argv.iter().position(|a| a == "--tools").unwrap();
        assert_eq!(argv[at + 1], "");
        assert!(proof_lane("skill").is_err());
    }

    #[test]
    fn a_private_manifest_cannot_sit_in_the_checkout() {
        let tmp = std::env::temp_dir().join(format!("leanlift-goals-{}", std::process::id()));
        let (inn, out) = (tmp.join("checkout/x"), tmp.join("elsewhere"));
        fs::create_dir_all(&inn).unwrap();
        fs::create_dir_all(&out).unwrap();
        let body = "\n[[goal]]\nid = \"a\"\ntier = \"1\"\nenv = \"core\"\nsource = \"a.lean\"\ntheorem = \"T\"\n";
        let put = |d: &Path, head: &str| {
            fs::write(d.join("goals.toml"), format!("{head}{body}")).unwrap();
            load_manifest(&d.join("goals.toml"), &tmp.join("checkout"))
        };
        let private = "visibility = \"private\"\nrepo = \"r\"\n";
        assert!(put(&inn, private).unwrap_err().contains("outside"));
        let g = put(&out, private).unwrap();
        assert_eq!((g[0].visibility, g[0].repo.as_str()), (Visibility::Private, "r"));
        assert!(put(&inn, "visibility = \"public\"\nrepo = \"r\"\n").is_ok());
        assert!(put(&out, "repo = \"r\"\n").unwrap_err().contains("visibility"));
        assert!(put(&out, "visibility = \"private\"\n").unwrap_err().contains("repo"));
        assert!(inside(&tmp.join("checkout/new/dir"), &tmp.join("checkout")));
        assert!(!inside(&tmp.join("checkout/../elsewhere"), &tmp.join("checkout")));
        // Another copy of the repository counts as the checkout too.
        fs::write(out.join("Cargo.toml"), "[package]\nname = \"leanlift\"\n").unwrap();
        assert!(inside(&out.join("new/dir"), &tmp.join("checkout")));
        assert!(put(&out, private).unwrap_err().contains("outside"));
        fs::remove_dir_all(&tmp).unwrap();
    }

    /// Every published goal says where it is from and points at a real theorem.
    #[test]
    fn the_public_manifest_is_sound() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let goals = load_manifest(&root.join(PUBLIC_GOALS), root).unwrap();
        assert!(goals.len() >= 20);
        for g in goals {
            assert_eq!(g.visibility, Visibility::Public, "{}", g.id);
            assert!(inside(&g.source, root), "{}: source outside the repository", g.id);
            split_theorem(&fs::read_to_string(&g.source).unwrap(), &g.theorem).unwrap();
        }
    }
}
