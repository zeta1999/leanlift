//! L3 proof path (SPEC §10): assemble the Aeneas-extracted model with a proven
//! theorem fragment, elaborate it through the Aeneas Lean environment, and
//! certify it **sorry-free** (kernel-checked, on Lean's standard axioms alone,
//! which the engine lists itself for every theorem). This is the rung
//! above L1 conformance: not "agrees on N vectors" but "a theorem holds ∀".

use std::path::Path;
use std::process::Command;

pub struct ProofReport {
    pub theorems: Vec<String>,
    pub axioms: Vec<String>,
    /// `theorem: axiom` for every axiom outside [`ALLOWED_AXIOMS`].
    pub rejected: Vec<String>,
    pub sorry_free: bool,
}

/// What the engine puts in front of an extracted def and its proof fragment.
pub const AENEAS_HEADER: &str =
    "import Aeneas\nopen Aeneas Aeneas.Std Result ControlFlow Error\n\nnamespace kernel\n";

/// Assemble `import Aeneas … namespace kernel <def> <fragment> end kernel`, run
/// it via `lake env lean` from Aeneas's built Lean backend, and inspect the
/// `#print axioms` output for `sorryAx`.
///
/// The axioms come from the engine's own [`axiom_audit`], appended after the
/// fragment: what the fragment prints, or forgets to print, decides nothing.
pub fn prove_aeneas(
    def: &str,
    frag_path: &Path,
    aeneas_dir: &Path,
    work_dir: &Path,
) -> Result<ProofReport, String> {
    let frag = std::fs::read_to_string(frag_path)
        .map_err(|e| format!("cannot read proof fragment {}: {e}", frag_path.display()))?;
    let tag = audit_tag(&frag);
    let frag = frag + &axiom_audit(&tag);

    let file = work_dir.join("Proofs.lean");
    let content = format!("{AENEAS_HEADER}{def}\n\n{frag}\nend kernel\n");
    std::fs::write(&file, content).map_err(|e| format!("cannot write proof file: {e}"))?;

    let out = Command::new("lake")
        .args(["env", "lean"])
        .arg(&file)
        .current_dir(aeneas_dir.join("backends/lean"))
        .output()
        .map_err(|e| format!("failed to run lake env lean: {e}"))?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    if !out.status.success() {
        let _ = std::fs::write(work_dir.join("proof.err"), format!("{stdout}\n{stderr}"));
        return Err(format!(
            "proof did not elaborate (see {}/proof.err):\n{}",
            work_dir.display(),
            // Lean's errors are on stdout; its warnings are in the file.
            stdout.lines().filter(|l| l.contains(": error")).chain(stderr.lines()).take(10).collect::<Vec<_>>().join("\n")
        ));
    }

    read_audit(&stdout, &tag)
}

/// The axioms an accepted proof may rest on: Lean's own standard three. Anything
/// else is an assumption nobody proved (`sorryAx`, an `axiom` in the fragment) or
/// trust in compiled code (`native_decide`, `bv_decide`).
pub const ALLOWED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// Lean that lists every theorem of the file it ends, with the axioms each one
/// depends on, as `<tag> T <user-written?> <line> <name> <axioms…>`, then `<tag> END`.
fn axiom_audit(tag: &str) -> String {
    format!(
        r#"
/-! Appended by `lift prove`: every theorem above, with the axioms it depends on. -/
run_cmd do
  let env ← Lean.getEnv
  for (n, c) in env.constants.map₂.toList do
    if c matches .thmInfo _ then
      let axs ← Lean.collectAxioms n
      let range ← Lean.findDeclarationRanges? n
      let named := range.isSome && !n.isInternalDetail
      let line := (range.map (·.range.pos.line)).getD 0
      let declName := (Lean.privateToUserName? n).getD n
      IO.println <| "\t".intercalate
        (["{tag}", "T", toString named, toString line, toString declName] ++ axs.toList.map toString)
  IO.println "{tag}\tEND"
"#
    )
}

/// A marker for the audit's lines that the fragment cannot contain by accident:
/// FNV-1a of its text, the clock and the process id.
fn audit_tag(frag: &str) -> String {
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in frag.bytes().chain(now.to_le_bytes()).chain(std::process::id().to_le_bytes()) {
        h = (h ^ b as u64).wrapping_mul(0x0000_0100_0000_01b3);
    }
    format!("leanlift-audit-{h:016x}")
}

/// Read [`axiom_audit`]'s output. Fails closed: no end marker (the file stopped
/// early, e.g. at `#exit`) or no theorem at all is an error, not a pass.
fn read_audit(stdout: &str, tag: &str) -> Result<ProofReport, String> {
    let mut named: Vec<(usize, String)> = Vec::new();
    let mut axioms: Vec<String> = Vec::new();
    let mut rejected: Vec<String> = Vec::new();
    let mut ended = false;
    for line in stdout.lines() {
        // Lean may put `file:line:col: info:` in front.
        let Some(at) = line.find(tag) else { continue };
        let f: Vec<&str> = line[at + tag.len()..].trim_start_matches('\t').split('\t').collect();
        match f[..] {
            ["END"] => ended = true,
            ["T", is_named, pos, name, ref axs @ ..] => {
                if is_named == "true" {
                    named.push((pos.parse().unwrap_or(0), name.to_string()));
                }
                for ax in axs {
                    if !axioms.iter().any(|a| a == ax) {
                        axioms.push(ax.to_string());
                    }
                    if !ALLOWED_AXIOMS.contains(ax) {
                        rejected.push(format!("{name}: {ax}"));
                    }
                }
            }
            _ => return Err(format!("unreadable axiom audit line: {line}")),
        }
    }
    if !ended {
        return Err("the axiom audit did not run: the proof file ends early".into());
    }
    if named.is_empty() {
        return Err("the proof fragment states no theorem".into());
    }
    named.sort();
    axioms.sort();
    rejected.sort();
    let theorems = named
        .into_iter()
        .map(|(_, n)| n.strip_prefix("kernel.").map(str::to_string).unwrap_or(n))
        .collect();
    let sorry_free = !axioms.iter().any(|a| a == "sorryAx");
    Ok(ProofReport { theorems, axioms, rejected, sorry_free })
}

impl ProofReport {
    /// L3: every theorem closed, on [`ALLOWED_AXIOMS`] alone.
    pub fn proved(&self) -> bool {
        self.sorry_free && self.rejected.is_empty()
    }
}

/// Optional independent re-certification of an emitted proof through the shared le-harnais Lean
/// backend: `lh --json logic lean4 <code>` with `LH_LEAN_PROJECT` pointed at `lean_project` so lh
/// elaborates in the same environment (mathlib or, here, Aeneas's `backends/lean`). Returns lh's
/// `complete` verdict (compiles ∧ no sorry ∧ no errors — the same signal our `#print axioms`
/// certification checks), or `None` when `lh` isn't installed / the call fails. le-harnais is a
/// separate, OPTIONAL, closed-source tool: absence is a clean skip, never a failure, and leanlift
/// carries no build dependency on it (this is a runtime shell-out).
pub fn lh_verify(code: &str, lean_project: &Path) -> Option<bool> {
    let out = Command::new("lh")
        .args(["--json", "logic", "lean4", code])
        .env("LH_LEAN_PROJECT", lean_project)
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    // The lh-contract envelope nests the verdict; `complete` is the load-bearing boolean.
    json_bool_field(&stdout, "complete")
}

/// Read a JSON boolean field by key from `s` (naive scan — enough for lh's flat verdict envelope).
fn json_bool_field(s: &str, key: &str) -> Option<bool> {
    let needle = format!("\"{key}\"");
    let after = &s[s.find(&needle)? + needle.len()..];
    let after = after.trim_start().strip_prefix(':')?.trim_start();
    if after.starts_with("true") {
        Some(true)
    } else if after.starts_with("false") {
        Some(false)
    } else {
        None
    }
}

/// Emit a worked `*.recipe.md` documenting the procedure (the deliverable from
/// docs/PLAN-proofs.md §I.1 step 6).
pub fn write_recipe(
    path: &Path,
    example: &str,
    crate_src: &str,
    def: &str,
    rep: &ProofReport,
) -> std::io::Result<()> {
    let mut s = String::new();
    s.push_str(&format!("# Proof recipe — `{example}` (L3)\n\n"));
    s.push_str("Auto-generated by `lift prove`. The procedure, end to end:\n\n");
    s.push_str("## 1. Source (Rust)\n\n```rust\n");
    s.push_str(crate_src.trim());
    s.push_str("\n```\n\n## 2. Model (Aeneas-extracted Lean, verbatim; after the shared postcondition, if it has one)\n\n```lean\n");
    s.push_str(def.trim());
    s.push_str("\n```\n\n## 3. Obligations discharged (sorry-free)\n\n");
    for t in &rep.theorems {
        s.push_str(&format!("- `{t}`\n"));
    }
    s.push_str(&format!(
        "\n## 4. Certificate\n\n- level: **{}**\n- sorry-free: **{}**\n- axioms: `{}`\n",
        if rep.proved() { "L3 proved" } else { "L3 FAILED" },
        rep.sorry_free,
        rep.axioms.join(", ")
    ));
    s.push_str("\n`Classical.choice/propext/Quot.sound` are Lean's standard logical axioms; nothing else is accepted, so the kernel checked every step.\n");
    std::fs::write(path, s)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn audit_accepts_the_standard_axioms_only() {
        let t = "leanlift-audit-0";
        let run = |body: &str| read_audit(&body.replace('@', t).replace('|', "\t"), t);

        let ok = run("noise\nP.lean:9:0: info: @|T|true|7|kernel.b|propext|Quot.sound\n@|T|true|3|kernel.a\n@|T|false|0|kernel.a.match_1|Classical.choice\n@|END\n").unwrap();
        assert!(ok.proved());
        assert_eq!(ok.theorems, ["a", "b"]); // source order, helpers left out
        assert_eq!(ok.axioms, ["Classical.choice", "Quot.sound", "propext"]);

        let sorry = run("@|T|true|3|kernel.a|sorryAx\n@|END\n").unwrap();
        assert!(!sorry.proved() && !sorry.sorry_free);
        let axiom = run("@|T|true|3|kernel.a|kernel.bad\n@|END\n").unwrap();
        assert!(!axiom.proved() && axiom.sorry_free);
        assert_eq!(axiom.rejected, ["kernel.a: kernel.bad"]);
        // A helper that cheats counts too, though it is not listed.
        assert!(!run("@|T|true|3|kernel.a\n@|T|false|0|kernel.h|sorryAx\n@|END\n").unwrap().proved());
    }

    #[test]
    fn audit_fails_closed() {
        let t = "leanlift-audit-0";
        assert!(read_audit("", t).is_err()); // `#exit` before the audit
        assert!(read_audit("leanlift-audit-0\tT\ttrue\t3\tkernel.a\n", t).is_err()); // cut short
        assert!(read_audit("leanlift-audit-0\tEND\n", t).is_err()); // nothing proved
        assert!(read_audit("'a' depends on axioms: [propext]\n", t).is_err()); // the fragment's own print
    }

    #[test]
    fn parses_complete_from_lh_envelope() {
        let s = r#"{ "schema_version": "lh-contract/0.1", "op": "logic",
                     "backend": "lean4", "verdict": { "ok": true, "complete": true, "sorry": false } }"#;
        assert_eq!(json_bool_field(s, "complete"), Some(true));
        assert_eq!(json_bool_field(r#"{"verdict":{"complete":false}}"#, "complete"), Some(false));
        assert_eq!(json_bool_field("{}", "complete"), None);
    }
}
