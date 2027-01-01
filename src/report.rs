//! Verdict, certification ladder, and report emission (SPEC §10).
//!
//!   L0 typechecks    — candidate Lean compiled/ran against the support lib
//!   L1 conformant/N  — bit-exact vs source on N vectors, divergences only in
//!                      declared semantic classes, and the profile's
//!                      postcondition (if it has one) holds on every result
//!   (L2 bounded-proved / L3 proved are later milestones.)

use crate::compare::{Class, Comparison, Failure};
use crate::domain::{readable, readable_result, Inputs, Range};
use crate::mutants::{Fate, Mutant};
use crate::shrink::Smallest;
use crate::sig::Signature;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Level {
    L0Typechecks,
    L1Conformant,
}

impl Level {
    pub fn tag(self) -> &'static str {
        match self {
            Level::L0Typechecks => "L0_typechecks",
            Level::L1Conformant => "L1_conformant",
        }
    }
}

pub struct Verdict {
    pub level: Level,
    pub conformant: bool,
    /// `(held, checked)` for the profile's postcondition, if it declares one.
    pub postcondition: Option<(usize, usize)>,
    /// Inputs where the written overflow rule contradicts the source.
    pub rule_errors: usize,
    pub vectors: usize,
    pub seed: u64,
}

impl Verdict {
    pub fn assess(cmp: &Comparison, seed: u64) -> Verdict {
        let mut v = Verdict {
            level: Level::L0Typechecks,
            conformant: cmp.conformant(),
            postcondition: cmp.postcondition(),
            rule_errors: cmp.rule_errors.len(),
            vectors: cmp.lines.len(),
            seed,
        };
        if v.accepted() {
            v.level = Level::L1Conformant;
        }
        v
    }

    /// Model and source agree, and the answer they agree on is right: a source
    /// and a model that share a mistake are bit-exact and still wrong.
    pub fn accepted(&self) -> bool {
        self.conformant && self.postcondition_held() && self.rule_errors == 0
    }

    fn postcondition_held(&self) -> bool {
        !matches!(self.postcondition, Some((held, total)) if held != total)
    }
}

/// Render the human-facing report to stdout.
pub fn print_human(
    cmp: &Comparison,
    v: &Verdict,
    fn_name: &str,
    inputs: &Inputs,
    smallest: Option<&Smallest>,
    sig: &Signature,
) {
    let conform = cmp.count(Class::Conform);
    let declared = cmp.count(Class::DeclaredOverflow);
    let tolerance = cmp.count(Class::ToleranceDivergence);
    let mismatch = cmp.count(Class::Mismatch);

    println!();
    println!("  leanlift verdict — fn `{fn_name}`");
    println!("  ────────────────────────────────────────────────");
    if v.accepted() {
        println!("  level: L1 conformant/{}  (bit-exact on the safe domain)", v.vectors);
    } else if v.rule_errors > 0 {
        println!("  level: L0 typechecks  —  the written overflow rule is WRONG on {} input(s), e.g. {}", v.rule_errors, cmp.rule_errors[0]);
    } else if let (true, Some((held, total))) = (v.conformant, v.postcondition) {
        println!("  level: L0 typechecks  —  model and source agree, but the postcondition FAILS on {} of {total}", total - held);
    } else {
        println!("  level: L0 typechecks  —  NOT conformant ({mismatch} unexplained divergence(s))");
    }
    println!();
    println!("  vectors : {}  ({} at the edges of the range, seed {:#018x})", v.vectors, inputs.edges, v.seed);
    println!("  range   : {}", inputs.domain);
    println!("  conform : {conform}  (Lean == source, bit-exact)");
    let by = match cmp.wraps_from {
        "source" => "by its own report",
        "never" => "which this source never does",
        _ => "by the written rule",
    };
    println!("  declared: {declared}  (Lean OVERFLOW, source wraps, {by} — declared overflow class)");
    if tolerance > 0 {
        println!("  tol-div : {tolerance}  (float results differ but within --float-tol — benign rounding)");
    }
    println!("  mismatch: {mismatch}  (unexplained — would be a real bug)");

    let cov = cmp.branch_coverage();
    print!("  coverage:");
    for b in cmp.profile.branch_labels() {
        print!(" {}={}", b, cov.get(b).copied().unwrap_or(0));
    }
    println!();

    // Empirical postcondition ("analysis") if the profile declares one.
    if let (Some((held, total)), Some(desc)) =
        (v.postcondition, cmp.postcondition_desc())
    {
        let mark = if held == total { "✔" } else { "✘" };
        println!("  postcond: {held}/{total} hold  ({desc})  {mark}");
    }

    if let Some(l) = cmp.lines.iter().find(|l| l.class == Class::DeclaredOverflow) {
        println!();
        println!("  divergence (declared, overflow class):");
        println!("    lean: {} => OVERFLOW", l.vector.key());
        println!("    src : {} => {}  (silently wrapped)", l.vector.key(), l.cpp);
    }

    if let Some(s) = smallest {
        let show = |t: &str| readable_result(t, sig.ret);
        println!();
        println!("  smallest failing input found ({} round(s) of shrinking):", s.rounds);
        println!("    {}", readable(&inputs.domain, &s.vector, &sig.args));
        match s.how {
            Failure::Mismatch => println!("    source: {}   lean: {}", show(&s.source), show(&s.lean)),
            Failure::Postcondition => println!("    both answer {}, which breaks the postcondition", show(&s.source)),
        }
    }

    if mismatch > 0 {
        println!();
        println!("  UNEXPLAINED MISMATCHES (conformance failures):");
        for l in cmp.mismatches().take(20) {
            println!("    {}  src={}  lean={}", l.vector.key(), l.cpp, l.lean);
        }
    }
    println!();
}

/// JSON string escaping (values are numbers/ASCII tokens).
fn jstr(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            _ => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Emit a decimal token as a bare JSON number, else as a quoted string.
fn jval(s: &str) -> String {
    if s.parse::<u64>().is_ok() {
        s.to_string()
    } else {
        jstr(s)
    }
}

/// Write `report.json` (SPEC §10).
pub fn write_json(
    cmp: &Comparison,
    v: &Verdict,
    fn_name: &str,
    inputs: &Inputs,
    smallest: Option<&Smallest>,
    path: &std::path::Path,
) -> std::io::Result<()> {
    use std::fmt::Write as _;
    let cov = cmp.branch_coverage();

    let mut s = String::new();
    writeln!(s, "{{").unwrap();
    writeln!(s, "  \"fn\": {},", jstr(fn_name)).unwrap();
    writeln!(s, "  \"level\": {},", jstr(v.level.tag())).unwrap();
    writeln!(s, "  \"conformant\": {},", v.conformant).unwrap();
    if let Some((held, total)) = v.postcondition {
        // The Lean definition that decided, which the theorem states as well.
        let by = cmp.judged.as_ref().map_or(String::new(), |j| format!(", \"lean\": {}", jstr(&j.name)));
        writeln!(s, "  \"postcondition\": {{ \"held\": {held}, \"checked\": {total}{by} }},").unwrap();
    }
    writeln!(s, "  \"wraps_from\": {},", jstr(cmp.wraps_from)).unwrap();
    writeln!(s, "  \"rule_errors\": {},", v.rule_errors).unwrap();
    writeln!(s, "  \"vectors\": {},", v.vectors).unwrap();
    writeln!(s, "  \"edge_vectors\": {},", inputs.edges).unwrap();
    let args: Vec<String> = inputs
        .domain
        .args
        .iter()
        .map(|a| {
            let (lo, hi) = match a.range {
                Range::Int(lo, hi) => (lo.to_string(), hi.to_string()),
                Range::Float(lo, hi) => (format!("{lo:e}"), format!("{hi:e}")),
            };
            format!("    {{ \"arg\": {}, \"lo\": {lo}, \"hi\": {hi}, \"why\": {} }}", jstr(a.name), jstr(a.why))
        })
        .collect();
    writeln!(s, "  \"range\": [\n{}\n  ],", args.join(",\n")).unwrap();
    let rule = inputs.domain.rule.as_ref().map_or("null".into(), |r| jstr(r.text));
    writeln!(s, "  \"range_rule\": {rule},").unwrap();
    writeln!(s, "  \"seed\": {},", jstr(&format!("{:#018x}", v.seed))).unwrap();
    writeln!(s, "  \"counts\": {{").unwrap();
    writeln!(s, "    \"conform\": {},", cmp.count(Class::Conform)).unwrap();
    writeln!(s, "    \"declared_overflow\": {},", cmp.count(Class::DeclaredOverflow)).unwrap();
    writeln!(s, "    \"tolerance_divergence\": {},", cmp.count(Class::ToleranceDivergence)).unwrap();
    writeln!(s, "    \"mismatch\": {}", cmp.count(Class::Mismatch)).unwrap();
    writeln!(s, "  }},").unwrap();

    if let Some(m) = smallest {
        let how = match m.how {
            Failure::Mismatch => "mismatch",
            Failure::Postcondition => "postcondition",
        };
        writeln!(
            s,
            "  \"smallest_failure\": {{ \"input\": {}, \"cpp\": {}, \"lean\": {}, \"how\": {} }},",
            jstr(&m.vector.key()), jval(&m.source), jval(&m.lean), jstr(how)
        )
        .unwrap();
    }
    writeln!(s, "  \"coverage\": {{").unwrap();
    let labels = cmp.profile.branch_labels();
    for (i, b) in labels.iter().enumerate() {
        let comma = if i + 1 < labels.len() { "," } else { "" };
        writeln!(s, "    {}: {}{}", jstr(b), cov.get(b).copied().unwrap_or(0), comma).unwrap();
    }
    writeln!(s, "  }},").unwrap();

    writeln!(s, "  \"divergences\": [").unwrap();
    let div: Vec<_> = cmp.lines.iter().filter(|l| l.class != Class::Conform).collect();
    for (i, l) in div.iter().enumerate() {
        let cls = match l.class {
            Class::DeclaredOverflow => "declared_overflow",
            Class::ToleranceDivergence => "tolerance_divergence",
            Class::Mismatch => "mismatch",
            Class::Conform => unreachable!(),
        };
        let comma = if i + 1 < div.len() { "," } else { "" };
        writeln!(
            s,
            "    {{ \"input\": {}, \"cpp\": {}, \"lean\": {}, \"class\": {} }}{}",
            jstr(&l.vector.key()),
            jval(&l.cpp),
            jval(&l.lean),
            jstr(cls),
            comma
        )
        .unwrap();
    }
    writeln!(s, "  ]").unwrap();
    writeln!(s, "}}").unwrap();

    std::fs::write(path, s)
}

/// Report `lift mutants` and write its JSON. Returns the share caught, in percent.
pub fn mutants(example: &str, all: &[(Mutant, Fate)], vectors: usize, path: &std::path::Path) -> f64 {
    let count = |f: Fate| all.iter().filter(|(_, g)| *g == f).count();
    let (died, slipped) = (count(Fate::Died), count(Fate::Slipped));
    let caught = count(Fate::Caught) + died;
    let share = if caught + slipped == 0 { 0.0 } else { 100.0 * caught as f64 / (caught + slipped) as f64 };
    println!();
    println!("  leanlift mutants — `{example}`");
    println!("  ────────────────────────────────────────────────");
    println!("  planted : {} one-edit errors, {} of them not valid Lean", all.len(), count(Fate::NotLean));
    println!("  caught  : {caught} of {} ({share:.1}%) by {vectors} vectors", caught + slipped);
    if died > 0 {
        println!("            {died} of those crashed or ran past the time limit");
    }
    if slipped > 0 {
        println!();
        println!("  slipped through: a missing vector, or an edit that changes no answer in range");
        for (m, _) in all.iter().filter(|(_, f)| *f == Fate::Slipped) {
            println!("    line {}: {}", m.line, m.edit);
        }
    }
    println!();
    let rows: Vec<String> = all
        .iter()
        .map(|(m, f)| {
            let fate = match f {
                Fate::Caught => "caught",
                Fate::Died => "died",
                Fate::Slipped => "slipped",
                Fate::NotLean => "not_lean",
            };
            format!("    {{ \"line\": {}, \"edit\": {}, \"fate\": \"{fate}\" }}", m.line, jstr(&m.edit.replace('\n', " ")))
        })
        .collect();
    let json = format!(
        "{{\n  \"example\": {},\n  \"vectors\": {vectors},\n  \"caught\": {caught},\n  \"slipped\": {slipped},\n  \"not_lean\": {},\n  \"mutants\": [\n{}\n  ]\n}}\n",
        jstr(example), count(Fate::NotLean), rows.join(",\n")
    );
    match std::fs::write(path, json) {
        Ok(()) => eprintln!("  mutants.json -> {}", path.display()),
        Err(e) => eprintln!("warning: could not write {}: {e}", path.display()),
    }
    share
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compare::{compare, Profile, Wraps};
    use crate::oracle::Answers;
    use crate::post::Judged;
    use crate::vectors::Vector;
    use std::collections::HashMap;

    /// isqrt(10): source and model give the same answer; `right` is Lean's word on it.
    fn agree(right: Option<bool>) -> Verdict {
        let v = Vector::new(vec![10]);
        let m = HashMap::from([(v.key(), "3".to_string())]);
        let mut source = Answers::new(m.clone(), Wraps::Unknown);
        source.judged = right.map(|ok| Judged {
            name: "LeanLift.Post.isqrt".into(),
            says: "".into(),
            held: HashMap::from([(v.key(), ok)]),
        });
        Verdict::assess(&compare(&[v], &source, &m, Profile::Isqrt, None), 0)
    }

    #[test]
    fn a_shared_mistake_is_not_l1() {
        let right = agree(Some(true));
        assert!(right.accepted() && right.level == Level::L1Conformant);
        let wrong = agree(Some(false));
        assert!(wrong.conformant && !wrong.accepted());
        assert!(wrong.level == Level::L0Typechecks);
        assert_eq!(wrong.postcondition, Some((0, 1)));
        // Nobody asked Lean: that is not a pass.
        assert!(!agree(None).accepted());
    }
}
