//! `lift` — leanlift CLI (SPEC §9).
//!
//! M0 slice: `lift verify <example> [--out report.json]`
//!   1. ensure the audited Lean support library is compiled
//!   2. generate deterministic vectors for the example
//!   3. compile source + a typed runner → run it (the native oracle)
//!   4. run the Lean candidate over the same vectors (the L0 gate)
//!   5. bit-exact compare + classify divergences against the profile
//!   6. emit a human report + report.json, and a 0/nonzero exit code
//!
//! "LLM proposes, algorithm disposes" — the candidate here is hand-written, but
//! the validation path is the real one the LLM/Aeneas front-ends plug into.

mod check;
mod compare;
mod domain;
mod examples;
mod frontend;
mod gate;
mod harness;
mod jobs;
mod lang;
mod leanrt;
mod loaded;
mod models;
mod mutants;
mod post;
mod oracle;
mod oracle_sol;
mod propose;
mod prove;
mod report;
mod shrink;
mod sig;
mod vectors;

use std::path::{Path, PathBuf};
use std::process::{exit, Command};

struct Args {
    example: String,
    lean_path: PathBuf,
    out: PathBuf,
    candidate: Option<PathBuf>,
    lane: String,
    /// Float comparison tolerance (`--float-tol`); `None` ⇒ bit-exact (the default).
    float_tol: Option<compare::FloatTol>,
}

fn usage() -> ! {
    eprintln!(
        "usage:\n\
        \x20 lift verify <example> [--lean <candidate.lean>] [--lean-path <dir>] [--lane <name>] [--out <report.json>] [--float-tol <spec>]\n\
        \x20     bit-exact differential validation (L1). --lean overrides the example's candidate.\n\
        \x20     --float-tol relaxes float comparison (float kernels only): exact|ulp:N|rel:E|abs:E\n\
        \x20     (default exact; within-tolerance rounding divergences are reported, not failed).\n\
        \x20     --lane selects the C++→Lean backend for cpp-* examples: claude|skill|gemma|qwen\n\
        \x20     (env LEANLIFT_LANE; default claude). qwen needs LEANLIFT_QWEN_URL or it is skipped.\n\
        \x20 lift mutants <example> [--lean <candidate.lean>] [--float-tol <spec>] [--min <percent>] [--out <mutants.json>]\n\
        \x20     plant one small error at a time in the hand-written model and count how many the\n\
        \x20     vectors catch. Exit 1 below --min (default 95).\n\
        \x20 lift prove  <example> [--out <proof.json>]\n\
        \x20     discharge the example's proof obligation on the extracted model (L3, Aeneas only).\n\
        \x20 lift propose [--list|--selfcheck] [--lane <name>] [--goals <goals.toml>] [--out <dir>]\n\
        \x20     a model writes the proof, the Lean kernel decides (L3). See docs/PROPOSE.md.\n\
        \x20 lift check <folder>… | --guide <folder>…\n\
        \x20     real C++, CUDA, Rust or Go against one Lean definition: tested, proved, or neither. See docs/CHECK.md.\n\
        \x20 lift jobs <MB> [--room]\n\
        \x20     how many programs of that size fit in the free memory, at most one per core.\n\
        \x20     --room: exit 1 when one more does not fit now.\n\
        \x20 lift model check <file> [--bound N] [--out <model-report.json>]\n\
        \x20     behavioural-model checker (M1); family auto-detected. See docs/PLAN-models.md.\n\
        \x20 lift fpga info <design.aria.json>\n\
        \x20     ingest an Aria-HDL IR-JSON export (aria-hdl --emit-ir-json). See docs/PLAN-fpga.md.\n\n\
        \x20 examples: {}\n",
        examples::NAMES.join(", ")
    );
    exit(2);
}

fn parse_verify_args(a: Vec<String>) -> Args {

    let mut example: Option<String> = None;
    let mut lean_path = PathBuf::from("lean");
    let mut out = PathBuf::from("report.json");
    let mut candidate: Option<PathBuf> = None;
    // The LLM lane (cpp-* examples); flag overrides LEANLIFT_LANE, default claude.
    let mut lane = std::env::var("LEANLIFT_LANE").ok().filter(|s| !s.is_empty())
        .unwrap_or_else(|| "claude".into());
    let mut float_tol: Option<compare::FloatTol> = None;

    let mut i = 0;
    while i < a.len() {
        match a[i].as_str() {
            "--example" => example = Some(take(&a, &mut i)),
            "--lean" => candidate = Some(PathBuf::from(take(&a, &mut i))),
            "--lean-path" => lean_path = PathBuf::from(take(&a, &mut i)),
            "--lane" => lane = take(&a, &mut i),
            "--out" => out = PathBuf::from(take(&a, &mut i)),
            "--float-tol" => {
                float_tol = Some(compare::FloatTol::parse(&take(&a, &mut i)).unwrap_or_else(|e| {
                    eprintln!("error: {e}");
                    exit(2);
                }))
            }
            s if s.starts_with("--") => {
                eprintln!("unknown flag: {s}");
                usage();
            }
            _ => {
                if example.is_some() {
                    usage();
                }
                example = Some(a[i].clone());
            }
        }
        i += 1;
    }

    Args { example: example.unwrap_or_else(|| usage()), lean_path, out, candidate, lane, float_tol }
}

fn take(a: &[String], i: &mut usize) -> String {
    *i += 1;
    a.get(*i).cloned().unwrap_or_else(|| usage())
}

/// Compile every `LeanLift/*.lean` support module to `.olean` if stale/missing.
fn ensure_support_lib(lean_path: &Path) -> Result<(), String> {
    let dir = lean_path.join("LeanLift");
    let entries = std::fs::read_dir(&dir)
        .map_err(|e| format!("cannot read support lib dir {}: {e}", dir.display()))?;
    for entry in entries.flatten() {
        let src = entry.path();
        if src.extension().and_then(|s| s.to_str()) != Some("lean") {
            continue;
        }
        let olean = src.with_extension("olean");
        let stale = match (std::fs::metadata(&olean), std::fs::metadata(&src)) {
            (Ok(o), Ok(s)) => match (o.modified(), s.modified()) {
                (Ok(om), Ok(sm)) => om < sm,
                _ => true,
            },
            _ => true,
        };
        if !stale {
            continue;
        }
        eprintln!("  building support lib: {}", src.display());
        let rel = src.strip_prefix(lean_path).unwrap();
        let status = Command::new("lean")
            .arg("-o")
            .arg(olean.strip_prefix(lean_path).unwrap())
            .arg(rel)
            .current_dir(lean_path)
            .status()
            .map_err(|e| format!("failed to invoke lean: {e}"))?;
        if !status.success() {
            return Err(format!("support lib failed to compile: {}", src.display()));
        }
    }
    Ok(())
}

fn main() {
    let mut argv: Vec<String> = std::env::args().skip(1).collect();
    match argv.first().map(String::as_str) {
        Some("verify") => {
            argv.remove(0);
            verify_cmd(parse_verify_args(argv));
        }
        Some("mutants") => {
            argv.remove(0);
            mutants_cmd(argv);
        }
        Some("prove") => {
            argv.remove(0);
            prove_cmd(argv);
        }
        // For the test scripts: how many programs of so many MB to run at once.
        Some("jobs") => {
            let Some(mb) = argv.get(1).and_then(|s| s.parse().ok()) else { usage() };
            if argv.iter().any(|a| a == "--room") { exit(if jobs::room(mb) { 0 } else { 1 }); }
            println!("{}", jobs::at_once(mb));
        }
        Some("check") => {
            argv.remove(0);
            check::main(argv);
        }
        Some("propose") => {
            argv.remove(0);
            propose::main(argv);
        }
        Some("model") => {
            argv.remove(0);
            models::main(argv);
        }
        Some("fpga") => {
            argv.remove(0);
            models::fpga::main(argv);
        }
        _ => usage(),
    }
}

/// `lift prove <example>` — extract the model and discharge its proof obligation.
fn prove_cmd(a: Vec<String>) {
    let mut example: Option<String> = None;
    let mut out = PathBuf::from("proof.json");
    let mut i = 0;
    while i < a.len() {
        match a[i].as_str() {
            "--out" => out = PathBuf::from(take(&a, &mut i)),
            s if s.starts_with("--") => {
                eprintln!("unknown flag: {s}");
                usage();
            }
            _ => {
                if example.is_some() {
                    usage();
                }
                example = Some(a[i].clone());
            }
        }
        i += 1;
    }
    let name = example.unwrap_or_else(|| usage());
    let ex = examples::lookup(&name).unwrap_or_else(|| {
        eprintln!("unknown example `{name}` (have: {})", examples::NAMES.join(", "));
        exit(2);
    });
    let frag = ex.proof_frag.clone().unwrap_or_else(|| {
        eprintln!("no proof obligation defined for `{}`", ex.name);
        exit(2);
    });
    let work = std::env::temp_dir().join("leanlift-work");
    let _ = std::fs::create_dir_all(&work);
    let (crate_dir, entrypoint) = match &ex.frontend {
        frontend::Frontend::RustAeneas { crate_dir, entrypoint } => {
            (crate_dir.clone(), entrypoint.clone())
        }
        // The cpp2rust chain proves over the same Aeneas extraction — just
        // from the machine-translated crate. Same optional-tool contract as
        // verify: not built is a clean SKIP.
        frontend::Frontend::Cpp2Rust { source, entrypoint } => {
            if !frontend::cpp2rust_available() {
                eprintln!("  cpp2rust not built — run scripts/build_cpp2rust.sh (or set LEANLIFT_CPP2RUST)");
                println!("  level: SKIPPED (cpp2rust not available)");
                exit(0);
            }
            match frontend::cpp2rust_translate(source, entrypoint, &work) {
                Ok(dir) => (dir, entrypoint.clone()),
                Err(e) => {
                    eprintln!("error in cpp2rust front-end: {e}");
                    exit(1);
                }
            }
        }
        _ => {
            eprintln!("`lift prove` currently supports Aeneas-extracted (Rust) examples only");
            exit(2);
        }
    };
    eprintln!("  proving `{}` (L3) — extract model, discharge obligations", ex.name);

    let def = match frontend::extract_rust_def(&crate_dir, &entrypoint, &work) {
        Ok(d) => d,
        Err(e) => {
            eprintln!("error extracting model: {e}");
            exit(1);
        }
    };
    let rep = match prove::prove_aeneas(&def, &frag, &frontend::aeneas_install(), &work) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("\n  level: L1 (proof did NOT close):\n{e}");
            exit(1);
        }
    };

    println!();
    println!("  leanlift certificate — fn `{}`", ex.fn_name);
    println!("  ────────────────────────────────────────────────");
    if rep.proved() {
        println!("  level: L3 proved  (Lean theorems closed, sorry-free)");
    } else if rep.sorry_free {
        println!("  level: L2  —  proof present but rests on an axiom that is not Lean's own");
    } else {
        println!("  level: L2  —  proof present but NOT sorry-free");
    }
    for r in &rep.rejected {
        println!("    ✗ {r}");
    }
    println!();
    println!("  obligations ({}):", rep.theorems.len());
    for t in &rep.theorems {
        println!("    ✓ {t}");
    }
    println!("  axioms  : {}", rep.axioms.join(", "));
    println!("  sorry-free: {}", rep.sorry_free);

    // Optional independent re-certification through the shared le-harnais Lean backend (P1.4).
    // Runtime-optional: enabled by LEANLIFT_LH, and a clean skip when `lh` isn't installed.
    let lh_complete = if std::env::var("LEANLIFT_LH").is_ok() {
        let content = std::fs::read_to_string(work.join("Proofs.lean")).unwrap_or_default();
        let aeneas_lean = frontend::aeneas_install().join("backends/lean");
        match prove::lh_verify(&content, &aeneas_lean) {
            Some(c) => {
                println!("  lh cross-check: complete={c}  (independent, via `lh logic lean4`)");
                Some(c)
            }
            None => {
                eprintln!("  lh cross-check skipped (lh not on PATH or call failed)");
                None
            }
        }
    } else {
        None
    };

    let lib = std::fs::read_to_string(crate_dir.join("src/lib.rs")).unwrap_or_default();
    let crate_src = slice_rust_fn(&lib, &entrypoint).unwrap_or(lib);
    let recipe = PathBuf::from(format!("{}.recipe.md", ex.name));
    if prove::write_recipe(&recipe, ex.name, &crate_src, &def, &rep).is_ok() {
        eprintln!("  recipe  -> {}", recipe.display());
    }
    let lh_field = match lh_complete {
        Some(b) => b.to_string(),
        None => "null".to_string(),
    };
    let _ = std::fs::write(
        &out,
        format!(
            "{{\n  \"fn\": \"{}\",\n  \"level\": \"{}\",\n  \"sorry_free\": {},\n  \"rejected_axioms\": [{}],\n  \"lh_complete\": {},\n  \"theorems\": [{}],\n  \"axioms\": [{}]\n}}\n",
            ex.fn_name,
            if rep.proved() { "L3_proved" } else { "L2_unverified" },
            rep.sorry_free,
            rep.rejected.iter().map(|x| format!("\"{x}\"")).collect::<Vec<_>>().join(", "),
            lh_field,
            rep.theorems.iter().map(|t| format!("\"{t}\"")).collect::<Vec<_>>().join(", "),
            rep.axioms.iter().map(|x| format!("\"{x}\"")).collect::<Vec<_>>().join(", "),
        ),
    );
    eprintln!("  proof.json -> {}", out.display());
    exit(if rep.proved() { 0 } else { 1 });
}

/// Slice `fn <name>( … )` from Rust source: from the signature line down to the
/// first column-0 `}` (for the recipe — avoids dumping the whole file).
fn slice_rust_fn(src: &str, name: &str) -> Option<String> {
    let lines: Vec<&str> = src.lines().collect();
    let start = lines.iter().position(|l| l.contains(&format!("fn {name}(")))?;
    let mut end = lines.len();
    for (i, l) in lines.iter().enumerate().skip(start) {
        if i > start && l.starts_with('}') {
            end = i + 1;
            break;
        }
    }
    Some(lines[start..end].join("\n"))
}

/// The `--float-tol` comparison for `ex`, at its float width.
fn float_compare(ex: &examples::Example, tol: Option<compare::FloatTol>) -> Option<compare::FloatCompare> {
    // A `--float-tol` is meaningful only for a float example; reject it otherwise
    // (fail-closed — silently ignoring it would be a confusing no-op). When set,
    // the result patterns are decoded at the signature's float width.
    match tol {
        Some(tol) => {
            if !ex.signature.is_float() {
                eprintln!("error: --float-tol given but example `{}` is not a float kernel", ex.name);
                exit(2);
            }
            Some(compare::FloatCompare { tol, width: ex.signature.float_ty().bits() })
        }
        None => None,
    }
}

/// The vectors of `ex` and what its source answers on them. Exits if the source
/// cannot be run, a vector is out of range, or a Rust example and its C++ differ.
fn source_side(ex: &examples::Example, work: &Path) -> (domain::Inputs, oracle::Answers) {
    // 2. deterministic vectors: the edges of the stated input range, then the
    //    example's own.
    let inputs = domain::inputs(ex).unwrap_or_else(|e| {
        eprintln!("error: {e}");
        exit(2);
    });
    let vecs = &inputs.vectors;
    eprintln!("  example `{}`: {} vectors (seed {:#018x})", ex.name, vecs.len(), vectors::SEED);

    // 3. source oracle (native for C++/Go/Rust, EVM for Solidity).
    let mut answers = match oracle::run(ex.lang, &ex.source, ex.fn_name, &ex.signature, vecs, work) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("error building/running oracle: {e}");
            exit(1);
        }
    };
    // A Rust example's C++ version must give the same answers, or one is wrong.
    if let Some(mirror) = examples::cpp_mirror(ex.name) {
        match oracle::run(lang::Lang::Cpp, &mirror, ex.fn_name, &ex.signature, vecs, work) {
            Ok(c) => {
                let differ = oracle::disagreements(&answers, &c, vecs);
                if let Some(first) = differ.first() {
                    eprintln!("error: the Rust and {} differ on {} input(s), e.g. {first}", mirror.display(), differ.len());
                    exit(1);
                }
                eprintln!("  mirror: {} gives the same answers", mirror.display());
            }
            // No C++ compiler: the Rust is still the reference.
            Err(e) => eprintln!("  mirror: {} not compared ({e})", mirror.display()),
        }
    }
    // Is the source itself right? Where Lean can say, Lean says.
    if let Err(e) = answers.judge(ex.fn_name, vecs, work) {
        eprintln!("error: {e}");
        exit(1);
    }
    (inputs, answers)
}

/// `lift mutants <example>` — plant errors in the model and count those caught.
fn mutants_cmd(mut a: Vec<String>) {
    let mut min = 95.0;
    if let Some(i) = a.iter().position(|s| s == "--min") {
        min = a.get(i + 1).and_then(|s| s.parse().ok()).unwrap_or_else(|| usage());
        a.drain(i..i + 2);
    }
    let named = a.iter().any(|s| s == "--out");
    let args = parse_verify_args(a);
    let out = if named { args.out.clone() } else { PathBuf::from("mutants.json") };
    let ex = examples::lookup(&args.example).unwrap_or_else(|| {
        eprintln!("unknown example `{}` (have: {})", args.example, examples::NAMES.join(", "));
        exit(2);
    });
    let runner = match (&args.candidate, &ex.frontend) {
        (Some(p), _) => p.clone(),
        (None, frontend::Frontend::Prewritten { runner, .. }) => runner.clone(),
        _ => {
            eprintln!("error: `{}` has no hand-written model; give one with --lean", ex.name);
            exit(2);
        }
    };
    let work = std::env::temp_dir().join("leanlift-work");
    let _ = std::fs::create_dir_all(&work);
    let fail = |e: String| -> ! {
        eprintln!("error: {e}");
        exit(1)
    };
    let float = float_compare(&ex, args.float_tol);
    ensure_support_lib(&args.lean_path).unwrap_or_else(|e| fail(e));
    let (inputs, answers) = source_side(&ex, &work);

    // A count of errors caught means nothing if the model itself fails.
    let model = leanrt::Candidate { runner: runner.clone(), env: leanrt::LeanEnv::Support(args.lean_path.clone()) };
    let start = std::time::Instant::now();
    let lean = leanrt::run(&model, &inputs.vectors, &work).unwrap_or_else(|e| fail(e.0));
    let limit = mutants::limit(start.elapsed());
    let cmp = compare::compare(&inputs.vectors, &answers, &lean, ex.profile, float);
    if !report::Verdict::assess(&cmp, vectors::SEED).accepted() {
        fail(format!("{} itself does not pass; see `lift verify`", runner.display()));
    }
    let all = mutants::run(&ex, &runner, &args.lean_path, &inputs, &answers, float, limit, &work)
        .unwrap_or_else(|e| fail(e));
    let share = report::mutants(ex.name, &all, inputs.vectors.len(), &out);
    exit(if share >= min { 0 } else { 1 });
}

fn verify_cmd(args: Args) {
    let ex = examples::lookup(&args.example).unwrap_or_else(|| {
        eprintln!("unknown example `{}` (have: {})", args.example, examples::NAMES.join(", "));
        exit(2);
    });

    let work = std::env::temp_dir().join("leanlift-work");
    let _ = std::fs::create_dir_all(&work);

    let float = float_compare(&ex, args.float_tol);

    // Resolve the front-end FIRST: an unavailable optional tool must SKIP
    // before we spend a support-lib compile and an oracle build on a box that
    // (by design) may have neither `lean` nor `c++` — the skip contract is
    // "clean exit 0", not "fail on an unrelated missing dependency".
    let frontend = match &args.candidate {
        Some(p) => frontend::Frontend::Prewritten {
            runner: p.clone(),
            lean_path: args.lean_path.clone(),
        },
        None => ex.frontend.clone(),
    };
    // The cpp2rust front-end is an optional external tool: not built is a
    // clean SKIP (exit 0), same contract as an unconfigured LLM lane — CI
    // records the lane as unavailable, not broken.
    if matches!(frontend, frontend::Frontend::Cpp2Rust { .. }) && !frontend::cpp2rust_available() {
        eprintln!("  cpp2rust not built — run scripts/build_cpp2rust.sh (or set LEANLIFT_CPP2RUST)");
        println!("  level: SKIPPED (cpp2rust not available)");
        exit(0);
    }

    // 1. audited Lean support library.
    if let Err(e) = ensure_support_lib(&args.lean_path) {
        eprintln!("error: {e}");
        exit(1);
    }

    // 2. and 3. deterministic vectors, and the source's answers on them.
    let (inputs, answers) = source_side(&ex, &work);
    let vecs = &inputs.vectors;

    // 4. Obtain the candidate via the front-end (resolved above; the sound
    //    Rust path runs Charon+Aeneas here), then run it over the same
    //    vectors — the L0 gate.
    let candidate = match &frontend {
        // The LLM path runs its own propose→difftest→repair loop (it needs the
        // oracle results), and returns the final candidate.
        frontend::Frontend::Llm { max_iters } => {
            // Resolve the translation lane; an unconfigured lane (e.g. qwen with
            // no endpoint) is a SKIP, not a failure — exit 0 so CI can record it.
            let lane = match harness::Lane::resolve(&args.lane) {
                Ok(l) => l,
                Err(reason) => {
                    eprintln!("  lane `{}` skipped: {reason}", args.lane);
                    println!("  level: SKIPPED (lane `{}` not available)", args.lane);
                    exit(0);
                }
            };
            match harness::run_llm(
                ex.lang, &ex.source, ex.fn_name, &ex.signature, vecs, &answers, ex.profile, float,
                &args.lean_path, &work, *max_iters, &lane,
            ) {
                Ok(o) => {
                    eprintln!("  harness: settled after {} iter(s), conformant={}", o.iters, o.conformant);
                    o.candidate
                }
                Err(e) => {
                    eprintln!("error in LLM front-end: {e}");
                    exit(1);
                }
            }
        }
        other => match other.produce(&ex.signature, &work) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("error in front-end: {e}");
                exit(1);
            }
        },
    };
    let lean = match leanrt::run(&candidate, vecs, &work) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("\n  level: L0 FAILED — candidate did not typecheck/run:\n");
            eprintln!("{}", e.0);
            exit(1);
        }
    };

    // 5. compare + classify.
    let cmp = compare::compare(vecs, &answers, &lean, ex.profile, float);
    let verdict = report::Verdict::assess(&cmp, vectors::SEED);

    // 6. a failure, made as small as it gets.
    let sides = shrink::Sides {
        lang: ex.lang, source: &ex.source, fn_name: ex.fn_name, sig: &ex.signature, profile: ex.profile,
        float, answers: &answers, candidate: &candidate, work_dir: &work,
    };
    let smallest = sides.smallest(&cmp);

    // 7. report.
    report::print_human(&cmp, &verdict, ex.fn_name, &inputs, smallest.as_ref(), &ex.signature);
    if let Err(e) = report::write_json(&cmp, &verdict, ex.fn_name, &inputs, smallest.as_ref(), &args.out) {
        eprintln!("warning: could not write {}: {e}", args.out.display());
    } else {
        eprintln!("  report.json -> {}", args.out.display());
    }

    exit(if verdict.accepted() { 0 } else { 1 });
}
