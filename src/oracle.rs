//! The source oracle (SPEC §6): the source implementation is ground truth.
//! Dispatch by language:
//!   - C++ / Go: compile source + a generated typed runner, execute per vector.
//!     The compiler emits the correct ABI for any arity/width. These languages
//!     WRAP on unsigned overflow, so the oracle always returns a number.
//!     The C++ also says which inputs wrapped (`cpp_wraps`).
//!   - Rust: compile the real crate with overflow checks on and call it. A panic
//!     is reported as `OVERFLOW`, like the extracted model's `fail`.
//!   - Solidity: execute on an EVM (see `oracle_sol`). Checked arithmetic can
//!     REVERT, so the oracle may emit the `OVERFLOW` token like the Lean side.
//!
//! Results come back as a map from input key (`"a b c …"`) to a decimal string
//! or the `OVERFLOW` token.

use crate::compare::Wraps;
use crate::lang::Lang;
use crate::post::{self, Judged};
use crate::sig::Signature;
use crate::vectors::Vector;
use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::path::Path;
use std::process::Command;

/// What the source answers on the vectors.
pub struct Answers {
    /// Input key → decimal result or `OVERFLOW`.
    pub values: HashMap<String, String>,
    pub wraps: Wraps,
    /// Which of them are right, by the postcondition in Lean, if there is one and
    /// [`Answers::judge`] asked.
    pub judged: Option<Judged>,
}

impl Answers {
    pub fn new(values: HashMap<String, String>, wraps: Wraps) -> Answers {
        Answers { values, wraps, judged: None }
    }

    /// Hold the answers to `fn_name`'s postcondition in Lean.
    pub fn judge(&mut self, fn_name: &str, vectors: &[Vector], work_dir: &Path) -> Result<(), String> {
        self.judged = post::judge(fn_name, vectors, &self.values, work_dir)?;
        Ok(())
    }
}

pub fn run(
    lang: Lang,
    source: &Path,
    symbol: &str,
    sig: &Signature,
    vectors: &[Vector],
    work_dir: &Path,
) -> Result<Answers, String> {
    let vec_file = write_vectors(vectors, work_dir)?;
    let values = match lang {
        Lang::Cpp => oracle_cpp(source, symbol, sig, &vec_file, work_dir),
        Lang::Go => oracle_go(source, symbol, sig, &vec_file, work_dir),
        Lang::Rust => oracle_rust(source, symbol, sig, &vec_file, work_dir),
        Lang::Solidity => crate::oracle_sol::run(source, symbol, sig, vectors, work_dir),
    }?;
    let wraps = match lang {
        Lang::Rust => Wraps::Never,
        Lang::Cpp if !sig.is_float() => cpp_wraps(source, symbol, sig, &vec_file, work_dir)
            .map(Wraps::Reported)
            .unwrap_or_else(|e| {
                eprintln!("  warning: the C++ cannot report its own wraps ({e}); using the written rule alone");
                Wraps::Unknown
            }),
        _ => Wraps::Unknown,
    };
    Ok(Answers::new(values, wraps))
}

/// Ask the source again: the program [`run`] built for it in `work_dir`, on other
/// vectors. Solidity has no such program and is run afresh.
pub fn again(
    lang: Lang,
    source: &Path,
    symbol: &str,
    sig: &Signature,
    before: &Answers,
    vectors: &[Vector],
    work_dir: &Path,
) -> Result<Answers, String> {
    let vec_file = write_vectors(vectors, work_dir)?;
    let values = match lang {
        Lang::Cpp => run_bin(&work_dir.join("oracle_cpp"), &vec_file)?,
        Lang::Go => run_bin(&work_dir.join("go-oracle/oracle_go"), &vec_file)?,
        Lang::Rust => run_bin(&work_dir.join("rust-oracle/oracle_rust"), &vec_file)?,
        Lang::Solidity => crate::oracle_sol::run(source, symbol, sig, vectors, work_dir)?,
    };
    let wraps = match &before.wraps {
        Wraps::Reported(_) => Wraps::Reported(read_wraps(&work_dir.join("oracle_wraps"), &vec_file)?),
        other => other.clone(),
    };
    Ok(Answers::new(values, wraps))
}

/// Hold a second reference in another language against the first: same value, or
/// the first panicked where the C++ wrapped. Returns the inputs that differ.
pub fn disagreements(main: &Answers, mirror: &Answers, vectors: &[Vector]) -> Vec<String> {
    let differs = |k: &String| match (main.values.get(k), mirror.values.get(k)) {
        (Some(a), Some(_)) if a == "OVERFLOW" => {
            matches!(&mirror.wraps, Wraps::Reported(w) if !w.contains(k))
        }
        (Some(a), Some(b)) => a != b,
        _ => true,
    };
    vectors.iter().map(Vector::key).filter(|k| differs(k)).collect()
}

fn write_vectors(vectors: &[Vector], work_dir: &Path) -> Result<std::path::PathBuf, String> {
    let vec_file = work_dir.join("vectors.txt");
    let mut f =
        std::fs::File::create(&vec_file).map_err(|e| format!("cannot write vectors: {e}"))?;
    for v in vectors {
        writeln!(f, "{}", v.key()).unwrap();
    }
    Ok(vec_file)
}

/// Parse `args => result` lines from a runner's stdout into the result map.
fn parse_lines(stdout: &str) -> HashMap<String, String> {
    let mut map = HashMap::new();
    for line in stdout.lines() {
        if let Some((lhs, rhs)) = line.split_once("=>") {
            map.insert(lhs.trim().to_string(), rhs.trim().to_string());
        }
    }
    map
}

// ---- C++ -------------------------------------------------------------------

fn oracle_cpp(
    source: &Path,
    symbol: &str,
    sig: &Signature,
    vec_file: &Path,
    work_dir: &Path,
) -> Result<HashMap<String, String>, String> {
    let runner = work_dir.join("oracle_runner.cpp");
    let src = if sig.is_float() { cpp_float_runner(symbol, sig) } else { cpp_runner(symbol, sig) };
    std::fs::write(&runner, src).map_err(|e| format!("cannot write runner: {e}"))?;
    let bin = work_dir.join("oracle_cpp");
    // `-ffp-contract=off` forbids FMA contraction so a `a*b + c*d` matches the
    // model op-for-op; this is what makes the f64 oracle bit-exact vs Lean's
    // native `Float`. (Harmless for the integer kernels.)
    let st = Command::new("clang++")
        .args(["-std=c++23", "-O2", "-ffp-contract=off"])
        .arg(&runner)
        .arg(source)
        .arg("-o")
        .arg(&bin)
        .status()
        .map_err(|e| format!("failed to invoke clang++: {e}"))?;
    if !st.success() {
        return Err(format!("clang++ failed to build the oracle for {}", source.display()));
    }
    run_bin(&bin, vec_file)
}

/// The inputs on which the C++ wraps, by its own account: the source is built a
/// second time with clang's unsigned-overflow check, whose handlers only set a
/// flag. The flag is read and cleared after each call. Arithmetic in `uint8_t` and
/// `uint16_t` is done in `int` and narrowed, which this check does not see.
fn cpp_wraps(
    source: &Path,
    symbol: &str,
    sig: &Signature,
    vec_file: &Path,
    work_dir: &Path,
) -> Result<HashSet<String>, String> {
    let obj = work_dir.join("oracle_wraps.o");
    let st = Command::new("clang++")
        .args(["-std=c++23", "-O2", "-fsanitize=unsigned-integer-overflow"])
        .args(["-fsanitize-minimal-runtime", "-c"])
        .arg(source)
        .arg("-o")
        .arg(&obj)
        .output()
        .map_err(|e| format!("failed to invoke clang++: {e}"))?;
    if !st.status.success() {
        return Err("clang++ has no unsigned-overflow check".into());
    }
    let n = sig.arity();
    let fmt = vec!["%llu"; n].join(" ");
    let names = |p: &str| (0..n).map(|i| format!("{p}a{i}")).collect::<Vec<_>>().join(", ");
    let handlers = ["add", "sub", "mul", "negate"]
        .map(|op| format!("extern \"C\" void __ubsan_handle_{op}_overflow_minimal() {{ wrapped = 1; }}\n"))
        .concat();
    let src = format!(
        "// generated by leanlift — which inputs make the source wrap\n\
         #include <cstdint>\n#include <cstdio>\n\n\
         static volatile int wrapped = 0;\n{handlers}\
         extern \"C\" {ret} {symbol}({args});\n\n\
         int main(int argc, char** argv) {{\n\
         \x20 if (argc < 2) return 2;\n\
         \x20 FILE* f = fopen(argv[1], \"r\");\n  if (!f) return 3;\n\
         \x20 char line[8192];\n\
         \x20 while (fgets(line, sizeof line, f)) {{\n\
         \x20   unsigned long long {vars};\n\
         \x20   if (sscanf(line, \"{fmt}\", {addrs}) != {n}) continue;\n\
         \x20   wrapped = 0;\n\
         \x20   volatile {ret} r = {symbol}({call}); (void)r;\n\
         \x20   printf(\"{fmt} => %d\\n\", {vars}, wrapped);\n\
         \x20 }}\n  return 0;\n}}\n",
        ret = sig.ret.c_name(),
        args = sig.args.iter().map(|t| t.c_name()).collect::<Vec<_>>().join(", "),
        vars = names(""),
        addrs = names("&"),
        call = (0..n).map(|i| format!("({})a{i}", sig.args[i].c_name())).collect::<Vec<_>>().join(", "),
    );
    let runner = work_dir.join("oracle_wraps.cpp");
    std::fs::write(&runner, src).map_err(|e| format!("cannot write runner: {e}"))?;
    let bin = work_dir.join("oracle_wraps");
    let st = Command::new("clang++")
        .args(["-std=c++23", "-O2"])
        .arg(&runner)
        .arg(&obj)
        .arg("-o")
        .arg(&bin)
        .output()
        .map_err(|e| format!("failed to invoke clang++: {e}"))?;
    if !st.status.success() {
        return Err("the overflow check did not link".into());
    }
    read_wraps(&bin, vec_file)
}

fn read_wraps(bin: &Path, vec_file: &Path) -> Result<HashSet<String>, String> {
    let flags = run_bin(bin, vec_file)?;
    Ok(flags.into_iter().filter(|(_, v)| v == "1").map(|(k, _)| k).collect())
}

fn cpp_runner(symbol: &str, sig: &Signature) -> String {
    let n = sig.arity();
    let arg_decl = sig.args.iter().map(|t| t.c_name()).collect::<Vec<_>>().join(", ");
    let scan_fmt = vec!["%llu"; n].join(" ");
    let scan_addr = (0..n).map(|i| format!("&a{i}")).collect::<Vec<_>>().join(", ");
    let call_args =
        (0..n).map(|i| format!("({})a{i}", sig.args[i].c_name())).collect::<Vec<_>>().join(", ");
    let print_fmt = format!("{} => %llu\\n", vec!["%llu"; n].join(" "));
    let print_args = {
        let mut s = (0..n).map(|i| format!("a{i}")).collect::<Vec<_>>();
        s.push("(unsigned long long)r".to_string());
        s.join(", ")
    };
    let decls = (0..n).map(|i| format!("unsigned long long a{i}=0;")).collect::<Vec<_>>().join(" ");
    format!(
        "// generated by leanlift — typed differential-test runner\n\
         #include <cstdint>\n#include <cstdio>\n\n\
         extern \"C\" {ret} {symbol}({arg_decl});\n\n\
         int main(int argc, char** argv) {{\n\
         \x20 if (argc < 2) return 2;\n\
         \x20 FILE* f = fopen(argv[1], \"r\");\n  if (!f) return 3;\n\
         \x20 char line[8192];\n\
         \x20 while (fgets(line, sizeof line, f)) {{\n\
         \x20   {decls}\n\
         \x20   if (sscanf(line, \"{scan_fmt}\", {scan_addr}) != {n}) continue;\n\
         \x20   {ret} r = {symbol}({call_args});\n\
         \x20   printf(\"{print_fmt}\", {print_args});\n\
         \x20 }}\n  return 0;\n}}\n",
        ret = sig.ret.c_name(),
    )
}

/// Float oracle runner: each arg arrives as an **IEEE bit pattern** (decimal),
/// is `memcpy`d into the float type, the kernel runs, and the result's bit
/// pattern is printed. NaN payloads collapse to the `NAN` token and `-0.0`
/// collapses to `0` so the comparison is canonical (both runners do the same).
fn cpp_float_runner(symbol: &str, sig: &Signature) -> String {
    let n = sig.arity();
    let f = sig.float_ty();
    let fty = f.c_name(); // double / float
    let carrier = f.carrier_c(); // uint64_t / uint32_t
    let nbytes = (f.bits() / 8) as usize;
    let signmask = format!("(({carrier})1 << {})", f.bits() - 1);

    let arg_decl = std::iter::repeat(fty).take(n).collect::<Vec<_>>().join(", ");
    let scan_fmt = vec!["%llu"; n].join(" ");
    let scan_addr = (0..n).map(|i| format!("&a{i}")).collect::<Vec<_>>().join(", ");
    let decls = (0..n).map(|i| format!("unsigned long long a{i}=0;")).collect::<Vec<_>>().join(" ");
    let call_args = (0..n).map(|i| format!("fval(a{i})")).collect::<Vec<_>>().join(", ");
    let echo = vec!["%llu"; n].join(" ");
    let echo_args = (0..n).map(|i| format!("a{i}")).collect::<Vec<_>>().join(", ");

    format!(
        "// generated by leanlift — float differential-test runner (bit-exact)\n\
         #include <cstdint>\n#include <cstdio>\n#include <cstring>\n\n\
         extern \"C\" {fty} {symbol}({arg_decl});\n\n\
         static {carrier} fbits({fty} d) {{ {carrier} u; std::memcpy(&u, &d, {nbytes}); return u; }}\n\
         static {fty} fval(unsigned long long u) {{ {carrier} c = ({carrier})u; {fty} d; std::memcpy(&d, &c, {nbytes}); return d; }}\n\n\
         int main(int argc, char** argv) {{\n\
         \x20 if (argc < 2) return 2;\n\
         \x20 FILE* fp = fopen(argv[1], \"r\");\n  if (!fp) return 3;\n\
         \x20 char line[8192];\n\
         \x20 while (fgets(line, sizeof line, fp)) {{\n\
         \x20   {decls}\n\
         \x20   if (sscanf(line, \"{scan_fmt}\", {scan_addr}) != {n}) continue;\n\
         \x20   {fty} r = {symbol}({call_args});\n\
         \x20   if (r != r) {{ printf(\"{echo} => NAN\\n\", {echo_args}); continue; }}\n\
         \x20   {carrier} rb = fbits(r);\n\
         \x20   if (rb == {signmask}) rb = 0;  // -0.0 -> +0.0\n\
         \x20   printf(\"{echo} => %llu\\n\", {echo_args}, (unsigned long long)rb);\n\
         \x20 }}\n  return 0;\n}}\n",
    )
}

// ---- Go --------------------------------------------------------------------

fn oracle_go(
    source: &Path,
    symbol: &str,
    sig: &Signature,
    vec_file: &Path,
    work_dir: &Path,
) -> Result<HashMap<String, String>, String> {
    // Go is one-package-per-dir: stage the kernel + a generated main together.
    let dir = work_dir.join("go-oracle");
    let _ = std::fs::create_dir_all(&dir);
    std::fs::copy(source, dir.join("kernel.go"))
        .map_err(|e| format!("cannot stage go source: {e}"))?;
    std::fs::write(dir.join("runner.go"), go_runner(symbol, sig))
        .map_err(|e| format!("cannot write go runner: {e}"))?;
    std::fs::write(dir.join("go.mod"), "module leanlift_oracle\n\ngo 1.20\n")
        .map_err(|e| format!("cannot write go.mod: {e}"))?;

    let bin = dir.join("oracle_go");
    // -buildvcs=false: the staged dir lives under the system temp dir; if any
    // ancestor happens to be a git repo (or an unreadable one), go's VCS
    // stamping fails the build for a binary that never needed stamping.
    let st = Command::new("go")
        .args(["build", "-buildvcs=false", "-o"])
        .arg(&bin)
        .arg(".")
        .current_dir(&dir)
        .status()
        .map_err(|e| format!("failed to invoke go: {e}"))?;
    if !st.success() {
        return Err(format!("go build failed for {}", source.display()));
    }
    run_bin(&bin, vec_file)
}

fn go_runner(symbol: &str, sig: &Signature) -> String {
    let n = sig.arity();
    let decls = (0..n).map(|i| format!("a{i}")).collect::<Vec<_>>().join(", ");
    let addrs = (0..n).map(|i| format!("&a{i}")).collect::<Vec<_>>().join(", ");
    let call = (0..n)
        .map(|i| format!("{}(a{i})", sig.args[i].go_name()))
        .collect::<Vec<_>>()
        .join(", ");
    let fmt = format!("{} => %d\\n", vec!["%d"; n].join(" "));
    let print_args = {
        let mut s = (0..n).map(|i| format!("a{i}")).collect::<Vec<_>>();
        s.push("uint64(r)".to_string());
        s.join(", ")
    };
    format!(
        "// generated by leanlift — typed differential-test runner\n\
         package main\n\nimport (\n\t\"bufio\"\n\t\"fmt\"\n\t\"os\"\n)\n\n\
         func main() {{\n\
         \tf, err := os.Open(os.Args[1])\n\tif err != nil {{ os.Exit(3) }}\n\tdefer f.Close()\n\
         \tsc := bufio.NewScanner(f)\n\tsc.Buffer(make([]byte, 1024*1024), 1024*1024)\n\
         \tfor sc.Scan() {{\n\
         \t\tvar {decls} uint64\n\
         \t\tnn, _ := fmt.Sscan(sc.Text(), {addrs})\n\
         \t\tif nn != {n} {{ continue }}\n\
         \t\tr := {symbol}({call})\n\
         \t\tfmt.Printf(\"{fmt}\", {print_args})\n\
         \t}}\n}}\n",
    )
}

// ---- Rust ------------------------------------------------------------------

/// The real Rust function, in its own crate as written, with overflow checks on:
/// the semantics Charon+Aeneas model. The crate must have no dependencies.
fn oracle_rust(
    source: &Path,
    symbol: &str,
    sig: &Signature,
    vec_file: &Path,
    work_dir: &Path,
) -> Result<HashMap<String, String>, String> {
    let dir = work_dir.join("rust-oracle");
    let _ = std::fs::create_dir_all(&dir);
    let runner = dir.join("runner.rs");
    std::fs::write(&runner, rust_runner(symbol, sig))
        .map_err(|e| format!("cannot write rust runner: {e}"))?;
    let lib = dir.join("libkernel.rlib");
    let bin = dir.join("oracle_rust");
    let rustc = |args: &[&std::ffi::OsStr]| -> Result<(), String> {
        let out = Command::new("rustc")
            .args(["--edition", "2021", "-O", "-C", "overflow-checks=on", "-C", "panic=unwind"])
            .args(args)
            .output()
            .map_err(|e| format!("failed to invoke rustc: {e}"))?;
        if out.status.success() {
            return Ok(());
        }
        let err = String::from_utf8_lossy(&out.stderr);
        Err(format!("rustc failed to build the oracle for {}:\n{err}", source.display()))
    };
    let mut link = std::ffi::OsString::from("kernel=");
    link.push(&lib);
    rustc(&["--crate-type=rlib".as_ref(), "--crate-name=kernel".as_ref(), source.as_ref(),
        "-o".as_ref(), lib.as_ref()])?;
    rustc(&[runner.as_ref(), "--extern".as_ref(), &link, "-o".as_ref(), bin.as_ref()])?;
    run_bin(&bin, vec_file)
}

fn rust_runner(symbol: &str, sig: &Signature) -> String {
    let n = sig.arity();
    let call = (0..n).map(|i| format!("a[{i}] as {}", sig.args[i].rust_name())).collect::<Vec<_>>().join(", ");
    format!(
        "// generated by leanlift — typed differential-test runner\n\
         fn main() {{\n\
         \x20   std::panic::set_hook(Box::new(|_| {{}}));\n\
         \x20   let file = std::env::args().nth(1).expect(\"vector file\");\n\
         \x20   for line in std::fs::read_to_string(file).expect(\"vectors\").lines() {{\n\
         \x20       let a: Vec<u64> = line.split_whitespace().filter_map(|x| x.parse().ok()).collect();\n\
         \x20       if a.len() != {n} {{ continue; }}\n\
         \x20       match std::panic::catch_unwind(|| kernel::{symbol}({call})) {{\n\
         \x20           Ok(r) => println!(\"{{line}} => {{r}}\"),\n\
         \x20           Err(_) => println!(\"{{line}} => OVERFLOW\"),\n\
         \x20       }}\n\
         \x20   }}\n}}\n",
    )
}

// ---- shared ----------------------------------------------------------------

fn run_bin(bin: &Path, vec_file: &Path) -> Result<HashMap<String, String>, String> {
    let out = Command::new(bin)
        .arg(vec_file)
        .output()
        .map_err(|e| format!("failed to run oracle: {e}"))?;
    if !out.status.success() {
        return Err(format!("oracle runner exited with {}", out.status));
    }
    Ok(parse_lines(&String::from_utf8_lossy(&out.stdout)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sig::{IntType, Ty};

    fn dir(name: &str) -> std::path::PathBuf {
        let d = std::env::temp_dir().join(format!("leanlift-oracle-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    fn u64s(n: usize) -> Signature {
        Signature { args: vec![Ty::Int(IntType::U64); n], ret: Ty::Int(IntType::U64) }
    }

    // `t >= stop` returns before the multiply, so only the ramp can overflow.
    const D: u64 = 1 << 63;
    fn ramp_vectors() -> Vec<Vector> {
        [[10, 0, 10, 5], [D, 1, 1000, 500], [D, 1, 1000, 1000], [D, 1, 1000, 1]]
            .map(|a| Vector::new(a.to_vec()))
            .to_vec()
    }

    #[test]
    fn rust_runs_the_real_crate_and_reports_a_panic() {
        let d = dir("rust");
        let src = Path::new("examples/rust-kernels/src/lib.rs");
        let a = run(Lang::Rust, src, "streamed", &u64s(4), &ramp_vectors(), &d).unwrap();
        let at = |v: &Vector| a.values[&v.key()].clone();
        let got: Vec<String> = ramp_vectors().iter().map(at).collect();
        assert_eq!(got, ["5", "OVERFLOW", &D.to_string(), "0"]);
        assert_eq!(a.wraps, Wraps::Never);
        let _ = std::fs::remove_dir_all(d);
    }

    #[test]
    fn cpp_reports_its_own_wraps() {
        if Command::new("clang++").arg("--version").output().is_err() {
            return; // no C++ oracle on this machine
        }
        let d = dir("cpp");
        let src = Path::new("examples/streamed/streamed.cpp");
        let a = run(Lang::Cpp, src, "streamed", &u64s(4), &ramp_vectors(), &d).unwrap();
        assert_eq!(a.wraps, Wraps::Reported(HashSet::from([ramp_vectors()[1].key()])));
        let _ = std::fs::remove_dir_all(d);
    }

    #[test]
    fn a_mirror_must_give_the_same_answers() {
        let vs = ramp_vectors();
        let ans = |vals: [&str; 4], wraps: Wraps| {
            Answers::new(vs.iter().map(Vector::key).zip(vals.map(str::to_string)).collect(), wraps)
        };
        let rust = ans(["5", "OVERFLOW", "9", "0"], Wraps::Never);
        let wrapped = Wraps::Reported(HashSet::from([vs[1].key()]));
        assert!(disagreements(&rust, &ans(["5", "7", "9", "0"], wrapped.clone()), &vs).is_empty());
        // A different value, and a panic where the C++ did not wrap.
        assert_eq!(disagreements(&rust, &ans(["6", "7", "9", "0"], wrapped), &vs), [vs[0].key()]);
        assert_eq!(disagreements(&rust, &ans(["5", "7", "9", "0"], Wraps::Reported(HashSet::new())), &vs), [vs[1].key()]);
    }
}
