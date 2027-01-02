//! The gates (`lean/ProofGate.lean`, `lean/CheckGate.lean`) as compiled programs.
//!
//! `lean --run Gate.lean` elaborates the gate's source and then interprets it, every
//! time, which takes far longer than the check itself. Here Lean compiles that same
//! source to a program once and the program is kept. The verdict is the gate's own:
//! only the way it is started changes.
//!
//! What is kept sits beside the gate's source, in `.native/`, so whoever could replace
//! the program could already replace the source. It is used only if its `key` file holds
//! exactly the sources, the toolchain and the place of that toolchain that are in use
//! now: byte for byte, not a hash. If anything here fails, the gate is interpreted as
//! before. `LEANLIFT_GATE=interpreted` asks for that.

use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;

/// A compiled gate and the toolchain it belongs to.
#[derive(Clone)]
pub struct Native {
    exe: PathBuf,
    sysroot: PathBuf,
}

impl Native {
    /// The program, told where its toolchain is, so that it does not ask `lean`.
    pub fn command(&self) -> Command {
        self.command_after(&[])
    }

    /// The same, behind a prefix such as `unshare -rn`.
    pub fn command_after(&self, prefix: &[String]) -> Command {
        let exe = self.exe.as_os_str();
        let mut words = prefix.iter().map(|w| w.as_ref()).chain([exe]);
        let mut c = Command::new(words.next().unwrap_or(exe));
        c.args(words).env("LEAN_SYSROOT", &self.sysroot);
        c
    }
}

/// The gate at `source` as a program, compiled now if it is not there yet. `libs` are
/// the repository's own modules that it imports, below the gate's folder (`LeanLift/Claim.lean`),
/// each after those it imports. `lean` starts the Lean that the check uses. `None`: interpret it.
pub fn native(source: &Path, libs: &[&str], lean: &dyn Fn() -> Command) -> Option<Native> {
    static DONE: Mutex<Option<HashMap<(PathBuf, PathBuf), Option<Native>>>> = Mutex::new(None);
    if std::env::var("LEANLIFT_GATE").is_ok_and(|v| v == "interpreted") {
        return None;
    }
    let sysroot = PathBuf::from(ask(lean(), &["--print-prefix"])?);
    let mut done = DONE.lock().unwrap_or_else(|e| e.into_inner());
    done.get_or_insert_with(HashMap::new)
        .entry((source.to_path_buf(), sysroot.clone()))
        .or_insert_with(|| match find_or_build(source, libs, &sysroot) {
            Ok(exe) => Some(Native { exe, sysroot }),
            Err(why) => {
                eprintln!("  {} is interpreted, which is slower: {why}", source.display());
                None
            }
        })
        .clone()
}

fn ask(mut c: Command, args: &[&str]) -> Option<String> {
    let out = c.args(args).stdin(Stdio::null()).output().ok().filter(|o| o.status.success())?;
    Some(String::from_utf8(out.stdout).ok()?.trim().to_string()).filter(|s| !s.is_empty())
}

/// Everything the program depends on, in full.
fn key(source: &Path, libs: &[&str], sysroot: &Path) -> Result<Vec<u8>, String> {
    let lean = sysroot.join("bin/lean");
    let version = ask(Command::new(&lean), &["--version"]).ok_or("`lean --version` failed")?;
    let mut k = format!("{version}\n{}\n", sysroot.display()).into_bytes();
    // A toolchain rebuilt in place keeps its version and path, not its files' times.
    let when = |p: &Path| fs::metadata(p).and_then(|m| Ok((m.len(), m.modified()?))).map_err(|e| format!("{}: {e}", p.display()));
    k.extend(format!("{:?}\n", when(&lean)?).bytes());
    for f in std::iter::once(source.to_path_buf()).chain(libs.iter().map(|l| root(source).join(l))) {
        let text = fs::read(&f).map_err(|e| format!("{}: {e}", f.display()))?;
        k.extend(format!("{} {}\n", f.display(), text.len()).bytes());
        k.extend(text);
    }
    Ok(k)
}

fn root(source: &Path) -> &Path {
    source.parent().unwrap_or(Path::new("."))
}

fn find_or_build(source: &Path, libs: &[&str], sysroot: &Path) -> Result<PathBuf, String> {
    let key = key(source, libs, sysroot)?;
    let name = source.file_stem().and_then(|s| s.to_str()).ok_or("the gate has no name")?;
    // The name only keeps versions apart; the key decides.
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in &key { h = (h ^ *b as u64).wrapping_mul(0x0000_0100_0000_01b3); }
    let store = root(source).join(".native");
    let dir = store.join(format!("{name}-{h:016x}"));
    let exe = dir.join(name);
    let usable = || fs::read(dir.join("key")).is_ok_and(|k| k == key) && exe.is_file();
    if usable() { return Ok(exe); }

    eprintln!("  compiling {} (once for each version of it and of Lean)", source.display());
    // Under another name until it is whole: other processes may look at the same time.
    let tmp = store.join(format!("{name}-{h:016x}.{}", std::process::id()));
    let built = build(source, libs, sysroot, &tmp, name, &key);
    if built.is_ok() && fs::rename(&tmp, &dir).is_err() && !usable() {
        // Something else has the name: what is left of a broken one.
        let _ = fs::remove_dir_all(&dir);
        let _ = fs::rename(&tmp, &dir);
    }
    let _ = fs::remove_dir_all(&tmp);
    built?;
    if usable() { Ok(exe) } else { Err(format!("{} could not be written", dir.display())) }
}

fn build(source: &Path, libs: &[&str], sysroot: &Path, tmp: &Path, name: &str, key: &[u8]) -> Result<(), String> {
    fs::create_dir_all(tmp).map_err(|e| format!("{}: {e}", tmp.display()))?;
    let run = |mut c: Command| -> Result<(), String> {
        let o = c.current_dir(tmp).env("LEAN_PATH", tmp).env_remove("LEAN_SYSROOT").stdin(Stdio::null()).output().map_err(|e| e.to_string())?;
        let said = [o.stdout, o.stderr].map(|s| String::from_utf8_lossy(&s).into_owned()).concat();
        if o.status.success() { Ok(()) } else { Err(format!("it did not compile: {}", said.lines().take(5).collect::<Vec<_>>().join(" | "))) }
    };
    // Copies, so that what is compiled is what the key was made of.
    let gate = format!("{name}.lean");
    let mut c_files = Vec::new();
    for f in libs.iter().map(|l| l.to_string()).chain([gate]) {
        let to = tmp.join(&f);
        fs::create_dir_all(to.parent().unwrap()).and_then(|_| fs::copy(root(source).join(&f), &to)).map_err(|e| format!("{f}: {e}"))?;
        let (c_file, olean) = (format!("{f}.c"), to.with_extension("olean"));
        let mut c = Command::new(sysroot.join("bin/lean"));
        c.args(["-o".as_ref(), olean.as_os_str(), "-c".as_ref(), c_file.as_ref(), f.as_ref()]);
        run(c)?;
        c_files.push(c_file);
    }
    // `-rdynamic`: the gates load modules whose initializers look up symbols of the program.
    // Against Lean's shared library the program is 0.1 MB; without it, over 200 MB.
    let lib = sysroot.join("lib/lean");
    let link = |shared: bool| {
        let mut c = Command::new(sysroot.join("bin/leanc"));
        c.args(["-O1", "-rdynamic", "-o", name]).args(&c_files);
        if shared { c.arg("-L").arg(&lib).args(["-lleanshared".to_string(), format!("-Wl,-rpath,{}", lib.display())]); }
        run(c)
    };
    link(true).or_else(|_| link(false))?;
    if key != self::key(source, libs, sysroot)? { return Err("its source changed meanwhile".into()); }
    fs::write(tmp.join("key"), key).map_err(|e| e.to_string())
}
