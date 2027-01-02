//! `lift check` — real code against one Lean definition (docs/CHECK.md).
//!
//! A folder holds a `check.toml`, a Lean model with a function `answer`, and one or
//! more implementations in C++, CUDA, Rust or Go. This module
//!
//!   1. writes inputs: the edges that matter, then random ones, always the same;
//!   2. runs every implementation and the model on all of them and compares the
//!      answers as text, so floats are compared bit for bit;
//!   3. runs the code again with the compiler's own checks for undefined behaviour
//!      and overflow;
//!   4. plants small errors in the source and counts how many the inputs notice, so
//!      that "all equal" can be read for what it is worth;
//!   5. hands the theorems to `lean/CheckGate.lean`, which decides what is proved and
//!      whether it is about the definition that was tested.
//!
//! The verdict is TESTED, PROVED, both, or NEITHER, with what it does not cover.
//! Nothing here relies on `lift verify` or `lift prove`.

use crate::jobs;
use crate::models::toml::{self, Value};
use crate::propose::inside;
use crate::vectors::{SplitMix64, SEED};
use std::collections::HashMap;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{exit, Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

const GATE: &str = "lean/CheckGate.lean";
/// Lets a CUDA kernel be compiled and run as C++ (skills/lean-check/cuda.md).
const CUDA_SHIM: &str = include_str!("../skills/lean-check/cuda_on_cpu.h");

// ─── check.toml ─────────────────────────────────────────────────────────────

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Ty {
    Int { bits: u32, signed: bool },
    Bool,
    F32,
    F64,
    /// A calendar date written YYYYMMDD.
    Ymd,
}

impl Ty {
    fn parse(s: &str) -> Option<Ty> {
        Some(match s {
            "bool" => Ty::Bool,
            "f32" => Ty::F32,
            "f64" => Ty::F64,
            "ymd" => Ty::Ymd,
            _ => {
                let bits = s.get(1..)?.parse().ok().filter(|b| [8, 16, 32, 64].contains(b))?;
                Ty::Int { bits, signed: match &s[..1] { "i" => true, "u" => false, _ => return None } }
            }
        })
    }
    fn float(self) -> bool {
        matches!(self, Ty::F32 | Ty::F64)
    }
    fn bounds(self) -> (i128, i128) {
        match self {
            Ty::Int { bits, signed: false } => (0, (1i128 << bits) - 1),
            Ty::Int { bits, signed: true } => (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1),
            Ty::Bool => (0, 1),
            Ty::Ymd => (1900_01_01, 2199_12_31),
            Ty::F32 => (0, u32::MAX as i128),
            Ty::F64 => (0, u64::MAX as i128),
        }
    }
    fn cpp(self) -> &'static str {
        match self {
            Ty::Int { bits: 8, signed: true } => "int8_t",
            Ty::Int { bits: 16, signed: true } => "int16_t",
            Ty::Int { bits: 32, signed: true } | Ty::Ymd => "int32_t",
            Ty::Int { signed: true, .. } => "int64_t",
            Ty::Int { bits: 8, .. } => "uint8_t",
            Ty::Int { bits: 16, .. } => "uint16_t",
            Ty::Int { bits: 32, .. } => "uint32_t",
            Ty::Int { .. } => "uint64_t",
            Ty::Bool => "bool",
            Ty::F32 => "float",
            Ty::F64 => "double",
        }
    }
    fn rust(self) -> String {
        match self {
            Ty::Int { bits, signed } => format!("{}{bits}", if signed { "i" } else { "u" }),
            Ty::Ymd => "i32".into(),
            Ty::Bool => "bool".into(),
            Ty::F32 => "f32".into(),
            Ty::F64 => "f64".into(),
        }
    }
    fn go(self) -> String {
        match self {
            Ty::Int { bits, signed } => format!("{}int{bits}", if signed { "" } else { "u" }),
            Ty::Ymd => "int32".into(),
            Ty::Bool => "bool".into(),
            Ty::F32 => "float32".into(),
            Ty::F64 => "float64".into(),
        }
    }
}

struct Arg {
    name: String,
    ty: Ty,
    /// Wire form: integers and dates as themselves, floats as bit patterns.
    edges: Vec<i128>,
    /// In the argument's own terms; for floats, as `f64`.
    range: Option<(f64, f64)>,
    lo: i128,
    hi: i128,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Lang {
    Cpp,
    Cuda,
    Rust,
    Go,
}

struct Impl {
    name: String,
    lang: Option<Lang>,
    src: Vec<String>,
    /// Call this function of `src`; the program around it is written here.
    call: Option<String>,
    /// Or: a command of the folder's own that puts the program at `$OUT`.
    build: Option<String>,
    flags: Vec<String>,
    strict_off: Option<String>,
    /// The folder's own build command honours `$STRICT`.
    strict: bool,
    mutate: Option<String>,
    lines: Option<(usize, usize)>,
}

struct Claim {
    theorem: String,
    says: String,
    covers: Option<String>,
    example: Option<String>,
}

pub struct Spec {
    dir: PathBuf,
    name: String,
    private: bool,
    why_private: Option<String>,
    repo: String,
    source: String,
    model: String,
    answer: String,
    args: Vec<Arg>,
    ret: Option<Ty>,
    count: usize,
    extra: Option<String>,
    /// `a <= b` between arguments, or an argument and a number.
    wheres: Vec<Where>,
    /// What is known to be wrong with code that is described as it stands.
    fault: Option<String>,
    impls: Vec<Impl>,
    libs: Vec<String>,
    proofs: Option<String>,
    claims: Vec<Claim>,
    limits: Vec<String>,
}

struct Where {
    text: String,
    left: usize,
    op: String,
    right: Result<usize, f64>,
}

impl Where {
    fn read(text: &str, args: &[Arg]) -> Result<Where, String> {
        let w: Vec<&str> = text.split_whitespace().collect();
        let find = |n: &str| args.iter().position(|a| a.name == n);
        let (l, op, r) = match w[..] { [l, op, r] => (l, op, r), _ => ("", "", "") };
        let right = find(r).map(Ok).or(r.replace('_', "").parse().ok().map(Err));
        match (find(l), right) {
            (Some(left), Some(right)) if ["<", "<=", ">", ">=", "==", "!="].contains(&op) =>
                Ok(Where { text: text.into(), left, op: op.into(), right }),
            _ => Err(format!("where: write `{text}` as: argument, comparison, argument or number, with spaces")),
        }
    }
    fn holds(&self, args: &[Arg], v: &[i128]) -> bool {
        let num = |i: usize| match args[i].ty {
            Ty::F64 => f64::from_bits(v[i] as u64),
            Ty::F32 => f32::from_bits(v[i] as u32) as f64,
            _ => v[i] as f64,
        };
        let order = match self.right {
            Ok(j) if !args[self.left].ty.float() && !args[j].ty.float() => Some(v[self.left].cmp(&v[j])),
            Ok(j) => num(self.left).partial_cmp(&num(j)),
            Err(x) => num(self.left).partial_cmp(&x),
        };
        use std::cmp::Ordering::*;
        match (self.op.as_str(), order) {
            ("!=", o) => o != Some(Equal),
            ("==", o) => o == Some(Equal),
            (_, None) => false,
            ("<", Some(o)) => o == Less,
            ("<=", Some(o)) => o != Greater,
            (">", Some(o)) => o == Greater,
            (_, Some(o)) => o != Less,
        }
    }
}

type Table = HashMap<String, Value>;

fn text(t: &Table, k: &str) -> Result<Option<String>, String> {
    t.get(k).map(|v| v.as_str(k).map(str::to_string)).transpose()
}
fn list(t: &Table, k: &str) -> Result<Vec<String>, String> {
    Ok(t.get(k).map(|v| v.as_arr(k)).transpose()?.unwrap_or(&[]).to_vec())
}
fn known(t: &Table, what: &str, keys: &[&str]) -> Result<(), String> {
    match t.keys().find(|k| !keys.contains(&k.as_str())) {
        Some(k) => Err(format!("{what}: unknown key `{k}` (have: {})", keys.join(", "))),
        None => Ok(()),
    }
}

fn to_wire(ty: Ty, s: &str) -> Result<i128, String> {
    let bad = |_| format!("`{s}` is not a value of this argument's type");
    Ok(match ty {
        Ty::F64 => s.parse::<f64>().map_err(|e| bad(e.to_string()))?.to_bits() as i128,
        Ty::F32 => s.parse::<f32>().map_err(|e| bad(e.to_string()))?.to_bits() as i128,
        Ty::Bool => match s { "true" | "1" => 1, "false" | "0" => 0, _ => return Err(bad(String::new())) },
        _ => s.replace('_', "").parse().map_err(|_| bad(String::new()))?,
    })
}

impl Spec {
    pub fn load(path: &Path, checkout: &Path) -> Result<Spec, String> {
        let file = if path.is_dir() { path.join("check.toml") } else { path.to_path_buf() };
        let at = |e: String| format!("{}: {e}", file.display());
        let doc = toml::parse(&fs::read_to_string(&file).map_err(|e| at(e.to_string()))?).map_err(&at)?;
        let dir = file.canonicalize().map_err(|e| at(e.to_string()))?.parent().unwrap().to_path_buf();
        Spec::read(&doc, dir, checkout).map_err(at)
    }

    fn read(doc: &toml::Doc, dir: PathBuf, checkout: &Path) -> Result<Spec, String> {
        let top = &doc.scalars;
        known(top, "check.toml", &["name", "visibility", "why_private", "repo", "source", "model", "answer",
            "returns", "inputs", "where", "cases", "libs", "proofs", "limits", "fault"])?;
        if let Some(t) = doc.tables.keys().find(|t| !["arg", "impl", "claim"].contains(&t.as_str())) {
            return Err(format!("unknown table [[{t}]] (have: arg, impl, claim)"));
        }
        let need = |t: &Table, k: &str| text(t, k)?.ok_or(format!("missing `{k}`"));
        let name = need(top, "name")?;
        if !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_') {
            return Err("name: use letters, digits, `-` and `_`".into());
        }
        let private = match need(top, "visibility")?.as_str() {
            "public" => false,
            "private" => true,
            v => return Err(format!("visibility must be public or private, found `{v}`")),
        };
        if private && inside(&dir, checkout) {
            return Err("a private example must live outside the leanlift checkout".into());
        }
        let why_private = text(top, "why_private")?;
        if private && why_private.is_none() {
            return Err("a private example says why: missing `why_private`".into());
        }

        let mut args = Vec::new();
        for t in doc.table("arg") {
            known(t, "[[arg]]", &["name", "type", "edges", "min", "max"])?;
            let name = need(t, "name")?;
            let ty = need(t, "type")?;
            let ty = Ty::parse(&ty).ok_or(format!("argument `{name}`: unknown type `{ty}`"))?;
            let of = |e: String| format!("argument `{name}`: {e}");
            let mut edges = Vec::new();
            for e in list(t, "edges")? {
                edges.push(to_wire(ty, &e).map_err(of)?);
            }
            let (mut lo, mut hi) = ty.bounds();
            let (min, max) = (text(t, "min")?, text(t, "max")?);
            let mut range = None;
            if ty.float() {
                let num = |s: &String| s.parse::<f64>().map_err(|_| of(format!("`{s}` is not a number")));
                if let (Some(a), Some(b)) = (&min, &max) {
                    range = Some((num(a)?, num(b)?));
                    edges.extend([to_wire(ty, a).map_err(of)?, to_wire(ty, b).map_err(of)?]);
                } else if min.is_some() || max.is_some() {
                    return Err(of("a float needs both `min` and `max`, or neither".into()));
                } else {
                    for s in ["0", "-0", "1", "-1", "0.5", "0.1", "3", "1e-300", "-1e-300", "1e300", "inf", "-inf", "NaN"] {
                        edges.push(to_wire(ty, s).map_err(of)?);
                    }
                }
            } else {
                if let Some(a) = &min { lo = to_wire(ty, a).map_err(of)?; }
                if let Some(b) = &max { hi = to_wire(ty, b).map_err(of)?; }
                if lo > hi { return Err(of("min is above max".into())); }
                match ty {
                    Ty::Ymd => edges.extend([lo, hi]),
                    _ => edges.extend([lo, lo + 1, hi - 1, hi, 0, 1, -1, 2, (lo + hi) / 2]),
                }
                // An edge that was asked for stays, in range or not: 0 for "no date", say.
                let asked = list(t, "edges")?.len();
                let mut i = 0;
                edges.retain(|e| { i += 1; i <= asked || (lo..=hi).contains(e) });
            }
            let mut seen = std::collections::HashSet::new();
            edges.retain(|e| seen.insert(*e));
            args.push(Arg { name, ty, edges, range, lo, hi });
        }
        if args.is_empty() {
            return Err("no [[arg]]".into());
        }
        let ret = text(top, "returns")?
            .map(|s| Ty::parse(&s).ok_or(format!("returns: unknown type `{s}`")))
            .transpose()?;

        let mut impls: Vec<Impl> = Vec::new();
        for t in doc.table("impl") {
            known(t, "[[impl]]", &["name", "lang", "src", "call", "build", "flags", "strict", "strict_off", "mutate", "lines"])?;
            let name = need(t, "name")?;
            let of = |e: String| format!("implementation `{name}`: {e}");
            let lang = match text(t, "lang")?.as_deref() {
                None => None,
                Some("c++") => Some(Lang::Cpp),
                Some("cuda") => Some(Lang::Cuda),
                Some("rust") => Some(Lang::Rust),
                Some("go") => Some(Lang::Go),
                Some(l) => return Err(of(format!("lang must be c++, cuda, rust or go, found `{l}`"))),
            };
            let (src, call, build) = (list(t, "src")?, text(t, "call")?, text(t, "build")?);
            if build.is_some() == lang.is_some() {
                return Err(of("give either `lang` and `src`, or `build`".into()));
            }
            if lang.is_some() && src.is_empty() {
                return Err(of("missing `src`".into()));
            }
            if call.is_some() && (ret.is_none() || lang.is_none()) {
                return Err(of("`call` needs `lang`, and `returns` at the top".into()));
            }
            let lines = text(t, "lines")?
                .map(|s| {
                    s.split_once('-')
                        .and_then(|(a, b)| Some((a.trim().parse().ok()?, b.trim().parse().ok()?)))
                        .ok_or(of("lines: write it as 10-30".into()))
                })
                .transpose()?;
            impls.push(Impl {
                lang, src, call, build, lines,
                flags: list(t, "flags")?,
                strict_off: text(t, "strict_off")?,
                strict: text(t, "strict")?.is_some_and(|s| s == "yes"),
                mutate: text(t, "mutate")?,
                name,
            });
        }
        if impls.is_empty() {
            return Err("no [[impl]]: there is no code to check".into());
        }
        let floats = args.iter().any(|a| a.ty.float()) || ret.is_some_and(Ty::float);
        let mut claims = Vec::new();
        for t in doc.table("claim") {
            known(t, "[[claim]]", &["theorem", "says", "covers", "example"])?;
            let c = Claim {
                theorem: need(t, "theorem")?,
                says: need(t, "says")?,
                covers: text(t, "covers")?,
                example: text(t, "example")?,
            };
            if floats && c.covers.is_none() {
                return Err(format!("claim `{}`: the code computes with floats, so say in `covers` which \
                    arithmetic the theorem is about", c.theorem));
            }
            claims.push(c);
        }
        let proofs = text(top, "proofs")?;
        if proofs.is_none() != claims.is_empty() {
            return Err("`proofs` and [[claim]] go together".into());
        }
        let limits = list(top, "limits")?;
        if limits.is_empty() {
            return Err("missing `limits`: say what this check does not show".into());
        }
        let model = need(top, "model")?;
        Ok(Spec {
            repo: need(top, "repo")?,
            source: need(top, "source")?,
            answer: text(top, "answer")?.unwrap_or("answer".into()),
            count: text(top, "inputs")?.unwrap_or("20000".into()).parse().map_err(|_| "inputs: not a number")?,
            extra: text(top, "cases")?,
            wheres: list(top, "where")?.iter().map(|w| Where::read(w, &args)).collect::<Result<_, _>>()?,
            fault: text(top, "fault")?,
            libs: list(top, "libs")?,
            dir, name, private, why_private, model, args, ret, impls, proofs, claims, limits,
        })
    }
}

// ─── Inputs ─────────────────────────────────────────────────────────────────

fn month_length(y: i128, m: i128) -> i128 {
    match m {
        2 if y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) => 29,
        2 => 28,
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    }
}

/// The calendar day after or before.
fn next_day(ymd: i128, up: bool) -> i128 {
    let (mut y, mut m, mut d) = (ymd / 10000, ymd / 100 % 100, ymd % 100);
    if up {
        d += 1;
        if d > month_length(y, m) { d = 1; m += 1; }
        if m > 12 { m = 1; y += 1; }
    } else {
        d -= 1;
        if d == 0 { m -= 1; if m == 0 { m = 12; y -= 1; } d = month_length(y, m); }
    }
    y * 10000 + m * 100 + d
}

fn random(a: &Arg, rng: &mut SplitMix64) -> i128 {
    let below = |rng: &mut SplitMix64, n: u128| (((rng.next() as u128) << 64 | rng.next() as u128) % n) as i128;
    match a.ty {
        Ty::Ymd => loop {
            let (y0, y1) = (a.lo / 10000, a.hi / 10000);
            let (y, m) = (y0 + below(rng, (y1 - y0 + 1) as u128), 1 + below(rng, 12));
            let len = month_length(y, m);
            // Month ends are where calendars go wrong.
            let d = if rng.next() % 8 == 0 { len } else { 1 + below(rng, len as u128) };
            let v = y * 10000 + m * 100 + d;
            if (a.lo..=a.hi).contains(&v) { return v; }
        },
        Ty::F32 | Ty::F64 => {
            let x = match a.range {
                Some((lo, hi)) => lo + (rng.next() >> 11) as f64 / (1u64 << 53) as f64 * (hi - lo),
                // Any sign, exponent within 2^±40, any mantissa: sums still interact.
                None => {
                    let m = 1.0 + (rng.next() >> 12) as f64 / (1u64 << 52) as f64;
                    let e = (rng.next() % 81) as i32 - 40;
                    if rng.next() % 2 == 0 { m * 2f64.powi(e) } else { -m * 2f64.powi(e) }
                }
            };
            if a.ty == Ty::F32 { (x as f32).to_bits() as i128 } else { x.to_bits() as i128 }
        }
        _ => {
            let span = (a.hi - a.lo) as u128 + 1;
            // Half uniform, half of every size, so that small values turn up.
            let v = below(rng, span);
            if rng.next() % 2 == 0 { a.lo + v } else {
                let bits = 128 - (span - 1).leading_zeros();
                let v = if bits == 0 { 0 } else { v >> (rng.next() % bits as u64) };
                if a.lo < 0 && rng.next() % 2 == 0 { (-v).max(a.lo) } else if a.lo <= 0 { v.min(a.hi) } else { a.lo + v }
            }
        }
    }
}

fn inputs(spec: &Spec) -> Result<Vec<Vec<i128>>, String> {
    let mut out: Vec<Vec<i128>> = Vec::new();
    let mut seen = std::collections::HashSet::new();
    let fits = |v: &[i128]| spec.wheres.iter().find(|w| !w.holds(&spec.args, v));
    let mut add = |v: Vec<i128>, out: &mut Vec<Vec<i128>>| if fits(&v).is_none() && seen.insert(v.clone()) { out.push(v) };
    if let Some(f) = &spec.extra {
        let t = fs::read_to_string(spec.dir.join(f)).map_err(|e| format!("{f}: {e}"))?;
        for (i, l) in t.lines().enumerate() {
            let l = l.split('#').next().unwrap().trim();
            if l.is_empty() { continue; }
            let w: Vec<&str> = l.split_whitespace().collect();
            if w.len() != spec.args.len() {
                return Err(format!("{f}:{}: {} values for {} arguments", i + 1, w.len(), spec.args.len()));
            }
            let v = spec.args.iter().zip(&w).map(|(a, s)| to_wire(a.ty, s));
            let v: Vec<i128> = v.collect::<Result<_, _>>().map_err(|e| format!("{f}:{}: {e}", i + 1))?;
            if let Some(w) = fits(&v) { return Err(format!("{f}:{}: this input breaks `{}`", i + 1, w.text)); }
            add(v, &mut out);
        }
    }
    let mut rng = SplitMix64(SEED);
    let pick = |a: &Arg, rng: &mut SplitMix64| a.edges[(rng.next() % a.edges.len() as u64) as usize];
    // Every combination of edges if they fit in half the budget, otherwise a sample.
    let all: usize = spec.args.iter().fold(1usize, |n, a| n.saturating_mul(a.edges.len()));
    if all <= spec.count / 2 {
        for mut i in 0..all {
            let v = spec.args.iter().map(|a| { let e = a.edges[i % a.edges.len()]; i /= a.edges.len(); e }).collect();
            add(v, &mut out);
        }
    }
    let start = out.len();
    for i in 0..spec.count.saturating_sub(start) * if spec.wheres.is_empty() { 2 } else { 20 } {
        if out.len() >= spec.count.max(start) { break; }
        let mode = i % 4;
        let mut v: Vec<i128> = spec.args.iter()
            .map(|a| if mode == 0 || (mode < 3 && rng.next() % 2 == 0) { pick(a, &mut rng) } else { random(a, &mut rng) })
            .collect();
        // Two arguments of one type, equal or one apart: where comparisons turn.
        if rng.next() % 3 == 0 {
            let (j, k) = ((rng.next() % v.len() as u64) as usize, (rng.next() % v.len() as u64) as usize);
            let (a, b) = (&spec.args[j], &spec.args[k]);
            if j != k && a.ty == b.ty {
                let w = match (a.ty, rng.next() % 3) {
                    (_, 0) | (Ty::Bool, _) => v[k],
                    (Ty::Ymd, n) => next_day(v[k], n == 1),
                    (_, n) => v[k] + if n == 1 { 1 } else { -1 },
                };
                if (a.lo..=a.hi).contains(&w) && a.range.is_none() { v[j] = w; }
            }
        }
        add(v, &mut out);
    }
    if out.is_empty() { return Err("no input fits `where`".into()); }
    Ok(out)
}

/// An input as a person would write it.
fn shown(spec: &Spec, v: &[i128]) -> String {
    spec.args.iter().zip(v).map(|(a, x)| match a.ty {
        Ty::F64 => format!("{}={:?}", a.name, f64::from_bits(*x as u64)),
        Ty::F32 => format!("{}={:?}", a.name, f32::from_bits(*x as u32)),
        Ty::Bool => format!("{}={}", a.name, *x != 0),
        _ => format!("{}={x}", a.name),
    }).collect::<Vec<_>>().join(" ")
}

fn shown_answer(spec: &Spec, s: &str) -> String {
    match (spec.ret, s.parse::<u64>()) {
        (Some(Ty::F64), Ok(b)) => format!("{:?} (bits {b:#018x})", f64::from_bits(b)),
        (Some(Ty::F32), Ok(b)) => format!("{:?} (bits {b:#010x})", f32::from_bits(b as u32)),
        _ => s.to_string(),
    }
}

// ─── Running programs ───────────────────────────────────────────────────────

struct Ran {
    ok: bool,
    timed_out: bool,
    out: String,
    err: String,
}

/// Run to the end or to the limit. Output goes through files, so that a full pipe
/// can't stop the program.
fn run(mut c: Command, stdin: Option<&Path>, log: &Path, limit: Duration) -> Result<Ran, String> {
    let (o, e) = (log.with_extension("out"), log.with_extension("err"));
    let mk = |p: &Path| fs::File::create(p).map_err(|e| format!("{}: {e}", p.display()));
    c.stdout(mk(&o)?).stderr(mk(&e)?);
    c.stdin(match stdin {
        Some(p) => Stdio::from(fs::File::open(p).map_err(|e| e.to_string())?),
        None => Stdio::null(),
    });
    let mut child = c.spawn().map_err(|e| format!("cannot start {:?}: {e}", c.get_program()))?;
    let start = Instant::now();
    let (status, timed_out) = loop {
        if let Some(s) = child.try_wait().map_err(|e| e.to_string())? { break (Some(s), false); }
        if start.elapsed() > limit {
            let _ = child.kill();
            let _ = child.wait();
            break (None, true);
        }
        std::thread::sleep(Duration::from_millis(3));
    };
    let read = |p: &Path| fs::read(p).map(|b| String::from_utf8_lossy(&b).into_owned()).unwrap_or_default();
    let mut err = read(&e);
    if let Some(n) = status.and_then(|s| std::os::unix::process::ExitStatusExt::signal(&s)) {
        err += &format!("stopped by signal {n}{}\n", if n == 9 { ": often, no memory left" } else { "" });
    }
    Ok(Ran { ok: status.is_some_and(|s| s.success()), timed_out, out: read(&o), err })
}

fn head(s: &str, n: usize) -> String {
    let l: Vec<&str> = s.lines().filter(|l| !l.trim().is_empty()).collect();
    let mut t = l.iter().take(n).map(|l| format!("      {l}")).collect::<Vec<_>>().join("\n");
    if l.len() > n { t += &format!("\n      … {} more lines", l.len() - n); }
    t
}

const LIMIT: Duration = Duration::from_secs(600);

/// What a C or C++ compiler needs to stop at undefined behaviour.
const STRICT: [&str; 3] = ["-g", "-fsanitize=undefined,address", "-fno-sanitize-recover=all"];

fn cxx() -> String {
    std::env::var("CXX").ok().filter(|s| !s.is_empty()).unwrap_or_else(|| "c++".into())
}

/// The program around a function named by `call`: reads inputs, prints answers.
fn around(spec: &Spec, im: &Impl, srcs: &[PathBuf]) -> String {
    let (call, ret, n) = (im.call.as_deref().unwrap(), spec.ret.unwrap(), spec.args.len());
    let each = |f: &dyn Fn(usize, Ty) -> String| {
        spec.args.iter().enumerate().map(|(i, a)| f(i, a.ty)).collect::<Vec<_>>().join(", ")
    };
    match im.lang.unwrap() {
        Lang::Cpp | Lang::Cuda => {
            let inc: String = srcs.iter().map(|s| format!("#include \"{}\"\n", s.display())).collect();
            let a = each(&|i, t| match t {
                Ty::F64 => format!("lift_f64(a[{i}])"),
                Ty::F32 => format!("lift_f32(a[{i}])"),
                t => format!("static_cast<{}>(a[{i}])", t.cpp()),
            });
            let show = match ret {
                Ty::F64 => "double r = CALL; if (r != r) std::puts(\"nan\"); else { uint64_t b; std::memcpy(&b, &r, 8); std::printf(\"%llu\\n\", (unsigned long long)b); }",
                Ty::F32 => "float r = CALL; if (r != r) std::puts(\"nan\"); else { uint32_t b; std::memcpy(&b, &r, 4); std::printf(\"%u\\n\", b); }",
                Ty::Int { signed: false, .. } => "std::printf(\"%llu\\n\", (unsigned long long)(CALL));",
                _ => "std::printf(\"%lld\\n\", (long long)(CALL));",
            }.replace("CALL", &format!("{call}({a})"));
            format!("{inc}#include <cstdint>\n#include <cstdio>\n#include <cstdlib>\n#include <cstring>\n#include <exception>\n\
                static inline double lift_f64(unsigned long long b) {{ double x; std::memcpy(&x, &b, 8); return x; }}\n\
                static inline float lift_f32(unsigned long long b) {{ uint32_t c = (uint32_t)b; float x; std::memcpy(&x, &c, 4); return x; }}\n\
                int main() {{\n  char w[64]; unsigned long long a[{n}]; int i = 0;\n\
                \x20 while (std::scanf(\"%63s\", w) == 1) {{\n\
                \x20   a[i++] = w[0] == '-' ? (unsigned long long)std::strtoll(w, nullptr, 10) : std::strtoull(w, nullptr, 10);\n\
                \x20   if (i < {n}) continue;\n    i = 0;\n\
                \x20   try {{ {show} }} catch (...) {{ std::puts(\"THROW\"); }}\n    std::fflush(stdout);\n  }}\n}}\n")
        }
        Lang::Rust => {
            let inc: String = srcs.iter().enumerate()
                .map(|(i, s)| format!("#[allow(dead_code)]\n#[path = {:?}]\nmod m{i};\n#[allow(unused_imports)]\nuse m{i}::*;\n", s.display().to_string()))
                .collect();
            let a = each(&|i, t| match t {
                Ty::F64 => format!("f64::from_bits(a[{i}] as u64)"),
                Ty::F32 => format!("f32::from_bits(a[{i}] as u32)"),
                Ty::Bool => format!("a[{i}] != 0"),
                t => format!("a[{i}] as {}", t.rust()),
            });
            let show = match ret {
                Ty::F64 | Ty::F32 => "if r.is_nan() { \"nan\".into() } else { r.to_bits().to_string() }",
                Ty::Bool => "(r as u8).to_string()",
                _ => "r.to_string()",
            };
            format!("{inc}use std::io::{{BufRead, Write}};\nfn main() {{\n  std::panic::set_hook(Box::new(|_| {{}}));\n\
                \x20 let (i, o) = (std::io::stdin().lock(), std::io::stdout());\n  let mut o = o.lock();\n\
                \x20 for l in i.lines() {{\n    let l = l.unwrap();\n\
                \x20   let a: Vec<i128> = l.split_whitespace().map(|w| w.parse().unwrap()).collect();\n\
                \x20   let s: String = match std::panic::catch_unwind(|| {call}({a})) {{ Ok(r) => {show}, Err(_) => \"PANIC\".into() }};\n\
                \x20   writeln!(o, \"{{s}}\").unwrap();\n  }}\n}}\n")
        }
        Lang::Go => {
            let a = each(&|i, t| match t {
                Ty::F64 => format!("math.Float64frombits(a[{i}])"),
                Ty::F32 => format!("math.Float32frombits(uint32(a[{i}]))"),
                Ty::Bool => format!("a[{i}] != 0"),
                t => format!("{}(a[{i}])", t.go()),
            });
            let show = match ret {
                Ty::F64 => "if r != r { return \"nan\" }; return strconv.FormatUint(math.Float64bits(r), 10)",
                Ty::F32 => "if r != r { return \"nan\" }; return strconv.FormatUint(uint64(math.Float32bits(r)), 10)",
                Ty::Bool => "if r { return \"1\" }; return \"0\"",
                _ => "return fmt.Sprint(r)",
            };
            format!("package main\nimport (\"bufio\"; \"fmt\"; \"math\"; \"os\"; \"strconv\"; \"strings\")\nvar _ = math.Pi\n\
                func liftOne(a []uint64) (s string) {{\n  defer func() {{ if recover() != nil {{ s = \"PANIC\" }} }}()\n\
                \x20 r := {call}({a})\n  {show}\n}}\n\
                func main() {{\n  in := bufio.NewScanner(os.Stdin); in.Buffer(make([]byte, 1<<20), 1<<20)\n  out := bufio.NewWriter(os.Stdout); defer out.Flush()\n\
                \x20 for in.Scan() {{\n    var a []uint64\n    for _, w := range strings.Fields(in.Text()) {{\n\
                \x20     if w[0] == '-' {{ v, _ := strconv.ParseInt(w, 10, 64); a = append(a, uint64(v)) }} else {{ v, _ := strconv.ParseUint(w, 10, 64); a = append(a, v) }}\n    }}\n\
                \x20   fmt.Fprintln(out, liftOne(a))\n  }}\n}}\n")
        }
    }
}

/// Build one implementation from the files in `dir`. `strict` asks the compiler to
/// stop on undefined behaviour or overflow.
fn build(spec: &Spec, im: &Impl, dir: &Path, work: &Path, strict: bool) -> Result<PathBuf, String> {
    fs::create_dir_all(work).map_err(|e| e.to_string())?;
    let exe = work.join("program");
    let srcs: Vec<PathBuf> = im.src.iter().map(|s| plain(&dir.join(s))).collect();
    let generated = |ext: &str| -> Result<PathBuf, String> {
        let p = work.join(format!("around.{ext}"));
        fs::write(&p, around(spec, im, &srcs)).map_err(|e| e.to_string())?;
        Ok(p)
    };
    let mut c;
    match im.lang {
        None => {
            c = Command::new("sh");
            c.arg("-c").arg(im.build.as_deref().unwrap()).env("OUT", &exe).current_dir(dir);
            c.env("STRICT", if strict { STRICT.join(" ") } else { String::new() });
        }
        Some(l @ (Lang::Cpp | Lang::Cuda)) => {
            c = Command::new(cxx());
            c.args(["-std=c++17", "-O2", "-w"]).arg("-I").arg(dir);
            for s in srcs.iter().filter_map(|s| s.parent()) { c.arg("-I").arg(s); }
            if l == Lang::Cuda {
                let h = work.join("cuda_on_cpu.h");
                fs::write(&h, CUDA_SHIM).map_err(|e| e.to_string())?;
                c.arg("-include").arg(h);
            }
            c.args(&im.flags);
            if strict {
                c.args(STRICT);
            }
            c.args(["-x", "c++"]);
            if im.call.is_some() { c.arg(generated("cpp")?); } else { c.args(&srcs); }
            c.args(["-x", "none"]).arg("-o").arg(&exe);
        }
        Some(Lang::Rust) => {
            c = Command::new("rustc");
            c.args(["--edition", "2021", "-O", "-A", "warnings"]).args(&im.flags);
            if strict { c.args(["-C", "overflow-checks=on", "-C", "debug-assertions=on"]); }
            if im.call.is_some() { c.arg(generated("rs")?); } else { c.arg(&srcs[0]); }
            c.arg("-o").arg(&exe);
        }
        Some(Lang::Go) => {
            let g = work.join("go");
            fs::create_dir_all(&g).map_err(|e| e.to_string())?;
            for s in &srcs {
                let t = fs::read_to_string(s).map_err(|e| format!("{}: {e}", s.display()))?;
                let t: Vec<String> = t.lines()
                    .map(|l| if l.starts_with("package ") { "package main".into() } else { l.to_string() }).collect();
                fs::write(g.join(s.file_name().unwrap()), t.join("\n") + "\n").map_err(|e| e.to_string())?;
            }
            if im.call.is_some() {
                fs::write(g.join("lift_around.go"), around(spec, im, &srcs)).map_err(|e| e.to_string())?;
            }
            fs::write(g.join("go.mod"), "module check\n\ngo 1.21\n").map_err(|e| e.to_string())?;
            c = Command::new("go");
            c.args(["build", "-o"]).arg(&exe).args(&im.flags).arg(".").current_dir(&g).env("GOFLAGS", "-mod=mod").env("GOPROXY", "off");
        }
    }
    let r = run(c, None, &work.join("build"), LIMIT)?;
    if !r.ok || !exe.exists() {
        return Err(format!("`{}` does not build:\n{}", im.name, head(&format!("{}\n{}", r.err, r.out), 15)));
    }
    Ok(exe)
}

/// The answers, one per input; fewer if the program stopped early.
fn answers(exe: &Path, input: &Path, log: &Path, limit: Duration) -> Result<(Vec<String>, Ran), String> {
    let r = run(Command::new(exe), Some(input), log, limit)?;
    Ok((r.out.lines().map(|l| l.trim().to_string()).collect(), r))
}

// ─── Planted errors ─────────────────────────────────────────────────────────

/// One small edit: byte range, replacement, and where it is.
#[derive(Debug, PartialEq)]
pub struct Edit {
    at: std::ops::Range<usize>,
    with: String,
    line: usize,
}

/// The length of a whole statement `place = value;` or `place += value;` at the start of
/// `s`, on one line. Declarations have a word before the place, so they don't count.
fn assignment(s: &str) -> Option<usize> {
    let l = s.lines().next()?;
    let end = l.find(';')? + 1;
    let (place, rest) = l[..end].split_once(char::is_whitespace)?;
    let rest = rest.trim_start();
    let op = rest.trim_start_matches(['+', '-', '*', '/', '%', '|', '&', '^', '<', '>']);
    let ok = place.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_' || c == '*')
        && !place.contains(['(', ':', ','])
        && op.starts_with('=') && !op.starts_with("==") && !op.starts_with("=>") && rest.len() - op.len() <= 2;
    ok.then_some(end)
}

/// Small edits of the kind people make: a comparison off by one, a sign, a constant, an
/// update forgotten, wrapping for saturating.
/// Comments, text in quotes and `#` lines are left alone.
pub fn edits(src: &str, lines: Option<(usize, usize)>) -> Vec<Edit> {
    let b = src.as_bytes();
    let mut out = Vec::new();
    let (mut i, mut line) = (0, 1);
    let at = |i: usize, s: &str| b[i..].starts_with(s.as_bytes());
    let word = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    while i < b.len() {
        if b[i] == b'\n' { line += 1; i += 1; continue; }
        let bol = src[..i].rsplit('\n').next().unwrap_or("").trim().is_empty();
        if at(i, "//") || (b[i] == b'#' && bol) {
            while i < b.len() && b[i] != b'\n' { i += 1; }
            continue;
        }
        if at(i, "/*") {
            while i < b.len() && !at(i, "*/") { if b[i] == b'\n' { line += 1; } i += 1; }
            i += 2;
            continue;
        }
        if b[i] == b'"' {
            i += 1;
            while i < b.len() && b[i] != b'"' { if b[i] == b'\\' { i += 1; } if i < b.len() && b[i] == b'\n' { line += 1; } i += 1; }
            i += 1;
            continue;
        }
        let here = lines.map_or(true, |(a, z)| (a..=z).contains(&line));
        if bol && here {
            if let Some(n) = assignment(&src[i..]) { out.push(Edit { at: i..i + n, with: String::new(), line }); }
        }
        let mut put = |n: usize, w: &[&str]| for w in w {
            if here { out.push(Edit { at: i..i + n, with: w.to_string(), line }); }
        };
        if word(b[i]) {
            let mut j = i;
            while j < b.len() && (word(b[j]) || (b[j] == b'.' && b[i].is_ascii_digit())) { j += 1; }
            let w = &src[i..j];
            match w {
                _ if w.starts_with("saturating_") => put(w.len(), &[&w.replacen("saturating", "wrapping", 1)]),
                _ if w.starts_with("wrapping_") => put(w.len(), &[&w.replacen("wrapping", "saturating", 1)]),
                "min" => put(3, &["max"]),
                "max" => put(3, &["min"]),
                "true" => put(4, &["false"]),
                "false" => put(5, &["true"]),
                "floor" => put(5, &["ceil"]),
                "round" | "lround" => put(w.len(), &[if w == "round" { "floor" } else { "(long)std::floor" }]),
                _ => if let Ok(n) = w.parse::<u128>() {
                    put(w.len(), &[&(n + 1).to_string()]);
                    if n > 0 { put(w.len(), &[&(n - 1).to_string()]); }
                }
            }
            i = j;
            continue;
        }
        let two = |s: &str| at(i, s);
        let n = if two("->") || two("<<") || two(">>") || two("::") || two("++") || two("--") || two("=>") { 2 }
            else if two("<=") { put(2, &["<"]); 2 }
            else if two(">=") { put(2, &[">"]); 2 }
            else if two("==") { put(2, &["!="]); 2 }
            else if two("!=") { put(2, &["=="]); 2 }
            else if two("&&") { put(2, &["||"]); 2 }
            else if two("||") { put(2, &["&&"]); 2 }
            else {
                match b[i] {
                    b'<' => put(1, &["<="]),
                    b'>' => put(1, &[">="]),
                    b'+' => put(1, &["-"]),
                    b'-' => put(1, &["+"]),
                    b'*' => put(1, &["+"]),
                    b'/' => put(1, &["*"]),
                    b'%' => put(1, &["/"]),
                    _ => {}
                }
                src[i..].chars().next().map_or(1, char::len_utf8)
            };
        i += n;
    }
    out
}

struct Planted {
    file: String,
    compiled: usize,
    noticed: usize,
    missed: Vec<String>,
    cut: bool,
}

const MOST_EDITS: usize = 120;

/// `a/b/../c` as `a/c`, without asking the disk, so that a link stays where it is.
fn plain(p: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for c in p.components() {
        match c {
            std::path::Component::ParentDir => { out.pop(); }
            std::path::Component::CurDir => {}
            c => out.push(c),
        }
    }
    out
}

/// A stand-in for the project around the check folder, in which one file can be edited:
/// real folders on the way to that file and to the check folder, links to everything else.
/// Relative paths between the two work in it as they do in the project.
/// `top` is a folder that holds both and every file they use.
/// Returns the check folder and the file, both inside `to`.
fn stand_in(top: &Path, dir: &Path, file: &Path, to: &Path) -> Result<(PathBuf, PathBuf), String> {
    let inner = |p: &Path| to.join(p.strip_prefix(top).unwrap());
    let real = |p: &Path| dir.starts_with(p) || file.parent().is_some_and(|f| f.starts_with(p));
    let mut todo = vec![top.to_path_buf()];
    while let Some(d) = todo.pop() {
        fs::create_dir_all(inner(&d)).map_err(|e| e.to_string())?;
        for e in fs::read_dir(&d).map_err(|e| format!("{}: {e}", d.display()))?.flatten() {
            let p = e.path();
            if p == file { continue; }
            if real(&p) && p.is_dir() { todo.push(p); } else {
                std::os::unix::fs::symlink(&p, inner(&p)).map_err(|e| format!("{}: {e}", p.display()))?;
            }
        }
    }
    Ok((inner(dir), inner(file)))
}

fn plant(spec: &Spec, im: &Impl, file: &str, input: &Path, want: &[String], work: &Path) -> Result<Planted, String> {
    let full = plain(&spec.dir.join(file));
    let src = fs::read_to_string(&full).map_err(|e| format!("{file}: {e}"))?;
    let top = common(spec.dir.join("x"), &files(spec));
    // The unedited code must build there, or every edit would look like one that can't.
    let (dir, to) = stand_in(&top, &spec.dir, &full, &work.join("unedited/project"))?;
    fs::write(&to, &src).map_err(|e| e.to_string())?;
    build(spec, im, &dir, &work.join("unedited"), false).map_err(|e| format!("errors can't be planted in {file}: {e}"))?;
    let mut all = edits(&src, im.lines);
    let cut = all.len() > MOST_EDITS;
    if cut {
        // Spread over the file rather than the first ones.
        let n = all.len();
        let mut i = 0;
        all.retain(|_| { i += 1; (i - 1) * MOST_EDITS / n != i * MOST_EDITS / n });
    }
    let (next, tally) = (AtomicUsize::new(0), Mutex::new((0, 0, Vec::new())));
    let workers = jobs::at_once(jobs::SMALL);
    std::thread::scope(|s| {
        for w in 0..workers {
            let (next, tally, all, src, full, top) = (&next, &tally, &all, &src, &full, &top);
            s.spawn(move || {
                let base = work.join(format!("planted-{w}"));
                let Ok((dir, to)) = stand_in(top, &spec.dir, full, &base.join("project")) else { return };
                loop {
                    // The first worker never waits, so the work always ends.
                    while w > 0 && next.load(Ordering::SeqCst) < all.len() && !jobs::room(jobs::SMALL) {
                        std::thread::sleep(Duration::from_millis(200));
                    }
                    let i = next.fetch_add(1, Ordering::SeqCst);
                    let Some(e) = all.get(i) else { break };
                    let _ = fs::write(&to, format!("{}{}{}", &src[..e.at.start], e.with, &src[e.at.end..]));
                    let _ = fs::remove_file(base.join("program"));
                    let Ok(exe) = build(spec, im, &dir, &base, false) else { continue };
                    let same = matches!(answers(&exe, input, &base.join("run"), Duration::from_secs(30)),
                        Ok((a, r)) if r.ok && a == want);
                    let mut t = tally.lock().unwrap();
                    t.0 += 1;
                    if same {
                        let l = src.lines().nth(e.line - 1).unwrap_or("").trim();
                        t.2.push((e.line, format!("line {}:{}: {} in  {l}", e.line,
                            src[..e.at.start].chars().rev().take_while(|c| *c != '\n').count() + 1,
                            if e.with.is_empty() { "the statement left out".into() } else { format!("`{}` for `{}`", e.with, &src[e.at.clone()]) })));
                    } else {
                        t.1 += 1;
                    }
                }
            });
        }
    });
    let (compiled, noticed, mut missed) = tally.into_inner().unwrap();
    missed.sort();
    Ok(Planted { file: file.into(), compiled, noticed, missed: missed.into_iter().map(|m| m.1).collect(), cut })
}

// ─── Lean ───────────────────────────────────────────────────────────────────

struct Lean {
    path: String,
    work: PathBuf,
    gate: PathBuf,
}

/// The module name of a Lean file, which may lie elsewhere: `../Rule.lean` is `Rule`.
fn stem(f: &str) -> Result<&str, String> {
    let s = f.rsplit('/').next().unwrap().strip_suffix(".lean").ok_or(format!("`{f}` is not a .lean file"))?;
    if s.is_empty() || !s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') || !s.starts_with(|c: char| c.is_ascii_uppercase()) {
        return Err(format!("`{f}`: a Lean file here needs a name like Model.lean"));
    }
    Ok(s)
}

impl Lean {
    fn command(&self) -> Command {
        let mut c = Command::new("lean");
        c.env("LEAN_PATH", &self.path).current_dir(&self.work);
        c
    }
    fn compile(&self, dir: &Path, f: &str) -> Result<(), String> {
        let m = stem(f)?;
        let text = fs::read_to_string(dir.join(f)).map_err(|e| format!("{f}: {e}"))?;
        fs::write(self.work.join(format!("{m}.lean")), &text).map_err(|e| format!("{f}: {e}"))?;
        let mut c = self.command();
        c.args(["-Dlinter.all=false", "-o", &format!("{m}.olean"), &format!("{m}.lean")]);
        let r = run(c, None, &self.work.join(format!("{m}.log")), LIMIT)?;
        if r.ok { return Ok(()); }
        // Which theorem a line belongs to, so that one failure among many is easy to place.
        let of = |n: usize| text.lines().take(n).filter_map(|l| {
            let mut w = l.split_whitespace().skip_while(|w| ["private", "protected", "@[simp]"].contains(w));
            matches!(w.next()?, "theorem" | "lemma" | "def" | "abbrev" | "instance").then(|| w.next().unwrap_or("?").to_string())
        }).last();
        let (mut out, mut at) = (String::new(), Vec::new());
        for l in r.out.lines() {
            if let Some(d) = l.strip_prefix(&format!("{m}.lean:")).and_then(|t| t.split(':').next()?.parse().ok()).and_then(of) {
                if l.contains("error") && !at.contains(&d) { at.push(d); }
            }
            out += l;
            out.push('\n');
        }
        let at = if at.is_empty() { String::new() } else { format!(", in {}", at.join(", ")) };
        Err(format!("Lean refuses {f}{at}:\n{}", head(&format!("{out}\n{}", r.err), 40)))
    }
}

struct Judged {
    theorem: String,
    verdict: String,
    about: String,
    /// Definitions of the folder that the statement uses besides the tested ones.
    words: String,
    statement: String,
}

/// The gate's table, or why there is none.
fn judge(spec: &Spec, lean: &Lean, answer: &str) -> Result<(bool, Vec<Judged>), String> {
    let proofs = spec.proofs.as_deref().unwrap();
    lean.compile(&spec.dir, proofs)?;
    let mut c = lean.command();
    let mut modules = Vec::new();
    for f in spec.libs.iter().chain([&spec.model, &spec.proofs.clone().unwrap()]) { modules.push(stem(f)?.to_string()); }
    if let Some(n) = crate::gate::native(&lean.gate, &["LeanLift/Claim.lean"], &|| lean.command()) {
        c = n.command();
        c.env("LEAN_PATH", &lean.path).current_dir(&lean.work);
    } else {
        c.arg("--run").arg(&lean.gate);
    }
    c.args([answer, &modules.join(",")]);
    for k in &spec.claims {
        c.arg(match &k.example { Some(e) => format!("{}:{e}", k.theorem), None => k.theorem.clone() });
    }
    let r = run(c, None, &lean.work.join("gate.log"), LIMIT)?;
    let rows: Vec<Vec<&str>> = r.out.lines().map(|l| l.split('\t').collect()).collect();
    if let Some(k) = rows.iter().find(|r| r[0] == "kernel") {
        return Err(format!("the kernel check stopped: {}", k.get(1).unwrap_or(&"")));
    }
    if !r.ok || rows.len() != spec.claims.len() + 1 || rows.iter().skip(1).any(|r| r.len() != 6) {
        return Err(format!("the gate did not finish:\n{}", head(&format!("{}\n{}", r.err, r.out), 15)));
    }
    Ok((rows[0].get(1) == Some(&"yes"), rows[1..].iter().map(|r| Judged {
        theorem: r[0].into(), verdict: r[1].into(), about: r[2].into(), words: r[4].into(), statement: r[5].into(),
    }).collect()))
}

// ─── One folder, start to end ───────────────────────────────────────────────

/// Every file the check rests on: the folder's, those `check.toml` names, and what any of
/// them includes by a quoted path.
fn files(spec: &Spec) -> Vec<PathBuf> {
    fn walk(d: &Path, out: &mut Vec<PathBuf>) {
        for e in fs::read_dir(d).into_iter().flatten().flatten() {
            let p = e.path();
            if p.is_dir() { walk(&p, out) } else if p.file_name().is_some_and(|n| n != "result.json") { out.push(p) }
        }
    }
    let mut todo = Vec::new();
    walk(&spec.dir, &mut todo);
    let named = spec.impls.iter().flat_map(|i| i.src.iter().chain(&i.mutate)).chain(&spec.libs)
        .chain([&spec.model]).chain(&spec.proofs).chain(&spec.extra);
    todo.extend(named.map(|f| plain(&spec.dir.join(f))));
    let mut out = Vec::new();
    while let Some(f) = todo.pop() {
        if out.contains(&f) || !f.is_file() { continue; }
        for l in fs::read_to_string(&f).unwrap_or_default().lines() {
            let l = l.trim();
            let Some(rest) = l.strip_prefix("#include").or(l.strip_prefix("#[path")) else { continue };
            if let Some(q) = rest.split('"').nth(1) { todo.push(plain(&f.parent().unwrap().join(q))); }
        }
        out.push(f);
    }
    out.sort();
    out
}

/// FNV-1a over those files, so the guide can tell an old result from a new one. A project
/// that is moved as a whole keeps its results.
fn fingerprint(spec: &Spec) -> String {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let files = files(spec);
    let top = common(spec.dir.join("x"), &files);
    for f in &files {
        let name = f.strip_prefix(&top).unwrap_or(f).to_string_lossy().into_owned();
        for b in name.bytes().chain([0]).chain(fs::read(f).unwrap_or_default()).chain([0]) {
            h = (h ^ b as u64).wrapping_mul(0x100_0000_01b3);
        }
    }
    format!("{h:016x}")
}

/// The deepest folder that holds `first` and all of `files`.
fn common(first: PathBuf, files: &[PathBuf]) -> PathBuf {
    files.iter().fold(first.parent().unwrap_or(Path::new("/")).to_path_buf(), |c, f|
        c.components().zip(f.parent().unwrap_or(&c).components()).take_while(|(a, b)| a == b).map(|(a, _)| a).collect())
}

fn js(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o += "\\\"",
            '\\' => o += "\\\\",
            c if (c as u32) < 32 => o += &format!("\\u{:04x}", c as u32),
            c => o.push(c),
        }
    }
    o + "\""
}
fn jl(l: &[String]) -> String {
    format!("[{}]", l.iter().map(|s| js(s)).collect::<Vec<_>>().join(", "))
}

struct Opts {
    paths: Vec<PathBuf>,
    lean_path: PathBuf,
    plant: bool,
    save: bool,
    /// Only the theorems: quick, and no verdict.
    proofs: bool,
}

fn check(path: &Path, o: &Opts, checkout: &Path) -> Result<bool, String> {
    let spec = Spec::load(path, checkout)?;
    let work = std::env::temp_dir().join(format!("lift-check-{}-{}", spec.name, std::process::id()));
    let _ = fs::remove_dir_all(&work);
    fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    let done = run_all(&spec, o, &work);
    if std::env::var_os("LEANLIFT_KEEP").is_none() { let _ = fs::remove_dir_all(&work); } else { eprintln!("  kept {}", work.display()); }
    done
}

/// Judge the claims and print them: are all accepted, and each with its verdict.
fn theorems<'a>(spec: &'a Spec, lean: &Lean, label: &str) -> (bool, Vec<(&'a Claim, Judged, bool)>) {
    let (mut proved, mut rows) = (false, Vec::new());
    if spec.proofs.is_some() {
        match judge(spec, lean, &spec.answer) {
            Err(e) => println!("  proofs: NOT ACCEPTED. {e}"),
            Ok((floats, judged)) => {
                proved = true;
                for (c, j) in spec.claims.iter().zip(judged) {
                    let mut ok = j.verdict == "ok";
                    let mut why = j.verdict.clone();
                    if ok && floats && c.covers.is_none() {
                        ok = false;
                        why = "the model computes with floats: say in `covers` which arithmetic this is about".into();
                    }
                    proved &= ok;
                    println!("  {} {}", if ok { label } else { "REFUSED " }, c.says);
                    if let Some(k) = &c.covers { println!("      covers: {k}"); }
                    if !ok { println!("      why: {why}"); }
                    println!("      {} : {}", j.theorem, j.statement);
                    if !j.words.is_empty() { println!("      read also the definition of: {}", j.words); }
                    rows.push((c, j, ok));
                }
            }
        }
    }
    (proved, rows)
}

fn run_all(spec: &Spec, o: &Opts, work: &Path) -> Result<bool, String> {
    println!("\n{}  ({}, from {})", spec.name, if spec.private { "PRIVATE" } else { "public" }, spec.repo);
    println!("  checks: {}", spec.source);
    let before = fingerprint(spec);

    // 1. Inputs.
    let ins = if o.proofs { Vec::new() } else { inputs(spec)? };
    let file = work.join("inputs.txt");
    let mut f = fs::File::create(&file).map_err(|e| e.to_string())?;
    let mut t = String::new();
    for v in &ins { t += &(v.iter().map(i128::to_string).collect::<Vec<_>>().join(" ") + "\n"); }
    f.write_all(t.as_bytes()).map_err(|e| e.to_string())?;

    // 2. The model.
    crate::ensure_support_lib(&o.lean_path)?;
    let lib = o.lean_path.canonicalize().map_err(|e| e.to_string())?;
    let more = std::env::var("LEAN_PATH").map(|p| format!(":{p}")).unwrap_or_default();
    let lean = Lean {
        path: format!("{}:{}{more}", work.display(), lib.display()),
        work: work.to_path_buf(),
        gate: lib.join("CheckGate.lean"),
    };
    if !lean.gate.exists() { return Err(format!("no {GATE}; run from the leanlift checkout or give --lean-path")); }
    for l in &spec.libs { lean.compile(&spec.dir, l)?; }
    lean.compile(&spec.dir, &spec.model)?;
    if o.proofs {
        if spec.proofs.is_none() { return Err("there is no `proofs` in check.toml".into()); }
        let (proved, _) = theorems(spec, &lean, "proved  ");
        println!("  no verdict: the code was not run");
        return Ok(proved);
    }
    let module = stem(&spec.model)?;
    fs::write(work.join("LiftRun.lean"), format!(
        "import {module}\ndef main : IO Unit := do\n  let i ← IO.getStdin\n  let o ← IO.getStdout\n  repeat\n    let l ← i.getLine\n    \
         if l.isEmpty then break\n    o.putStrLn ({} ((l.trimAscii.toString.splitOn \" \").filterMap String.toInt?))\n", spec.answer))
        .map_err(|e| e.to_string())?;
    let mut c = lean.command();
    c.args(["--run", "LiftRun.lean"]);
    let r = run(c, Some(&file), &work.join("model"), LIMIT)?;
    let model: Vec<String> = r.out.lines().map(|l| l.trim().to_string()).collect();
    if !r.ok || model.len() != ins.len() {
        return Err(format!("the model gave {} answers for {} inputs{}:\n{}", model.len(), ins.len(),
            if r.timed_out { " before the time limit" } else { "" }, head(&format!("{}\n{}", r.err, r.out), 15)));
    }
    let mut kinds: Vec<&String> = model.iter().collect();
    kinds.sort();
    kinds.dedup();
    println!("  inputs: {} ({} different answers from the model)", ins.len(), kinds.len());

    // 3. Each implementation against the model.
    let mut tested = true;
    let (mut lines, mut planted, mut notes) = (Vec::new(), Vec::new(), Vec::new());
    for im in &spec.impls {
        let dir = work.join(format!("impl-{}", lines.len()));
        let exe = build(spec, im, &spec.dir, &dir, false)?;
        let (got, r) = answers(&exe, &file, &dir.join("run"), LIMIT)?;
        let bad: Vec<usize> = (0..ins.len()).filter(|i| got.get(*i) != Some(&model[*i])).collect();
        if bad.is_empty() && r.ok && got.len() == ins.len() {
            println!("  {:<14} equal on every input", im.name);
            lines.push(format!("{}: equal on all {} inputs", im.name, ins.len()));
        } else {
            tested = false;
            let died = if got.len() < ins.len() { format!(", stopped after {} answers", got.len()) } else { String::new() };
            println!("  {:<14} DIFFERS on {} of {} inputs{died}", im.name, bad.len(), ins.len());
            // The plainest example: an edge of every argument if there is one.
            for i in bad.iter().take(3) {
                println!("      {}\n        code:  {}\n        model: {}", shown(spec, &ins[*i]),
                    got.get(*i).map_or("(no answer)".into(), |s| shown_answer(spec, s)), shown_answer(spec, &model[*i]));
            }
            if !r.ok { println!("{}", head(&r.err, 5)); }
            lines.push(format!("{}: differs on {} of {} inputs, first at {}", im.name, bad.len(), ins.len(),
                bad.first().map_or(String::new(), |i| shown(spec, &ins[*i]))));
            continue;
        }
        // 4. Undefined behaviour and silent overflow.
        match (&im.strict_off, im.lang) {
            (Some(why), _) => notes.push(format!("{}: undefined behaviour and overflow not checked: {why}", im.name)),
            (None, None) if !im.strict => notes.push(format!("{}: undefined behaviour and overflow not checked: it has its own build", im.name)),
            (None, Some(Lang::Go)) => {}    // Go defines both.
            (None, l) => {
                let d = dir.join("strict");
                let exe = build(spec, im, &spec.dir, &d, true)?;
                let (s, r) = answers(&exe, &file, &d.join("run"), LIMIT)?;
                if let Some(i) = (0..ins.len()).find(|i| s.get(*i) != got.get(*i)) {
                    tested = false;
                    let what = if l == Some(Lang::Rust) { "overflows, or fails a debug check," } else { "has undefined behaviour" };
                    println!("  {:<14} {what} at {}", im.name, shown(spec, &ins[i]));
                    let why: Vec<&str> = r.err.lines().filter(|l| l.contains("runtime error") || l.contains("ERROR:")).collect();
                    println!("{}", head(&why.join("\n"), 2));
                    lines.pop();
                    lines.push(format!("{}: {what} at {}", im.name, shown(spec, &ins[i])));
                } else if !r.ok {
                    return Err(format!("{}: the strict build failed at its end:\n{}", im.name, head(&r.err, 6)));
                }
            }
        }
        // 5. Would these inputs notice a mistake?
        if let (Some(m), true) = (&im.mutate, o.plant) {
            let p = plant(spec, im, m, &file, &model, &dir)?;
            println!("  {:<14} {} of {} planted errors change an answer{}", "", p.noticed, p.compiled,
                if p.cut { format!(" (a sample of {MOST_EDITS})") } else { String::new() });
            for m in p.missed.iter().take(8) { println!("      unnoticed, {m}"); }
            if p.missed.len() > 8 { println!("      … and {} more, in result.json", p.missed.len() - 8); }
            if p.compiled == 0 { notes.push(format!("{}: no edit of {m} could be built, so how much the inputs would notice is not known", im.name)); }
            planted.push(p);
        }
    }
    if planted.is_empty() {
        notes.push(if tested { "no errors were planted, so how much the inputs would notice is not known" }
            else { "how much the inputs would notice: errors are planted once the code matches the model" }.into());
    }

    // 6. The theorems.
    let (proved, rows) = theorems(spec, &lean, if tested { "proved  " } else { "true of the model, not of the code: " });
    let wrong = spec.proofs.is_some() && !proved;
    let wrong_impls = lines.iter().filter(|l| !l.contains(": equal on all ")).count();
    let level: &str = match (tested, proved) {
        (true, true) => "TESTED and PROVED",
        (true, false) => "TESTED, not proved",
        (false, _) => &format!("NEITHER: {wrong_impls} of {} implementations do not match the model{}", spec.impls.len(),
            if proved { ", so its theorems say nothing about them" } else { "" }),
    };
    let level: &str = match &spec.fault {
        Some(f) if tested => &format!("{level}, for code with a KNOWN FAULT: {f}"),
        _ => level,
    };
    println!("  verdict: {level}");
    for l in spec.limits.iter().chain(&notes) { println!("    not shown: {l}"); }

    if o.save {
        let claims: Vec<String> = rows.iter().map(|(c, j, ok)| format!(
            "    {{\"theorem\": {}, \"accepted\": {ok}, \"says\": {}, \"covers\": {}, \"about\": {}, \"verdict\": {}, \"statement\": {}}}",
            js(&c.theorem), js(&c.says), js(c.covers.as_deref().unwrap_or("")), js(&j.about), js(&j.verdict), js(&j.statement))).collect();
        let plants: Vec<String> = planted.iter().map(|p| format!(
            "    {{\"file\": {}, \"planted\": {}, \"noticed\": {}, \"unnoticed\": {}}}", js(&p.file), p.compiled, p.noticed, jl(&p.missed))).collect();
        let text = format!("{{\n  \"name\": {},\n  \"visibility\": {},\n  \"repo\": {},\n  \"fingerprint\": {},\n  \"verdict\": {},\n  \
            \"inputs\": {},\n  \"code\": {},\n  \"planted_errors\": [\n{}\n  ],\n  \"claims\": [\n{}\n  ],\n  \"not_shown\": {}\n}}\n",
            js(&spec.name), js(if spec.private { "private" } else { "public" }), js(&spec.repo), js(&before), js(level), ins.len(),
            jl(&lines), plants.join(",\n"), claims.join(",\n"), jl(&spec.limits.iter().chain(&notes).cloned().collect::<Vec<_>>()));
        fs::write(spec.dir.join("result.json"), text).map_err(|e| e.to_string())?;
    }
    Ok(tested && !wrong)
}

// ─── The guide: what is what ────────────────────────────────────────────────

fn folders(p: &Path, out: &mut Vec<PathBuf>) {
    if p.join("check.toml").exists() { out.push(p.to_path_buf()); return; }
    let mut v: Vec<PathBuf> = fs::read_dir(p).into_iter().flatten().flatten().map(|e| e.path()).filter(|p| p.is_dir()).collect();
    v.sort();
    for d in v { folders(&d, out); }
}

/// A value of a `result.json` this program wrote: one `"key": "text"` per line.
fn saved(json: &str, key: &str) -> Option<String> {
    let l = json.lines().find_map(|l| l.trim().strip_prefix(&format!("\"{key}\": \"")))?;
    Some(l.trim_end_matches(',').trim_end_matches('"').replace("\\\"", "\"").replace("\\\\", "\\"))
}

fn guide(o: &Opts, checkout: &Path) -> Result<(), String> {
    let mut dirs = Vec::new();
    for p in &o.paths { folders(p, &mut dirs); }
    let mut specs = Vec::new();
    for d in &dirs { specs.push(Spec::load(d, checkout)?); }
    if specs.iter().any(|s| s.private) && specs.iter().any(|s| !s.private) {
        return Err("public and private examples don't go in one guide".into());
    }
    let private = specs.iter().any(|s| s.private);
    println!("| example | what it checks | from |{} how far |", if private { " why private |" } else { "" });
    println!("|---|---|---|{}---|", if private { "---|" } else { "" });
    for s in &specs {
        let r = fs::read_to_string(s.dir.join("result.json")).unwrap_or_default();
        let level = match (saved(&r, "verdict"), saved(&r, "fingerprint")) {
            (Some(v), Some(f)) if f == fingerprint(s) => v,
            (Some(_), _) => "changed since it was last checked".into(),
            _ => "not checked yet".into(),
        };
        let langs: Vec<&str> = s.impls.iter().map(|i| i.name.as_str()).collect();
        let langs = if langs.len() > 4 { format!("{} implementations", langs.len()) } else { langs.join(", ") };
        println!("| `{}` | {} ({}) | {} |{} {level} |", s.name, s.source, langs, s.repo,
            s.why_private.as_ref().filter(|_| private).map_or(String::new(), |w| format!(" {w} |")));
    }
    Ok(())
}

// ─── Command line ───────────────────────────────────────────────────────────

fn usage() -> ! {
    eprintln!("usage: lift check [--no-planting] [--no-save] [--lean-path <dir>] <folder>…\n\
        \x20      lift check --proofs <folder>…    only the theorems, while you write them: no verdict\n\
        \x20      lift check --guide <folder>…     a table of the examples: what, from where, how far\n\n\
        A folder has check.toml, a Lean model and the code. See docs/CHECK.md.\n\
        Exit code: 0 tested and every claim proved, 1 a difference or a refused claim, 2 it could not be run.");
    exit(2)
}

pub fn main(a: Vec<String>) -> ! {
    let mut o = Opts { paths: vec![], lean_path: "lean".into(), plant: true, save: true, proofs: false };
    let mut table = false;
    let mut it = a.into_iter();
    while let Some(f) = it.next() {
        match f.as_str() {
            "--guide" => table = true,
            "--no-planting" => o.plant = false,
            "--proofs" => o.proofs = true,
            "--no-save" => o.save = false,
            "--lean-path" => o.lean_path = it.next().unwrap_or_else(|| usage()).into(),
            f if f.starts_with('-') => usage(),
            p => o.paths.push(p.into()),
        }
    }
    if o.paths.is_empty() { usage(); }
    if !o.lean_path.join("CheckGate.lean").exists() {
        // Called from somewhere else: use the checkout this program was built in.
        let built = Path::new(env!("CARGO_MANIFEST_DIR")).join("lean");
        if built.join("CheckGate.lean").exists() { o.lean_path = built; }
    }
    let checkout = o.lean_path.canonicalize().ok().and_then(|p| p.parent().map(Path::to_path_buf)).unwrap_or_default();
    if table {
        if let Err(e) = guide(&o, &checkout) { eprintln!("error: {e}"); exit(2); }
        exit(0);
    }
    let mut code = 0;
    for p in &o.paths {
        match check(p, &o, &checkout) {
            Ok(true) => {}
            Ok(false) => code = code.max(1),
            Err(e) => { println!("  could not be checked: {e}"); code = 2; }
        }
    }
    exit(code)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn edits_skip_comments_text_and_hash_lines() {
        let s = "#include <x>\n// a < b\nint f(int a) { /* 1+1 */ return a < 10 ? g(\"a+b\") : a->b; }\n";
        let e = edits(s, None);
        let w: Vec<(&str, &str)> = e.iter().map(|e| (&s[e.at.clone()], e.with.as_str())).collect();
        assert_eq!(w, [("<", "<="), ("10", "11"), ("10", "9")]);
        assert!(e.iter().all(|e| e.line == 3));
        assert!(edits(s, Some((1, 2))).is_empty());
    }

    #[test]
    fn edits_drop_updates_and_swap_saturation() {
        let s = "  self.t = now;\n  let x = a.saturating_add(b);\n  n += 2;\n  if x == y { f(); }\n";
        let w: Vec<(&str, String)> = edits(s, None).into_iter().map(|e| (&s[e.at.clone()], e.with)).collect();
        let gone: Vec<&str> = w.iter().filter(|e| e.1.is_empty()).map(|e| e.0).collect();
        assert_eq!(gone, ["self.t = now;", "n += 2;"]);
        assert!(w.contains(&("saturating_add", "wrapping_add".into())));
    }

    #[test]
    fn where_keeps_only_what_fits() {
        let text = format!("visibility = \"public\"\ninputs = 2000\nwhere = [\"a <= b\", \"b != 7\"]\n{HEAD}{BODY}");
        let s = spec(&text, Path::new("/"), Path::new("/co")).unwrap();
        let v = inputs(&s).unwrap();
        assert!(v.len() == 2000 && v.iter().all(|r| r[0] <= r[1] && r[1] != 7));
        assert!(spec(&text.replace("a <= b", "a <= c"), Path::new("/"), Path::new("/co")).is_err());
    }

    #[test]
    fn a_stand_in_keeps_relative_paths_and_the_original() {
        let t = std::env::temp_dir().join(format!("lift-stand-in-{}", std::process::id()));
        let _ = fs::remove_dir_all(&t);
        fs::create_dir_all(t.join("p/src/deep")).unwrap();
        fs::create_dir_all(t.join("p/checks/c")).unwrap();
        fs::write(t.join("p/src/f.h"), "old").unwrap();
        fs::write(t.join("p/src/g.h"), "g").unwrap();
        fs::write(t.join("p/checks/c/w.c"), "w").unwrap();
        let (d, f) = stand_in(&t.join("p"), &t.join("p/checks/c"), &t.join("p/src/f.h"), &t.join("s")).unwrap();
        fs::write(&f, "new").unwrap();
        assert_eq!(fs::read_to_string(d.join("../../src/f.h")).unwrap(), "new");
        assert_eq!(fs::read_to_string(d.join("../../src/g.h")).unwrap(), "g");
        assert_eq!(fs::read_to_string(d.join("w.c")).unwrap(), "w");
        assert_eq!(fs::read_to_string(t.join("p/src/f.h")).unwrap(), "old");
        let _ = fs::remove_dir_all(&t);
    }

    #[test]
    fn the_calendar_turns_over() {
        assert_eq!(next_day(20271231, true), 20280101);
        assert_eq!(next_day(20280228, true), 20280229);
        assert_eq!(next_day(20270228, true), 20270301);
        assert_eq!(next_day(20280301, false), 20280229);
        assert_eq!(next_day(20280101, false), 20271231);
        assert_eq!(month_length(2100, 2), 28);
        assert_eq!(month_length(2000, 2), 29);
    }

    fn spec(text: &str, dir: &Path, checkout: &Path) -> Result<Spec, String> {
        Spec::read(&toml::parse(text).unwrap(), dir.to_path_buf(), checkout)
    }
    const HEAD: &str = "name = \"t\"\nrepo = \"r\"\nsource = \"s\"\nmodel = \"M.lean\"\nlimits = [\"l\"]\nreturns = \"i32\"\n";
    const BODY: &str = "[[arg]]\nname = \"a\"\ntype = \"i32\"\n[[arg]]\nname = \"b\"\ntype = \"i32\"\n\
        [[impl]]\nname = \"c\"\nlang = \"c++\"\nsrc = [\"f.cpp\"]\ncall = \"f\"\n";

    #[test]
    fn private_examples_stay_outside_and_say_why() {
        let tmp = std::env::temp_dir();
        let co = tmp.join("checkout");
        let t = |vis: &str| format!("visibility = \"{vis}\"\n{HEAD}{BODY}");
        assert!(spec(&t("private"), &co.join("x"), &co).err().unwrap().contains("outside"));
        assert!(spec(&t("private"), &tmp.join("y"), &co).err().unwrap().contains("why_private"));
        assert!(spec(&format!("why_private = \"w\"\n{}", t("private")), &tmp.join("y"), &co).unwrap().private);
        assert!(!spec(&t("public"), &co.join("x"), &co).unwrap().private);
    }

    #[test]
    fn inputs_repeat_and_stay_in_range() {
        let tmp = std::env::temp_dir();
        let text = format!("visibility = \"public\"\ninputs = 3000\n{HEAD}\
            [[arg]]\nname = \"d\"\ntype = \"ymd\"\nmin = 20270115\nmax = 20290310\n\
            [[arg]]\nname = \"e\"\ntype = \"ymd\"\nmin = 20270115\nmax = 20290310\n\
            [[arg]]\nname = \"n\"\ntype = \"i8\"\nmin = -3\nmax = 90\n\
            [[arg]]\nname = \"x\"\ntype = \"f64\"\nmin = 0.5\nmax = 2\n{}", &BODY[BODY.find("[[impl").unwrap()..]);
        let s = spec(&text, &tmp, &tmp.join("co")).unwrap();
        let v = inputs(&s).unwrap();
        assert_eq!(v, inputs(&s).unwrap());
        assert!(v.len() > 2500);
        for r in &v {
            assert!((20270115..=20290310).contains(&r[0]) && r[0] % 100 <= month_length(r[0] / 10000, r[0] / 100 % 100));
            assert!((-3..=90).contains(&r[2]));
            assert!((0.5..=2.0).contains(&f64::from_bits(r[3] as u64)));
        }
        assert!(v.iter().any(|r| r[0] == r[1]) && v.iter().any(|r| next_day(r[1], true) == r[0]));
    }

    #[test]
    fn floats_must_say_which_arithmetic_is_proved() {
        let t = format!("visibility = \"public\"\nproofs = \"P.lean\"\n{}{BODY}[[claim]]\ntheorem = \"T\"\nsays = \"s\"\n", HEAD.replace("i32", "f64"));
        assert!(spec(&t, Path::new("/"), Path::new("/co")).err().unwrap().contains("covers"));
        assert!(spec(&(t + "covers = \"exact\"\n"), Path::new("/"), Path::new("/co")).is_ok());
    }
}
