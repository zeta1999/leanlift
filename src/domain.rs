//! Input ranges: which inputs an example is claimed for, and why.
//!
//! A limit that nobody writes down is a limit nobody checks: `quant.cpp` never
//! returns for `n ≥ 2^63`, and the vectors used to avoid that in silence. Each
//! kernel now states the range of every argument (the `requires` of SPEC §7). The
//! engine tries the edges of that range first, then the example's own vectors, and
//! refuses a vector outside it. The range is part of the report.

use crate::compare::Profile;
use crate::examples::Example;
use crate::sig::{FloatType, Ty};
use crate::vectors::{SplitMix64, Vector, SEED};
use std::collections::HashSet;

/// At most this many edge vectors: all combinations when they fit, else a fixed
/// sample of them.
const MAX_EDGES: usize = 300;

/// An inclusive range. Floats are finite; NaN and infinities are never in range.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Range {
    Int(u64, u64),
    Float(f64, f64),
}

pub struct Arg {
    pub name: &'static str,
    pub range: Range,
    /// Where the limits come from.
    pub why: &'static str,
}

/// A condition between arguments.
pub struct Rule {
    pub text: &'static str,
    holds: fn(&[u64]) -> bool,
}

pub struct Domain {
    pub args: Vec<Arg>,
    pub rule: Option<Rule>,
}

/// The vectors of one run.
pub struct Inputs {
    pub domain: Domain,
    /// The first `edges` come from the range, the rest from the example.
    pub vectors: Vec<Vector>,
    pub edges: usize,
}

fn arg(name: &'static str, range: Range, why: &'static str) -> Arg {
    Arg { name, range, why }
}

impl Domain {
    /// The inputs each kernel is claimed for.
    pub fn of(profile: Profile) -> Domain {
        use Range::{Float, Int};
        const U32: Range = Int(0, u32::MAX as u64);
        const U64: Range = Int(0, u64::MAX);
        const ALL: &str = "the whole type";
        let all = |names: &[&'static str], r: Range| names.iter().map(|n| arg(n, r, ALL)).collect();
        let mut rule = None;
        let args = match profile {
            Profile::Streamed => {
                rule = Some(Rule { text: "start < stop", holds: |a| a[1] < a[2] });
                all(&["deposit", "start", "stop", "t"], U64)
            }
            Profile::Avg => all(&["a", "b"], U32),
            Profile::Dot2 => all(&["a", "b", "c", "d"], U32),
            Profile::Isqrt => all(&["n"], U32),
            Profile::Bisect => all(&["n", "eps"], U32),
            Profile::Quant => vec![
                arg("prec", Int(2, 52), "mantissa bits, from fp8-E5M2 to f64"),
                arg("n", Int(0, (1 << 63) - 1), "from 2^63 on, the source's loop shifts by 64 and never ends"),
            ],
            Profile::Fadd => all(&["a", "b"], Float(f64::MIN, f64::MAX)),
            Profile::Fdot4 => ["a0", "a1", "a2", "a3", "b0", "b1", "b2", "b3"]
                .map(|n| arg(n, Float(0.001, 100.0), "positive and well scaled, so that another order of sums costs a few ulps"))
                .into(),
            Profile::ChebEval => {
                let mut v: Vec<Arg> = ["c0", "c1", "c2", "c3"]
                    .map(|n| arg(n, Float(-2.0, 2.0), "coefficients of a modest size"))
                    .into();
                v.push(arg("x", Float(-1.0, 1.0), "where Chebyshev polynomials are well conditioned"));
                v
            }
            Profile::OptGss => {
                rule = Some(Rule { text: "a < b", holds: |a| f64::from_bits(a[0]) < f64::from_bits(a[1]) });
                vec![
                    arg("a", Float(-20.0, 3.0), "the bracket holds the minimum, at 3"),
                    arg("b", Float(3.0, 20.0), "the bracket holds the minimum, at 3"),
                    arg("tol", Float(1e-12, 1.0), "above the rounding floor of the bracket"),
                ]
            }
            Profile::OptGd => vec![
                arg("x0", Float(-50.0, 50.0), "starting points near the minimum (1, 2)"),
                arg("y0", Float(-50.0, 50.0), "starting points near the minimum (1, 2)"),
                arg("eta", Float(0.01, 1.5), "above 1 the method diverges; the result is still compared"),
            ],
            Profile::OptHj => vec![
                arg("x0", Float(-50.0, 50.0), "starting points near the minimum (1, 2)"),
                arg("y0", Float(-50.0, 50.0), "starting points near the minimum (1, 2)"),
                arg("step", Float(0.05, 2.0), "the first step of the search"),
            ],
        };
        Domain { args, rule }
    }

    /// Why `v` is outside the range, or `None` if it is inside.
    pub fn outside(&self, v: &Vector, tys: &[Ty]) -> Option<String> {
        for ((a, &bits), &ty) in self.args.iter().zip(&v.args).zip(tys) {
            let inside = match a.range {
                Range::Int(lo, hi) => (lo..=hi).contains(&bits),
                Range::Float(lo, hi) => {
                    let (lo, hi) = (value(pattern(lo, ty), ty), value(pattern(hi, ty), ty));
                    (lo..=hi).contains(&value(bits, ty))
                }
            };
            if !inside {
                return Some(format!("{} is outside {}", a.name, a.range));
            }
        }
        let rule = self.rule.as_ref().filter(|r| !(r.holds)(&v.args))?;
        Some(format!("it breaks {}", rule.text))
    }

    /// Edge vectors: every combination of the arguments' edges, or a fixed sample
    /// with all the corners in which half the picks sit at or beside an earlier
    /// argument, because that is where comparisons go wrong.
    fn edge_vectors(&self, tys: &[Ty]) -> Vec<Vector> {
        let edges: Vec<Vec<u64>> = self.args.iter().zip(tys).map(|(a, &t)| edges(a.range, t)).collect();
        let mut seen = HashSet::new();
        let mut out = Vec::new();
        let mut keep = |args: Vec<u64>| {
            let v = Vector::new(args);
            if out.len() < MAX_EDGES && self.outside(&v, tys).is_none() && seen.insert(v.key()) {
                out.push(v);
            }
            out.len()
        };
        let all: usize = edges.iter().map(Vec::len).product();
        // `edges` starts with the two ends, so two per argument are the corners.
        let (sizes, full): (Vec<usize>, bool) = if all <= MAX_EDGES {
            (edges.iter().map(Vec::len).collect(), true)
        } else {
            (edges.iter().map(|e| e.len().min(2)).collect(), false)
        };
        for mut i in 0..sizes.iter().product() {
            keep(edges.iter().zip(&sizes).map(|(e, n)| { let x = e[i % n]; i /= n; x }).collect());
        }
        if !full {
            let mut rng = SplitMix64(SEED);
            for _ in 0..MAX_EDGES * 50 {
                let mut args: Vec<u64> = Vec::with_capacity(edges.len());
                for e in &edges {
                    let pick = if !args.is_empty() && rng.range(0, 1) == 0 {
                        let other = args[rng.range(0, args.len() as u64 - 1) as usize];
                        other.wrapping_add(rng.range(0, 2)).wrapping_sub(1) // beside or equal
                    } else {
                        e[rng.range(0, e.len() as u64 - 1) as usize]
                    };
                    args.push(pick);
                }
                if keep(args) == MAX_EDGES {
                    break;
                }
            }
        }
        out
    }
}

/// The edges of a range, its two ends first. Integers: the ends, their neighbours
/// and every power of two with its neighbours. Floats: the ends, their neighbours,
/// zeros, the smallest and the smallest normal numbers, and 1 with its neighbours.
fn edges(range: Range, ty: Ty) -> Vec<u64> {
    let mut v = Vec::new();
    match range {
        Range::Int(lo, hi) => {
            v.extend([lo, hi, lo.saturating_add(1), hi.saturating_sub(1)]);
            for k in 0..64 {
                v.extend([(1u64 << k) - 1, 1 << k, (1 << k) + 1]);
            }
            v.retain(|x| (lo..=hi).contains(x));
        }
        Range::Float(lo, hi) => {
            let (lo, hi) = (pattern(lo, ty), pattern(hi, ty));
            v.extend([lo, hi]);
            // A neighbour in bits is a neighbour in value, toward or away from zero.
            for x in [lo, hi, pattern(1.0, ty), pattern(-1.0, ty)] {
                v.extend([x, x.wrapping_sub(1), x.wrapping_add(1)]);
            }
            let sign = 1u64 << (ty.bits() - 1);
            let normal = if ty.bits() == 32 { f32::MIN_POSITIVE.to_bits() as u64 } else { f64::MIN_POSITIVE.to_bits() };
            v.extend([0, sign, 1, sign | 1, normal, sign | normal]);
            let (lo, hi) = (value(lo, ty), value(hi, ty));
            v.retain(|&x| (lo..=hi).contains(&value(x, ty)));
        }
    }
    let mut seen = HashSet::new();
    v.retain(|x| seen.insert(*x));
    v
}

/// The float a bit pattern stands for. A pattern too wide for `f32` is NaN.
pub fn value(bits: u64, ty: Ty) -> f64 {
    match ty.float() {
        Some(FloatType::F32) => u32::try_from(bits).map_or(f64::NAN, |b| f32::from_bits(b) as f64),
        _ => f64::from_bits(bits),
    }
}

/// An input as a person writes it: `deposit = 5, start = 0`, floats as numbers.
pub fn readable(domain: &Domain, v: &Vector, tys: &[Ty]) -> String {
    let show = |bits, ty: Ty| if ty.is_float() { format!("{:?}", value(bits, ty)) } else { bits.to_string() };
    let parts: Vec<String> =
        domain.args.iter().zip(&v.args).zip(tys).map(|((a, &b), &t)| format!("{} = {}", a.name, show(b, t))).collect();
    parts.join(", ")
}

/// A result token (decimal, bit pattern, `OVERFLOW`, `NAN`) as a person writes it.
pub fn readable_result(token: &str, ty: Ty) -> String {
    match token.parse() {
        Ok(bits) if ty.is_float() => format!("{:?}", value(bits, ty)),
        _ => token.to_string(),
    }
}

/// The bit pattern of `x` in `ty`, kept finite.
fn pattern(x: f64, ty: Ty) -> u64 {
    match ty.float() {
        Some(FloatType::F32) => (x.clamp(f32::MIN as f64, f32::MAX as f64) as f32).to_bits() as u64,
        _ => x.to_bits(),
    }
}

impl std::fmt::Display for Range {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            // 2^k - 1 reads better than its digits.
            Range::Int(lo, hi) if *hi > 0xffff && hi & hi.wrapping_add(1) == 0 => {
                write!(f, "{lo}..2^{}-1", hi.count_ones())
            }
            Range::Int(lo, hi) => write!(f, "{lo}..{hi}"),
            Range::Float(_, hi) if *hi == f64::MAX || *hi == f32::MAX as f64 => write!(f, "any finite"),
            Range::Float(lo, hi) if *lo > 0.0 && *lo < 1e-3 => write!(f, "{lo:e}..{hi}"),
            Range::Float(lo, hi) => write!(f, "{lo}..{hi}"),
        }
    }
}

/// `deposit, start, stop, t: 0..2^64-1; start < stop`
impl std::fmt::Display for Domain {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let groups: Vec<String> = self
            .args
            .chunk_by(|a, b| a.range == b.range)
            .map(|g| {
                let names: Vec<&str> = g.iter().map(|a| a.name).collect();
                format!("{}: {}", names.join(", "), g[0].range)
            })
            .collect();
        write!(f, "{}", groups.join("; "))?;
        self.rule.as_ref().map_or(Ok(()), |r| write!(f, "; {}", r.text))
    }
}

/// The vectors for `ex`: the edges of its range, then its own. An error if one of
/// its own is outside the range it states.
pub fn inputs(ex: &Example) -> Result<Inputs, String> {
    let mut domain = Domain::of(ex.profile);
    let tys = &ex.signature.args;
    if domain.args.len() != tys.len() {
        return Err(format!("example `{}` states no input range (it is for `lift prove` only)", ex.name));
    }
    for (a, ty) in domain.args.iter_mut().zip(tys) {
        // "Any finite" is narrower in f32; the report says which.
        if let Range::Float(lo, hi) = &mut a.range {
            if *hi == f64::MAX {
                (*lo, *hi) = (value(pattern(*lo, *ty), *ty), value(pattern(*hi, *ty), *ty));
            }
        }
    }
    let mut vectors = domain.edge_vectors(tys);
    let edges = vectors.len();
    let mut seen: HashSet<String> = vectors.iter().map(Vector::key).collect();
    for v in (ex.gen)() {
        if let Some(why) = domain.outside(&v, tys) {
            return Err(format!("vector `{}` of `{}` is outside the stated input range: {why}", v.key(), ex.name));
        }
        if seen.insert(v.key()) {
            vectors.push(v);
        }
    }
    Ok(Inputs { domain, vectors, edges })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::examples::{lookup, NAMES};
    use crate::sig::IntType;

    /// Examples that are compared with a source (the others are proof-only).
    fn compared() -> impl Iterator<Item = Example> {
        NAMES.iter().map(|n| lookup(n).unwrap()).filter(|e| {
            e.lang != crate::lang::Lang::Cpp || e.source.extension().is_some_and(|x| x != "rs")
        })
    }

    #[test]
    fn every_example_stays_in_its_range_and_starts_with_its_edges() {
        let mut n = 0;
        for ex in compared() {
            let i = inputs(&ex).unwrap_or_else(|e| panic!("{e}"));
            assert!(i.edges > 0 && i.edges <= MAX_EDGES, "{}", ex.name);
            assert!(i.vectors.iter().all(|v| i.domain.outside(v, &ex.signature.args).is_none()));
            let keys: HashSet<_> = i.vectors.iter().map(Vector::key).collect();
            assert_eq!(keys.len(), i.vectors.len(), "{}: a vector twice", ex.name);
            n += 1;
        }
        assert!(n > 20);
    }

    #[test]
    fn a_vector_outside_the_range_is_refused() {
        let mut ex = lookup("quant").unwrap();
        ex.gen = || vec![Vector::new(vec![2, 1 << 63])];
        let e = inputs(&ex).err().unwrap();
        assert!(e.contains("2 9223372036854775808") && e.contains("n is outside"), "{e}");
        let mut ex = lookup("streamed").unwrap();
        ex.gen = || vec![Vector::new(vec![1, 5, 5, 5])];
        assert!(inputs(&ex).err().unwrap().contains("it breaks start < stop"));
    }

    #[test]
    fn edges_hold_the_ends_and_the_places_where_comparisons_go_wrong() {
        let u64s = [Ty::Int(IntType::U64); 4];
        let v = Domain::of(Profile::Streamed).edge_vectors(&u64s);
        let has = |p: &dyn Fn(&[u64]) -> bool| v.iter().any(|v| p(&v.args));
        assert!(has(&|a| a == [u64::MAX, 0, u64::MAX, u64::MAX]));
        assert!(has(&|a| a[3] == a[1]) && has(&|a| a[3] == a[1].wrapping_add(1) && a[3] < a[2]));
        assert!(has(&|a| a[3] == a[2]) && has(&|a| a[3].wrapping_add(1) == a[2] && a[3] > a[1]));

        let n = edges(Range::Int(0, (1 << 63) - 1), Ty::Int(IntType::U64));
        assert_eq!(n[..4], [0, (1 << 63) - 1, 1, (1 << 63) - 2]);
        assert!(n.contains(&(1 << 62)) && !n.contains(&(1 << 63)));
        let f = edges(Range::Float(-1.0, 1.0), Ty::Float(FloatType::F64));
        assert!(f.contains(&1) && f.contains(&(1.0f64.to_bits() - 1)) && !f.contains(&(1.0f64.to_bits() + 1)));
    }

    #[test]
    fn nan_and_infinity_are_outside() {
        let f32s = [Ty::Float(FloatType::F32); 2];
        let d = Domain::of(Profile::Fadd);
        let at = |x: f32| d.outside(&Vector::new(vec![x.to_bits() as u64, 0]), &f32s);
        assert!(at(f32::MAX).is_none() && at(f32::MIN).is_none());
        assert!(at(f32::INFINITY).is_some() && at(f32::NAN).is_some());
    }
}
