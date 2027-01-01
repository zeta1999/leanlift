//! Shrinking: from a failing input to a small one that fails the same way.
//!
//! Each round proposes smaller inputs, runs both sides once on all of them, and
//! keeps the smallest that still fail. It stops when a round finds nothing smaller.
//! Everything proposed stays inside the example's input range. Arguments move one
//! at a time and also together, because a condition such as `start < stop ≤ t`
//! often lets none of them move alone.

use crate::compare::{compare, Comparison, Failure, FloatCompare, Profile};
use crate::domain::{value, Domain, Range};
use crate::lang::Lang;
use crate::leanrt::{self, Candidate, LeanEnv, Limited};
use crate::oracle::{self, Answers};
use crate::sig::{Signature, Ty};
use crate::vectors::Vector;
use std::collections::HashSet;
use std::path::Path;
use std::time::Duration;

/// A bound on the work; about ten rounds are usual.
const ROUNDS: usize = 25;
/// The most inputs in one round. Starting Lean takes longer than answering them.
const BATCH: usize = 20_000;
/// The longest one round may take the model; a second is usual.
const LIMIT: Duration = Duration::from_secs(60);

pub struct Shrunk {
    pub vector: Vector,
    pub rounds: usize,
}

/// Shrink `failing`. `still_fails` runs both sides on a batch.
///
/// Going only for the smallest input gets stuck: `deposit · t` overflows with a small
/// `t` only if `deposit` stays large. So there is one goal more per argument, which
/// keeps that one large and makes the others small. The smallest input found wins.
pub fn shrink(
    domain: &Domain,
    tys: &[Ty],
    failing: Vec<Vector>,
    still_fails: &mut dyn FnMut(&[Vector]) -> Result<Vec<bool>, String>,
) -> Result<Shrunk, String> {
    let goals: Vec<Option<usize>> = std::iter::once(None).chain((0..tys.len()).map(Some)).collect();
    let size = |v: &Vector, goal: &Option<usize>| match goal {
        None => (size(domain, v, tys, |_| true), 0),
        Some(i) => (size(domain, v, tys, |j| j != *i), u64::MAX - v.args[*i]),
    };
    let mut kept = vec![];
    let mut pool = failing;
    let mut tried: HashSet<String> = HashSet::new();
    let mut rounds = 0;
    loop {
        // The best input for each goal; stop when none of them got better.
        let best: Vec<Vector> =
            goals.iter().filter_map(|g| pool.iter().min_by_key(|v| size(v, g)).cloned()).collect();
        if rounds == ROUNDS || best.iter().map(|v| &v.args).eq(kept.iter().map(|v: &Vector| &v.args)) {
            break;
        }
        kept = best;
        let mut batch: Vec<Vector> = Vec::new();
        for (v, goal) in kept.iter().zip(&goals) {
            let mut new = smaller(domain, v, tys);
            if let Some(i) = goal {
                if let Range::Int(_, hi) = domain.args[*i].range {
                    new.push(v.clone());
                    new.last_mut().unwrap().args[*i] = hi;
                }
            }
            new.retain(|c| size(c, goal) < size(v, goal) && domain.outside(c, tys).is_none());
            new.retain(|c| tried.insert(c.key()));
            // Too many: an even sample, not the smallest, which are the least likely to fail.
            let every = new.len().div_ceil(BATCH / goals.len()).max(1);
            batch.extend(new.into_iter().step_by(every));
        }
        pool = kept.clone();
        if !batch.is_empty() {
            rounds += 1;
            let fails = still_fails(&batch)?;
            pool.extend(batch.into_iter().zip(fails).filter(|(_, f)| *f).map(|(v, _)| v));
        }
    }
    let vector = kept.into_iter().next().ok_or("nothing to shrink")?;
    Ok(Shrunk { vector, rounds })
}

/// How hard the `counted` arguments are to read: first how many are not small, then
/// the binary digits they take, then their values. Less is smaller.
fn size(domain: &Domain, v: &Vector, tys: &[Ty], counted: impl Fn(usize) -> bool) -> (usize, u32, u128) {
    let mut s = (0, 0, 0);
    for (i, ((a, &bits), &ty)) in domain.args.iter().zip(&v.args).zip(tys).enumerate() {
        if !counted(i) {
            continue;
        }
        let (large, digits, magnitude) = match a.range {
            Range::Int(..) => (bits >= 10, 64 - bits.leading_zeros(), bits as u128),
            Range::Float(..) => {
                let x = value(bits, ty);
                let (m, e) = dyadic(x);
                let digits = 64 - m.leading_zeros() + e.unsigned_abs() + (x < 0.0) as u32;
                (x.abs() >= 10.0 || x.fract() != 0.0, digits, x.abs() as u128)
            }
        };
        s = (s.0 + large as usize, s.1 + digits, s.2 + magnitude);
    }
    s
}

/// `|x| = m · 2^e` with `m` odd (0 for 0): the binary digits `x` really has.
fn dyadic(x: f64) -> (u64, i32) {
    let bits = x.to_bits();
    let (exp, frac) = ((bits >> 52) & 0x7ff, bits & ((1 << 52) - 1));
    let (m, e) = if exp == 0 { (frac, -1074) } else { (frac | 1 << 52, exp as i32 - 1075) };
    if m == 0 {
        return (0, 0);
    }
    let z = m.trailing_zeros();
    (m >> z, e + z as i32)
}

/// Inputs to try instead of `v`, for every argument alone and for groups of them.
fn smaller(domain: &Domain, v: &Vector, tys: &[Ty]) -> Vec<Vector> {
    let n = v.args.len();
    // All groups for up to five arguments, else singles, pairs and everything.
    let groups: Vec<u32> = (1u32..1 << n)
        .filter(|g| n <= 5 || g.count_ones() <= 2 || g.count_ones() as usize == n)
        .collect();
    let mut out = Vec::new();
    for g in groups {
        let members: Vec<usize> = (0..n).filter(|i| g >> i & 1 == 1).collect();
        // Integers: take the same amount off each, which keeps their distances:
        // everything, all but half, all but a quarter, …, a quarter, …, 1.
        let room = members.iter().filter_map(|&i| match domain.args[i].range {
            Range::Int(lo, _) => Some(v.args[i].saturating_sub(lo)),
            Range::Float(..) => None,
        });
        if let Some(room) = room.min() {
            for k in 0..64 - room.leading_zeros() {
                let part = room >> k;
                let mut steps = vec![part, room - part];
                if members.len() == 1 {
                    // Finer steps find an exact boundary in a few rounds.
                    steps.extend((9..16).map(|j| (part as u128 * j / 16) as u64));
                }
                for less in steps {
                    let mut c = v.clone();
                    for &i in &members {
                        if matches!(domain.args[i].range, Range::Int(..)) {
                            c.args[i] -= less;
                        }
                    }
                    out.push(c);
                }
            }
        }
        // Floats: the same simplification on each.
        if members.iter().any(|&i| tys[i].is_float()) {
            for step in 0..SIMPLER {
                let mut c = v.clone();
                for &i in &members {
                    if tys[i].is_float() {
                        c.args[i] = simpler(v.args[i], tys[i], step);
                    }
                }
                out.push(c);
            }
        }
    }
    out
}

/// The number of simplifications [`simpler`] knows.
const SIMPLER: u32 = 20;

/// The `step`-th way to simplify a float: 0, ±1, the positive, half, no fraction,
/// or only its leading binary digits.
fn simpler(bits: u64, ty: Ty, step: u32) -> u64 {
    let x = value(bits, ty);
    let y = match step {
        0 => 0.0,
        1 => 1.0_f64.copysign(x),
        2 => x.abs(),
        3 => x / 2.0,
        4 => x.trunc(),
        5 => x.round(),
        k => {
            // Keep 1, 2, 3, … digits, then ever more.
            let keep = [1, 2, 3, 4, 5, 6, 8, 10, 13, 17, 22, 28, 36, 45][k as usize - 6];
            f64::from_bits(x.to_bits() & (u64::MAX << (53 - keep)))
        }
    };
    if ty.bits() == 32 { (y as f32).to_bits() as u64 } else { y.to_bits() }
}

/// The smallest failing input of a run, with both answers.
pub struct Smallest {
    pub vector: Vector,
    pub source: String,
    pub lean: String,
    pub how: Failure,
    pub rounds: usize,
}

/// Both sides of a run, ready to be asked again.
pub struct Sides<'a> {
    pub lang: Lang,
    pub source: &'a Path,
    pub fn_name: &'a str,
    pub sig: &'a Signature,
    pub profile: Profile,
    pub float: Option<FloatCompare>,
    pub answers: &'a Answers,
    pub candidate: &'a Candidate,
    pub work_dir: &'a Path,
}

impl Sides<'_> {
    /// Both sides on other vectors, and, where that is the failure, whether the
    /// source is right there.
    fn compare(&self, vectors: &[Vector], how: Failure) -> Result<Comparison, String> {
        let mut src = oracle::again(
            self.lang, self.source, self.fn_name, self.sig, self.answers, vectors, self.work_dir,
        )?;
        // A wrong model may never return on an input that the vectors did not hold.
        let lean = match self.candidate.env {
            LeanEnv::Support(_) => {
                match leanrt::run_limited(self.candidate, vectors, self.work_dir, LIMIT)? {
                    Limited::Answers(lean) => lean,
                    _ => return Err("the model crashed or did not finish on a simpler input".into()),
                }
            }
            LeanEnv::Aeneas { .. } => leanrt::run(self.candidate, vectors, self.work_dir).map_err(|e| e.0)?,
        };
        if how == Failure::Postcondition {
            src.judge(self.fn_name, vectors, self.work_dir)?;
        }
        Ok(compare(vectors, &src, &lean, self.profile, self.float))
    }

    /// Shrink the failure `cmp` shows. `None` if it shows none. If a side cannot be
    /// asked again, the smallest failing vector of `cmp` itself is the answer.
    pub fn smallest(&self, cmp: &Comparison) -> Option<Smallest> {
        let how = cmp.failure()?;
        let domain = Domain::of(self.profile);
        let tys = &self.sig.args;
        let of = |c: &Comparison| -> Vec<Vector> {
            c.lines.iter().filter(|l| c.fails(l, how)).map(|l| l.vector.clone()).collect()
        };
        let shrunk = shrink(&domain, tys, of(cmp), &mut |batch| {
            let c = self.compare(batch, how)?;
            Ok(c.lines.iter().map(|l| c.fails(l, how)).collect())
        })
        .and_then(|s| Ok((self.compare(std::slice::from_ref(&s.vector), how)?, s.rounds)));
        let (c, rounds) = match shrunk {
            Ok((c, rounds)) => (c, rounds),
            Err(e) => {
                eprintln!("  warning: could not shrink the failing input ({e})");
                let l = cmp.lines.iter().filter(|l| cmp.fails(l, how)).min_by_key(|l| size(&domain, &l.vector, tys, |_| true))?;
                return Some(Smallest { vector: l.vector.clone(), source: l.cpp.clone(), lean: l.lean.clone(), how, rounds: 0 });
            }
        };
        let l = c.lines.into_iter().next()?;
        Some(Smallest { vector: l.vector, source: l.cpp, lean: l.lean, how, rounds })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sig::{FloatType, IntType};

    fn run(p: Profile, ty: Ty, from: Vec<Vec<u64>>, fails: impl Fn(&[u64]) -> bool) -> Shrunk {
        let d = Domain::of(p);
        let tys = vec![ty; d.args.len()];
        let from: Vec<Vector> = from.into_iter().map(Vector::new).collect();
        assert!(from.iter().all(|v| fails(&v.args) && d.outside(v, &tys).is_none()));
        let s = shrink(&d, &tys, from, &mut |b| Ok(b.iter().map(|v| fails(&v.args)).collect())).unwrap();
        assert!(fails(&s.vector.args) && d.outside(&s.vector, &tys).is_none());
        s
    }
    const U64: Ty = Ty::Int(IntType::U64);
    const U32: Ty = Ty::Int(IntType::U32);
    const F64: Ty = Ty::Float(FloatType::F64);

    #[test]
    fn arguments_tied_together_shrink_together() {
        // The eager `streamed` model: it multiplies although t >= stop.
        let eager = |a: &[u64]| a[3] >= a[2] && a[0] as u128 * (a[3] - a[1]) as u128 >= 1 << 64;
        let s = run(Profile::Streamed, U64, vec![vec![13_000_000_000_000_000_000, 561_570, 794_246, 901_633]], eager);
        // The least deposit with 3 · deposit ≥ 2^64.
        assert_eq!(s.vector.args, [6_148_914_691_236_517_206, 0, 1, 3]);
        assert!(s.rounds < ROUNDS);
    }

    #[test]
    fn integers_reach_the_exact_boundary() {
        let s = run(Profile::Avg, U32, vec![vec![4_000_000_000, 3_999_999_999]], |a| a[0] + a[1] >= 1 << 32);
        // One large argument reads better than two.
        assert_eq!(s.vector.args.iter().filter(|x| **x < 10).count(), 1);
        assert_eq!(s.vector.args[0] + s.vector.args[1], 1 << 32);
    }

    #[test]
    fn floats_become_simple_numbers() {
        let at = |x: f64, y: f64, e: f64| vec![x.to_bits(), y.to_bits(), e.to_bits()];
        let f = |b: u64| f64::from_bits(b);
        let s = run(Profile::OptGd, F64, vec![at(-37.218_443, 12.000_71, 0.733_1)], |a| f(a[0]) < f(a[1]) && f(a[2]) > 0.3);
        let got: Vec<f64> = s.vector.args.iter().map(|b| f(*b)).collect();
        assert_eq!(got, [0.0, 1.0, 1.0]);
    }

    #[test]
    fn a_dyadic_number_has_few_digits() {
        assert_eq!(dyadic(0.0), (0, 0));
        assert_eq!(dyadic(-0.75), (3, -2));
        assert_eq!(dyadic(48.0), (3, 4));
        assert_eq!(dyadic(f64::from_bits(1)), (1, -1074));
    }
}
