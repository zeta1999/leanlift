// A new bucket, then take(t, w) three times. `show` picks the answer, because a check
// takes one number back: 0 for which calls were granted (1 + 2 + 4), 1 for the tokens left.
// lift builds this beside bucket.rs, whose names come from the parent module.
use super::Bucket;

/// The tokens left, found through `take` alone: the largest `want` it would still grant.
fn left(b: &Bucket, now: u64) -> u64 {
    let (mut lo, mut hi) = (0, u64::MAX);
    while lo < hi {
        let mid = hi - (hi - lo) / 2;
        if b.clone().take(now, mid) { lo = mid } else { hi = mid - 1 }
    }
    lo
}

pub fn three_calls(capacity: u64, refill: u64, t1: u64, w1: u64, t2: u64, w2: u64, t3: u64, w3: u64, show: bool) -> u64 {
    let mut b = Bucket::new(capacity, refill);
    let granted = b.take(t1, w1) as u64 + 2 * b.take(t2, w2) as u64 + 4 * b.take(t3, w3) as u64;
    if show { left(&b, t3) } else { granted }
}
