/// The middle of [a, b] without the overflow of (a + b) / 2. Either order.
pub fn midpoint(a: u32, b: u32) -> u32 {
    let (lo, hi) = if a > b { (b, a) } else { (a, b) };
    lo + (hi - lo) / 2
}
