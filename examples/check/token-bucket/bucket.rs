/// A token bucket: holds at most `capacity` tokens and gains `refill` tokens per millisecond.
/// It starts full.
#[derive(Clone, Debug)]
pub struct Bucket {
    capacity: u64,
    refill: u64,
    tokens: u64,
    last_ms: u64,
}

impl Bucket {
    pub fn new(capacity: u64, refill: u64) -> Self {
        // Full, so whatever the first call refills changes nothing: any `last_ms` will do.
        Bucket { capacity, refill, tokens: capacity, last_ms: 0 }
    }

    /// Refills for the time since the last call, then grants all of `want` (true) or
    /// nothing (false). A clock that went backwards refills nothing, and the next call
    /// counts from the new, earlier time.
    pub fn take(&mut self, now_ms: u64, want: u64) -> bool {
        // Saturation is exact here: a result past u64::MAX is above `capacity` anyway.
        let elapsed = now_ms.saturating_sub(self.last_ms);
        let gained = elapsed.saturating_mul(self.refill);
        self.tokens = self.tokens.saturating_add(gained).min(self.capacity);
        self.last_ms = now_ms;
        if want <= self.tokens {
            self.tokens -= want;
            true
        } else {
            false
        }
    }
}
