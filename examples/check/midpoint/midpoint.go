package midpoint

// Midpoint is the middle of [a, b] without the overflow of (a + b) / 2. Either order.
func Midpoint(a, b uint32) uint32 {
	if a > b {
		a, b = b, a
	}
	return a + (b-a)/2
}
