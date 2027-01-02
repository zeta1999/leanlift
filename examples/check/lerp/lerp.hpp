#pragma once
// A point between a and b: t = 0 gives a, t = 1 is meant to give b.
inline double lerp(double a, double b, double t) { return a + t * (b - a); }
