#pragma once
#include <cstdint>
// The middle of [a, b] without the overflow of (a + b) / 2. Either order.
inline uint32_t midpoint(uint32_t a, uint32_t b) {
    if (a > b) { uint32_t t = a; a = b; b = t; }
    return a + (b - a) / 2;
}
