// cuda_on_cpu.h: compile a CUDA kernel as C++ and run its threads one after another.
// For `lift check` (docs/CHECK.md, skills/lean-check/cuda.md). It tests which element a
// thread touches and what it computes. It is not a GPU: no races, no fused multiply-add,
// no flush of small numbers, no real atomics.
#pragma once
#include <algorithm>
#include <cmath>
#include <condition_variable>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <thread>
#include <vector>

#define __global__
#define __device__
#define __host__
#define __forceinline__ inline
#define __noinline__
#define __constant__ static
#define __shared__ static            // blocks run one at a time, so one copy is enough
#ifndef __restrict__
#define __restrict__
#endif

struct uint3 { unsigned x, y, z; };
struct dim3 {
    unsigned x, y, z;
    dim3(unsigned x = 1, unsigned y = 1, unsigned z = 1) : x(x), y(y), z(z) {}
};
inline thread_local uint3 threadIdx{}, blockIdx{};
inline thread_local dim3 blockDim{}, gridDim{};

namespace cuda_on_cpu {
struct Barrier {
    std::mutex m; std::condition_variable c; unsigned n = 0, here = 0, round = 0;
    void wait() {
        std::unique_lock<std::mutex> l(m);
        unsigned r = round;
        if (++here == n) { here = 0; ++round; c.notify_all(); } else c.wait(l, [&] { return round != r; });
    }
};
inline Barrier* barrier = nullptr;

template <class K> void one(dim3 g, dim3 b, unsigned bi, unsigned ti, K& k) {
    gridDim = g; blockDim = b;
    blockIdx = {bi % g.x, bi / g.x % g.y, bi / g.x / g.y};
    threadIdx = {ti % b.x, ti / b.x % b.y, ti / b.x / b.y};
    k();
}
// Every thread of every block, in order, or backwards: a kernel whose answer depends
// on the order has two threads writing one element. Run it both ways and compare.
template <class K> void launch(dim3 g, dim3 b, K k, bool backwards = false) {
    const unsigned ng = g.x * g.y * g.z, nb = b.x * b.y * b.z;
    for (unsigned i = 0; i < ng * nb; ++i) {
        const unsigned j = backwards ? ng * nb - 1 - i : i;
        one(g, b, j / nb, j % nb, k);
    }
}
// The same for a kernel that calls __syncthreads(): a CPU thread for each of a block's.
template <class K> void launch_with_barriers(dim3 g, dim3 b, K k) {
    const unsigned ng = g.x * g.y * g.z, nb = b.x * b.y * b.z;
    for (unsigned bi = 0; bi < ng; ++bi) {
        Barrier bar; bar.n = nb; barrier = &bar;
        std::vector<std::thread> t;
        for (unsigned ti = 0; ti < nb; ++ti) t.emplace_back([&, ti] { K mine = k; one(g, b, bi, ti, mine); });
        for (auto& x : t) x.join();
        barrier = nullptr;
    }
}
} // namespace cuda_on_cpu

inline void __syncthreads() {
    if (!cuda_on_cpu::barrier) { std::fputs("this kernel has __syncthreads(): use launch_with_barriers\n", stderr); std::abort(); }
    cuda_on_cpu::barrier->wait();
}

template <class T> T min(T a, T b) { return b < a ? b : a; }
template <class T> T max(T a, T b) { return a < b ? b : a; }
inline float rsqrtf(float x) { return 1.0f / std::sqrt(x); }
inline std::mutex& lift_atomic_lock() { static std::mutex m; return m; }
template <class T> T atomicAdd(T* p, T v) { std::lock_guard<std::mutex> l(lift_atomic_lock()); T o = *p; *p = o + v; return o; }
template <class T> T atomicMax(T* p, T v) { std::lock_guard<std::mutex> l(lift_atomic_lock()); T o = *p; *p = o < v ? v : o; return o; }
template <class T> T atomicMin(T* p, T v) { std::lock_guard<std::mutex> l(lift_atomic_lock()); T o = *p; *p = v < o ? v : o; return o; }
