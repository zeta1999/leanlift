# What is what: every example, where it is from, how far it is proved

All examples in this repository are public, and their code was written for it. Private
examples exist too. They live in other repositories, each with a guide of its own, and are
not named here. The tools refuse them inside this checkout ([CHECK.md](CHECK.md),
[PROPOSE.md](PROPOSE.md)).

Words: **tested** is equal to the code, bit for bit, on a fixed set of inputs (L1).
**Proved** is a theorem Lean's kernel accepts (L3), and the last column says what about.

## Folders checked with `lift check`

Made by `lift check --guide examples/check`. What each theorem says, and what is not shown,
is in the folder's `check.toml` and `result.json`.

| example | what it checks | from | how far |
|---|---|---|---|
| `cuda-clamp` | a CUDA kernel: which thread writes which element, and what (CUDA) | github.com/zeta1999/leanlift | TESTED and PROVED |
| `days-30-360` | a day count in C++ against its written rule (30/360 US), not against its own code (C++) | github.com/zeta1999/leanlift | TESTED and PROVED |
| `lerp` | a float formula: tested with floats, proved with exact numbers (C++) | github.com/zeta1999/leanlift | TESTED and PROVED |
| `midpoint` | one small function, the same in three languages (C++, Rust, Go) | github.com/zeta1999/leanlift | TESTED and PROVED |
| `token-bucket` | a rate limiter with state in Rust: a new bucket and three calls in a row (Rust) | github.com/zeta1999/leanlift | TESTED and PROVED |

## Examples built into `lift verify` and `lift prove`

Rows marked (a) were run on 2027-01-01 with Lean 4.37.1 and passed. The others need Aeneas,
cpp2rust, a Solidity toolchain or a model, and were not run that day: their state is the one
`tests/run.sh` checks where those are installed.

| example | what it is | source | how the model is made | how far |
|---|---|---|---|---|
| `streamed` (a) | vesting ramp, u64 | `examples/streamed/streamed.cpp` | by hand | tested, outside declared overflow |
| `rust-streamed` | the same in Rust | `examples/rust-kernels` | extracted | tested; proved: bounds, order |
| `cpp-streamed` | the same | as `streamed` | by a model | tested |
| `avg` (a) | midpoint that overflows, u32 | `examples/avg/avg.cpp` | by hand | tested, outside declared overflow |
| `c2r-avg`, `go-avg` | the same, C++ through Rust, and Go | `examples/avg`, `examples/go` | extracted; by a model | tested |
| `cpp-dot2`, `c2r-dot2`, `sol-dot2` | sum of two products, C++ and Solidity | `examples/dot2`, `examples/solidity` | by a model; extracted | tested |
| `rust-isqrt`, `c2r-isqrt` | whole square root, a loop | `examples/rust-kernels`, `examples/isqrt` | extracted | tested; proved: r² ≤ n < (r+1)² |
| `cpp-isqrt` | the same | `examples/isqrt/isqrt.cpp` | by a model | tested |
| `rust-bisect` | square root by bisection | `examples/rust-kernels` | extracted | tested; proved: lo² ≤ n < (lo+eps+1)² |
| `cpp-bisect` | the same | `examples/bisect/bisect.cpp` | by a model | tested |
| `quant` (a), `cpp-quant` | rounding to a low-precision grid | `examples/quant/quant.cpp` | by hand; by a model | tested |
| `models-fire` | a Petri net step in Rust | `examples/rust-kernels` | extracted | proved: token bounds |
| `link-buffer` | a bounded buffer in Rust | `examples/rust-kernels` | extracted | proved: never above its size |
| `rta-kernel` | response-time term in Rust | `examples/rust-kernels` | extracted | proved: formula, order |
| `orderbook-bid`, `orderbook-ask`, `sweep-fill` | order book pieces in Rust | `examples/rust-kernels`, `examples/orderbook` | extracted | proved, see `docs/PLAN-concurrency.md` |
| `fadd` (a), `fadd32` (a), `cpp-fadd`, `cpp-fadd32` | one float addition | `examples/fadd` | by hand; by a model | tested |
| `fdot4` (a) | float sum in another order | `examples/fdot/fdot4.cpp` | by hand | equal within 2 ulp only, on purpose |
| `cheb-eval` (a), `cpp-cheb-eval` | Chebyshev sum | `examples/cheb/cheb_eval.cpp` | by hand; by a model | tested |
| `opt-gss`, `opt-gd`, `opt-hj` (a), and `cpp-` each | three optimizers | `examples/opt` | by hand; by a model | tested |

Behavioural models (`lift model`) are in `examples/models` and `examples/fpga`, with their own
table in [TESTING.md](TESTING.md). Theorems used as goals for `lift propose` are listed in
[PROPOSE.md](PROPOSE.md).

**Adding one.** A new folder under `examples/check` needs `visibility = "public"`, its
source, and a row here: run the command above and paste its table. Code from anywhere else is
private until its owner says otherwise.
