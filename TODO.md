# TODO

Lane-specific checklists live in `docs/` (for example
[`docs/TODO-concurrency.md`](docs/TODO-concurrency.md)).

## Code to Lean

Other projects that bring code into Lean, to study and compare with leanlift.

- [ ] **Vermilion** (Verus meets Lean): a Lean 4 backend for the Verus Rust
  verifier. <https://github.com/ilyasergey/vermilion>
- [ ] **google/anneal**: formal verification of Rust programs in Lean 4.
  <https://github.com/google/anneal>
- [ ] **Runtime Verification's Rust to Lean 4 pipeline**, built on Hax and
  Aeneas and used on zkEVMs. <https://lnkd.in/p/gYV8_ESU>
- [ ] **pae-labs/Diffo**: compare its Lean bridging with leanlift's.
  <https://github.com/pae-labs/Diffo>

### Reading

- Will Crichton, notes comparing Verus and Lean on a bitset.
  <https://willcrichton.net/notes/verus-lean-bitset/>
- Velvet 2.0, Ilya Sergey's verifier. <https://lnkd.in/p/g_GTa7H2>
- Adam Chlipala, a series on verified code built by small refinement steps.
- DeepMind's formal-papers, a collection of formalized papers.
  <https://github.com/google-deepmind/formal-papers>
- LLNL FPChecker, finds floating-point errors in HPC code.
  <https://github.com/LLNL/FPChecker>
- TorchLean, verified neural-network examples.
  <https://robertboy18.github.io/TorchLean-Verified-Examples/>
- OpenAI's Lean certificates for Navier-Stokes and Euler results.
- matrix-math-publish: certified upper bounds on the matrix multiplication
  exponent, checked by a ~459 MB generated Lean certificate run with native
  evaluation. <https://github.com/bsd-developer/matrix-math-publish>

## Lean checkers and libraries

- [ ] **con-leche**: an outside Lean proof checker, proven never to accept
  False. <https://lnkd.in/p/grmbUMQn>
- [ ] **con-ron**: its Rust port, proved equivalent with Aeneas.
  <https://lnkd.in/p/gJaKTXp9>
- [ ] **MathGraph**: a Lean kernel about 14 times faster on Mathlib. Allow
  leanlift to use it for faster verification. <https://lnkd.in/p/gyA96kVc>
- [ ] **lean-cloud**: runs Lean in parallel across workers. Allow leanlift to
  use it for faster verification. <https://lnkd.in/p/g75Vmn5K>

## Numerics

- [ ] **lean-dojo FloatLib**: floating point in Lean, for leanlift's numeric
  code. <https://github.com/lean-dojo/FloatLib>

## Optional tools

- [ ] **everystate**: a TLA+ model checker written in Rust that replaces TLC. Add it as an
  optional tool of leanlift. <https://github.com/mattzcarey/everystate>
- [ ] **TLA+ model checking on a GPU**, reported 4,600 times faster.
  <https://praveenperera.com/blog/tla-model-checking-4600x-faster-on-a-gpu/>
