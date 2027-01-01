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
- [x] **pae-labs/Diffo**: compared 2027-01-01. Same differential step; it adds
  harness checks, shrinking and theorem tracing, and has no extraction or proofs.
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
- VeriCodeGen, AI for Verifiable Coding (NeurIPS 2026 workshop, saved
  2026-09-03): its Lean Refactor Arena benchmark and papers. Submission
  deadlines have passed; reading only.
- openai/LongGapsBetweenPrimes, a Lean prime-gap bound (saved 2026-09-04).
  <https://github.com/openai/LongGapsBetweenPrimes>
- anthropics/fermats-last-theorem, Fermat's Last Theorem in Lean 4 (saved
  2026-09-05). <https://github.com/anthropics/fermats-last-theorem>
- leanprover-community/riemann-hypothesis, a Lean formalization project (saved
  2026-11-24). <https://github.com/leanprover-community/riemann-hypothesis>
- Google Research/Cogentic, "Unconditional Integer Factorization in Time
  L_N[1/3, O(1)]", with an AI-made Lean 4 formalization (saved 2026-12-09).
- githubnext/pdd-kit, a proof-driven development kit for coding agents (todo
  mails 2026-12-29). <https://github.com/githubnext/pdd-kit>
- Specular, push-button model checking, on Murat Demirbas's blog (todo mails
  2026-12-29).
- ahmadmustafaanis/KernelProof, Lean 4 equivalence of Triton/CUDA kernels
  against PyTorch (todo mails 2026-12-29).
  <https://github.com/ahmadmustafaanis/KernelProof>
- aws-samples/sample-minimal-lean-agent, a minimal agent harness in Lean 4
  (todo mails 2026-12-29).
  <https://github.com/aws-samples/sample-minimal-lean-agent>
- anthropics/rattle, to compare with leanlift (todo mails 2026-12-29).
  <https://github.com/anthropics/rattle>
- Precision Atlas, Lean-verified precision choices for scientific kernels
  (Sharma, Raman, arXiv 2611.40410) (ranked tables 2026-12-29).

## From the Diffo comparison

- [x] `streamed`: the declared-overflow rule must also require `t < stop`.
- [x] Take the wrap inputs from the source itself (clang
  `-fsanitize=unsigned-integer-overflow`) instead of a hand-written rule. Go and
  Solidity still use the rule.
- [x] `verify`: a failed postcondition makes the verdict fail.
- [x] `prove`: list the axioms of every theorem and allow only propext,
  Classical.choice and Quot.sound.
- [x] `lift mutants <example>`: plant small errors and report how many are caught.
  Hand-written models only; the extracted `rust-*` models are not scored yet.
- [x] Declared input range per example, edges first, recorded in report.json.
  `quant.cpp` loops forever for n >= 2^63, so its range ends there.
- [x] Shrink mismatches by rerunning both sides, for the report and for the repair
  loop.
- [x] Evaluate the Lean postcondition on the source's answer: one definition in
  `lean/LeanLift/Post.lean` for the test and the theorem. Run with a real Aeneas
  (f06cd91, Lean 4.38): every `rust-*` example and proof passes. `c2r-isqrt` was
  proved over Rust written by hand in cpp2rust's style, not over its own output.
- [ ] `scripts/build_aeneas.sh` takes the newest Aeneas, which broke the isqrt and
  bisect proofs and every `verify rust-*` once. Pin it to a commit that passes.
- [ ] `quant`: prove its postcondition for the hand-written model; today it is only
  tested.
- [x] `rust-*`: run the Rust as the oracle, not only the C++ mirror.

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

## Agents and quantum (cross-listed, 2026-12-22)

- [ ] **Kiro (AWS)** proves properties of its own agent harness in Lean 4, and
  found real bugs that way. <https://lnkd.in/p/gYkBewhS>,
  <https://lnkd.in/p/g86q5NQD> (also in le-harnais-v0)
- [ ] **LeanDojo-v2** (arXiv 2611.09048): a library for AI-assisted proving in
  Lean; runs local Hugging Face models and fine-tuned (LoRA) checkpoints.
  <https://pypi.org/project/lean-dojo-v2/> (also in le-harnais-v0)
- [ ] **Paper2Lean** (arXiv 2611.26272): agentic autoformalization of research
  papers. Code: <https://github.com/TTony2019/OptPaper>. The paper ran it only
  through Codex CLI; local models are untested. (also in le-harnais-v0)
- [ ] **QSP / Hamiltonian simulation checking.** Automated verification of
  Hamiltonian simulation circuits up to 256 qubits, arXiv 2610.39491.
  <https://lnkd.in/p/ggwhFHjd> (also in aria)
- [ ] **QECLean.** Quantum error-correcting codes formalized in Lean.
  <https://lnkd.in/p/gHTcmfmt> (also in aria)
- [ ] **DeepMind formal-quantum-computation.** A quantum Hoare logic library in
  Lean 4. <https://github.com/google-deepmind/formal-quantum-computation>
  (also in aria)
- [ ] **Phased outcome-complete simulation** (arXiv 2603.24717), with
  Microsoft's pauliverse Pauli-frame tool.
  <https://github.com/microsoft/qdk-ec/tree/main/pauliverse> (also in aria)

### Reading

- AxQM, a Lean benchmark built from Nielsen and Chuang, arXiv 2609.05157.
  (also in aria)
- Quantum linear optics formalized in Lean, with Quandela.
  <https://lnkd.in/p/g_TGRCCM> (also in aria)
- "Discovering formally verified quantum programs with AI", arXiv 2611.09822
  (todo mails 2026-12-29).
- "End-to-End Formalization of Quantum Error Correction", arXiv 2605.16523, a
  second Lean QEC library to compare with QECLean above (link lists
  2026-12-29).
