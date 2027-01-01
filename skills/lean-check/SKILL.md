---
name: lean-check
description: Check the core logic of a function you have just written or changed in C++, CUDA, Rust or Go against a Lean definition, prove what matters about it, and say honestly how far that got (tested, proved, or neither). Use it after writing logic that is easy to get subtly wrong and hard to see wrong, such as index and step arithmetic, rounding, date and unit conversion, clamping, bounds, state updates, or the same rule written twice for CPU and GPU. Not for I/O, glue, or code whose correctness is a matter of taste.
---

# Check the code you wrote against Lean

You make a folder with the real code, a Lean definition of the same function, and the
theorems that matter. `lift check <folder>` compares them on thousands of inputs, plants
errors to see whether those inputs would notice, and lets Lean's kernel judge the proofs.
You report its verdict. You never report your own.

The whole format is in `docs/CHECK.md` of the leanlift checkout. Start from the nearest
example in `examples/check`: `midpoint` (C++, Rust, Go), `days-30-360` (a written rule, dates),
`token-bucket` (state, Rust), `lerp` (floats), `cuda-clamp` (CUDA).

## Steps

1. **Pick the core.** Find the smallest piece whose answer the rest depends on: usually 5 to
   40 lines without I/O. If it sits inside a larger function, move it to a function of its own
   in the real code, where the real code calls it. Checking a copy proves nothing about the
   original. If you can't touch the code, have a script cut the lines out of the real file.

2. **Say what must be true, before you look at how the code does it.** Two to five sentences a
   user would recognise: "no date lands outside the grid", "a later date never gets an earlier
   step", "nobody writes past the end". If the request, the docs or a comment state a rule,
   use theirs. Where they leave something open, choose, and keep the choice for the report.

3. **Write the folder.**
   - *Where.* Public code of leanlift itself: `examples/check/<name>`. Anything else: outside
     the leanlift checkout. If the code is not public, `visibility = "private"` with
     `why_private`. When you don't know, it is private.
   - *Code.* `call` for a plain function of numbers. Otherwise a small program that reads one
     input per line and prints one answer per line: for CUDA, state, arrays, exceptions.
     Point `src` at the real file, with a path. Use the flags of the real build.
   - *Inputs.* One `[[arg]]` for each number that matters, with the range the code is meant
     for, and `where` for what it expects between them (`start <= end`). Put in `edges` every
     value where something changes: limits, zero, a full buffer, a leap day.
   - *State.* Test a new object and a few calls in a row, and prove the rest by induction over
     a list of calls. Say in `limits` that longer sequences were not run. Read hidden state
     through what the object offers, rather than opening it up for the test.
   - *`limits`.* What the check doesn't show. Write it now, and add to it as you go.

4. **Write the model. If there is a written rule, model the rule, not the code**: then the two
   can disagree. Without one, model the code operation by operation; the theorems are then the
   only thing that can say it is wrong. Run `lift check` with no claims yet. If it differs,
   find out which side is wrong:
   - the model misreads the rule or the code: fix the model;
   - the code is wrong: you found a bug. Never bend the model, the range or the inputs to hide
     it. If you wrote the code, or were asked to fix it, fix it and run again. If you were asked
     only to check, leave it: report the input that shows it, and try the fix on a copy.
   When wrong code must stay for now, a second folder can describe it as it stands, with
   `fault = "…"`, to prove how far the error goes. The verdict line then carries the fault.
   One folder gives one verdict, so keep wrong and right versions in folders of their own that
   share the rule (`model = "../Rule.lean"`), and put them in one folder once all match.

5. **Read the planted errors**, all of them: the output shows eight, `result.json` the rest. For
   each one nobody noticed, decide whether the edit can't change an answer or an input is
   missing. Add the missing edge or case and run again. If only a handful could be planted, the
   risky lines may have had none: make a few edits by hand on a copy. Errors are planted only
   once the code matches the model.

6. **Prove the sentences from step 2**, about the definition that `answer` runs. One theorem
   each, `says` in the user's words. Give every theorem with hypotheses an example that they
   can hold: `theorem foo_holds : not_vacuous% foo := fun h => h 3 5 (by decide)`. Use
   `abbrev` for a hypothesis you name, or `decide` can't see into it.
   `lift check --proofs <folder>` tries only the theorems, in seconds.
   If a sentence turns out false, that is a finding: prove the exception, or show the input.
   If you can't finish a proof in a few tries, drop the claim and say it is tested only.

7. **Report**, in this order, in a few lines:
   - the verdict, in the tool's word: TESTED and PROVED, TESTED, or NEITHER;
   - what was proved, as sentences, each with its `covers`;
   - any bug found, first if there is one, with the input that shows it;
   - what you chose where the request left it open;
   - what is not shown: `limits`, and planted errors that should have been noticed.
   With several folders, give each verdict. Under NEITHER the theorems are true of the model
   and not of the code: don't quote them for it.
   Say "proved" only for a claim the tool printed as `proved`, and "equal on N inputs" for the
   rest. Keep the folder: it is run again when the code changes.

## The model

- `answer : List Int → String` takes the numbers of one line, in the order of `[[arg]]`, and
  ends with `| _ => "?"`. Floats arrive as bit patterns: `LeanLift.Wire` has `f64`, `f32`,
  `bool` to read them and `ofF64`, `ofF32`, `ofBool` to write them. Integers go out with
  `toString`. A thrown exception from `call` is `THROW` in C++, `PANIC` in Rust and Go.
- **Integers.** Use `Int`. Put `Wire.wrapU 32 (…)` around each unsigned operation that could
  wrap in the code, `wrapS` for signed types in Rust and Go, `satU` for `saturating_*`. Signed
  overflow in C++ is undefined: keep it out of the range, or fix the code.
- **Dates.** An argument of type `ymd` is a day that exists, as the number 20270131, from 1900
  to 2199 unless you narrow it, with month ends more often than chance. `Wire.IsDate` says the
  same in a theorem, `Wire.monthLength` and `Wire.leap` help.
- **Division** of `Int` in Lean rounds down, in C++, Rust and Go toward zero. For negative
  numbers use `Int.tdiv` and `Int.tmod`.
- **Floats.** Write the formula once over any number type, run it with `Float`, and prove it
  for `Rat`. With only `+ - *`: `def f {α} [Add α] [Sub α] [Mul α] …`. With division,
  comparisons, constants or rounding: a structure holding those operations, with one value for
  `Float` and one for `Rat`. Keep the order of operations of the code. Theorems for `Rat` say
  `covers = "exact arithmetic; the floats are tested, not proved"`. Leave out `exp`, `log`,
  `sin`: their last bit differs between machines.
- **Loops and state.** A loop is a recursive function on a `Nat` count or on a list. State is
  a structure, and each operation a function from state to state. `answer` can run a whole
  sequence and print the final state.

## Proofs without Mathlib

- `omega` decides whole-number facts with `+ - *constant /constant %constant`, `min`, `max`,
  `if` after `split`. `grind` does linear facts over `Rat` and much else. `decide` settles
  closed facts, `decide +kernel` the ones with fractions.
- Try `simp only [f, g] at *; grind` first, then `split <;> omega`. Name what you need with
  `have`. If a case looks obvious and still fails, suspect the statement: `try grind` leaves
  the open goal to read.
- `omega` can't multiply two unknowns: `Int.mul_nonneg`, `Int.ediv_le_ediv`,
  `Int.le_ediv_iff_mul_le`, or `generalize a * b = x` when only its size matters. For `Rat`: `Rat.mul_le_mul_of_nonneg_right`,
  `Rat.div_mul_cancel`, `Rat.floor_le`, `Rat.le_floor_iff`, `Rat.floor_monotone`.
- Loops: induction on the count, for a statement strong enough to carry itself.
- To hand a proof to a model instead, see `lift propose` (docs/PROPOSE.md).

## Each language

- **C++**: `c++ -std=c++17 -O2` unless `flags` says otherwise. An ARM compiler, or `-march`
  with FMA, may fuse `a*b+c` and change the last bit. Add `-ffp-contract=off` only if the real
  build has it. A name may have its namespace: `call = "accrual::days"`. For a large project use `build` with a script that links its real objects.
- **CUDA**: read `cuda.md` beside this file first.
- **Rust**: functions must be `pub`. To test a type, add a `driver.rs` with one function that
  makes it and uses it, `src = ["bucket.rs", "driver.rs"]`, `use super::Bucket;` in the driver. Release builds wrap silently, so the strict build turns
  overflow checks on. If Aeneas is installed, `lift prove` can extract the model from the code
  itself, which is a stronger link than a test.
- **Go**: the file's own package is used, standard library only. `int` is 64 bits here. For
  slices or a type, add a driver file with its own `main` that reads and prints the lines,
  `src = ["../../smooth.go", "driver.go"]`, no `call`: both become one `package main`.

Run it as `lift check <folder>` with `lean` on the path. A run takes from a few seconds to a
minute. `--no-planting` is quicker while you are still fixing the model; the last run must
plant.
