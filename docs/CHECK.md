# `lift check`: real code against one Lean definition

`lift verify` and `lift prove` work on the examples built into this repository.
`lift check` takes a folder from anywhere: some real code, a Lean model of it, and the
theorems you want. It answers with what was tested, what was proved, and what neither covers.

```
lift check examples/check/midpoint          # check one folder, or several
lift check --proofs examples/check/midpoint # only the theorems, while writing them: no verdict
lift check --guide examples/check           # a table of them: what, from where, how far
```

`skills/lean-check/SKILL.md` tells a coding agent how to fill such a folder for a function
it has just written.

## The folder

| file | what it is |
|---|---|
| `check.toml` | what is checked, the inputs, the code, the claims, and what is not shown |
| `Model.lean` (any capitalised name) | the function in Lean, and `answer : List Int → String`, which reads one input and writes one answer |
| `ModelProofs.lean` | the theorems. It imports the model, so both are about the same definition |
| the code | files to call, or a small program around code that needs more than a call |
| `cases.txt` | optional: inputs you care about, one per line |
| `result.json` | written by the run |

```toml
name = "midpoint"
visibility = "public"            # or "private", with why_private = "…"
repo = "github.com/you/project"  # where the code is from
source = "what is checked, in a sentence"
model = "Midpoint.lean"
answer = "Midpoint.answer"       # default: answer
returns = "u32"                  # needed for `call`
inputs = 20000                   # default
where = ["a <= b", "b != 0"]     # optional: what the code expects of its inputs
cases = "cases.txt"              # optional
libs = ["../Shared.lean"]        # optional: other Lean files, in order
proofs = "MidpointProofs.lean"   # leave out, with the claims, if nothing is proved
limits = ["what this does not show"]   # required
fault = "what is wrong"          # optional: this describes code known to be wrong, as it stands

[[arg]]
name = "a"
type = "u32"                     # u8…u64, i8…i64, bool, f32, f64, ymd (a date, YYYYMMDD)
min = 0                          # optional; a float needs both or neither
max = 1000
edges = ["0", "999"]             # values where something changes; some are added for you

[[impl]]
name = "C++"
lang = "c++"                     # c++, cuda, rust, go
src = ["midpoint.hpp"]
call = "midpoint"                # call this function…
flags = ["-O2"]                  # the flags the real build uses
mutate = "midpoint.hpp"          # plant errors in this file…
lines = "10-30"                  # …on these lines

[[impl]]
name = "the real build"
build = "sh build.sh"            # …or build a program of your own, at $OUT
strict = "yes"                   # build.sh passes $STRICT to the compiler

[[claim]]
theorem = "Midpoint.exact_middle"
example = "Midpoint.exact_middle_holds"   # needed if the theorem has hypotheses
says = "what it means, in words"
covers = "which arithmetic"               # needed if the code uses floats
```

A program of your own reads one input per line, the arguments as whole numbers separated by
spaces, and prints one answer per line. Floats travel as their bit patterns, in both
directions, and every NaN as `nan`. A program that logs on stdout must send its log elsewhere.
Without `call`, leave out `returns`.

With `call`, every file of `src` is included, and in Rust a later file sees an earlier one
through `super`. Without it, C++ and CUDA compile all of `src`, and Rust compiles the first
file, which can name others with `#[path]`.

`libs` are compiled first, in order, then the model, then the proofs, so a library can't import
the model. A claimed theorem may be in any of them, and all go through the kernel check.
To check several versions of one function (the code, a fixed copy, the same in another
language), give each its own folder and share the Lean files: `model = "../Rule.lean"`.

`model`, `proofs`, `src`, `libs` and `mutate` may point outside the folder, at the real file (`../../src/fees.rs`),
by a relative path. Errors are planted in a stand-in of the project made of links, so the
original is never changed. The guide notices when such a file, or one it includes by a quoted
path, has changed since the last run.

An argument of type `ymd` is always a day that exists, from 1900 to 2199 unless `min` and `max`
say otherwise. Its only automatic edges are those two, so name the month ends you care about.

## What one run does

1. **Inputs.** Every combination of edges that fits in half the budget, then a mix of edges
   and random values, then pairs of arguments that are equal or one apart. The same inputs
   every time.
2. **Comparison.** Each implementation and the model answer all of them. Answers are compared
   as text, so floats are compared bit for bit, and `-0.0` is not `0.0`.
3. **Strict build.** C++ and CUDA run again with the undefined-behaviour and address checks,
   Rust with overflow checks. A difference there fails the check. `strict_off = "why"` skips it
   and prints the reason.
4. **Planted errors.** Small edits of the source, such as `<` for `<=`, 365 for 364, an update
   left out or `wrapping_` for `saturating_`, each built and run on the same inputs. The count says how much "equal on every input" is worth.
   Read the ones nobody noticed: either the edit can't matter, or an input is missing.
   They run side by side, one per core and fewer when there is not enough free memory.
   `LEANLIFT_JOBS=2` sets the number by hand.
5. **Proofs.** `lean/CheckGate.lean`, compiled once by `src/gate.rs` and run in its own process, puts the compiled model and proofs
   (and libraries) through the kernel again and accepts a theorem only if it rests on `propext`,
   `Classical.choice` and `Quot.sound` at most, its statement uses a definition that `answer`
   runs, and its hypotheses can hold together. It works the axioms out itself.

## The verdict

| verdict | meaning |
|---|---|
| TESTED and PROVED | equal on every input, and every claim accepted, about the same definition |
| TESTED, not proved | equal on every input, and no claims, or a claim refused |
| NEITHER | some implementation is not the model, so nothing proved about the model is about it |

Exit code 0, 1 or 2: fine, a difference or a refused claim, could not be run.

**What a theorem is about.** The link between code and model is the test, not a proof, unless
the model was extracted from the code (`lift prove`, Rust through Charon and Aeneas). For
floats the theorem is about the same formula with exact numbers, or with any rounding of a
stated kind, and `covers` says which. Nothing here proves a rounding error bound.

**What you still have to read.** The tool can't know whether a theorem says what you meant.
It prints the statement under your words for it, and names the other definitions it uses, so
that they can be compared.

## Public and private

| | public | private |
|---|---|---|
| label | `visibility = "public"` | `visibility = "private"` and `why_private` |
| where | anywhere | outside this checkout, or `lift check` refuses to run it |
| the list | [EXAMPLES.md](EXAMPLES.md) | a guide beside the private folders: `lift check --guide <folder>` |

`result.json` quotes the statements and the source lines of unnoticed errors, so the result
of a private example is private. The two kinds never go in one table.

Needs `lean` and the compiler of each language used. No Python. For Mathlib or another
library, put it on `LEAN_PATH`, for example with `lake env lift check …`.
Checked with Lean 4.29.1, 4.30.0 and 4.37.1 on Linux. Tests: `tests/check.sh`.
