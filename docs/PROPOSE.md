# `lift propose`: a model writes the proof, the kernel decides

`lift prove` checks proofs that are already in the repository. `lift propose` takes
the same theorems, removes the proof, and asks a model for a new one (SPEC §8,
`repair(candidate, ProofGoal)`; PLAN-proofs §I.2). It never changes a file in the
repository: accepted proofs go to the output folder.

```
lift propose --list                        # what each goal is, and whether it is public
lift propose --selfcheck                   # the repository's own proofs, no model
lift propose --lane lh --out /some/folder  # ask a model
```

Lanes are those of `lift verify` (`claude`, `gemma`, `ollama`, `qwen`, `lh`), plus
`cmd`: any program that reads a prompt on stdin (`LEANLIFT_CMD`). Every model starts
in an empty folder and Claude gets no tools, because either could otherwise read the
published proof. `LEANLIFT_CLAUDE_MODEL` and `LEANLIFT_LH_MODEL` pin the model.

Out of scope: `leanlift-iris/` and `examples/orderbook/` (PLAN-concurrency), where
the standing rule is that no LLM proposes proofs. They are not in any goal list.

## What is public and what is private

Goals are listed in `goals.toml` files. The label is for the whole file, it is
required, and the program acts on it.

| | public | private |
|---|---|---|
| label | `visibility = "public"` | `visibility = "private"` |
| where the file lives | `examples/propose/goals.toml` | a folder outside every copy of this repository, given with `--goals` |
| what it may point at | files in this repository | anything |
| where results may go | anywhere | outside every copy of this repository |
| if that is broken | a unit test fails | `lift` stops before it runs a goal |

`repo` is required as well and says where the goals come from. Both fields are
printed by `--list` and are on every line of `results.jsonl`. Results quote the goal
(prompt, context, proof), so results of private goals are private.

**In this repository (all public, from github.com/zeta1999/leanlift):**

| goals | theorems | source |
|---|---|---|
| `fire-le`, `le-preserved` | Petri-net token bounds | `lean/LeanLift/Models/Petri.lean` |
| `absorbing`, `progress`, `variant-decreases`, `inevitable` | the dock is always freed | `lean/LeanLift/Models/Ctmc.lean` |
| `invariant`, `product-step`, `reachable-fst`, `product-invariant` | state machines and products | `lean/LeanLift/Models/Fsm.lean` |
| `admit` | bounded buffer | `examples/models/BufferProofs.lean` |
| `fire-place`, `fire-place-bound` | the `u32` firing kernel | `examples/models/FireProofs.lean` |
| `rta-monotone`, `rta-spec` | response-time term | `examples/models/RtaProofs.lean` |
| `streamed-low`, `-high`, `-bounded`, `-monotone` | vesting ramp | `examples/streamed/StreamedProofs.lean` |
| `isqrt`, `bisect` | loops: square root, bisection | `examples/isqrt/`, `examples/bisect/` |

**To add a private set**, make a folder anywhere outside the checkout:

```toml
visibility = "private"
repo = "name of the private repository"   # stays in your files and results
# root = "."                              # paths below start here (default: this folder)

[[goal]]
id = "my-goal"            # unique across all files used together
tier = "2"                # 1 easiest … 4 hardest
env = "core"              # core: the source compiles with Lean alone
source = "MyFile.lean"    # the theorem, with a proof that --selfcheck can test
theorem = "my_theorem"
# twin_of = "invariant"   # the public goal this is a fresh variant of

[[goal]]
id = "my-kernel"
tier = "3"
env = "aeneas"            # the source is a proof fragment over an extracted def
source = "MyKernelProofs.lean"
theorem = "my_kernel_correct"
crate = "my-crate"        # the Rust crate and function to extract
entry = "my_kernel"
```

and keep a `README.md` beside it that says, for each goal, what it is and which
private repository it is from. Then
`lift propose --goals /that/folder/goals.toml --out /another/folder`. Add
`--goals examples/propose/goals.toml` to run the public set with it. A private goal's
statement and context are sent to whichever lane you pick: `gemma`, `ollama` and `lh`
with a local model stay on the machine, `claude` does not.

## What one attempt goes through

The model sees the definitions, the statements of earlier theorems with their proofs
removed, and the theorem. Comments are stripped, since they often name the invariant.
It answers with the text after `:=`.

1. **Extract.** The last code block. If the model restates the theorem, its statement
   is thrown away.
2. **Parse** (`lean/ProofGate.lean`, a process of its own). The text must be one term,
   to the last character. It therefore cannot end the theorem and open a new command.
   The syntax tree may not contain `sorry`, `native_decide`, `bv_decide`,
   `set_option`, `run_tac`, `by_elab` and a few more.
3. **Elaborate.** Lean compiles our statement with that proof, under a time limit.
4. **Verify** (`lean/ProofGate.lean` again). The compiled result is read as data and
   compared with the same statement compiled without the model's text:
   the theorem has exactly that type; nothing was declared beside it except lemmas
   Lean derives by itself; no axiom, opaque, unsafe or partial constant; every new
   constant is accepted again by the kernel, starting from the context alone; and the
   axioms below the theorem are within `propext`, `Classical.choice`, `Quot.sound`.

A failure at any step goes back to the model with Lean's message, line numbers
counted from its own first line, and the open goals. After `--max-iters` attempts
(8 by default) the goal stays open.

Step 4 decides soundness on its own. Step 2 gives an early, clear answer and keeps
text that runs code from being compiled, but its word list is not a sandbox: to
contain step 3, set `LEANLIFT_SANDBOX` to a command prefix, for example `unshare -rn`
(Linux, no network).

### What is kept to save time

- **The gate is compiled.** `lean --run ProofGate.lean` spends most of its time on the
  gate's own source. `src/gate.rs` has Lean compile that source once, to
  `lean/.native/`, and uses the program while the source and the toolchain are exactly
  the same. `LEANLIFT_GATE=interpreted` turns this off, and what follows with it.
- **The context stays loaded.** With a model, two programs hold the goal's context from
  one attempt to the next: `ProofGate parser` for step 2, which never elaborates a
  model's text, and `lean/Rehearse.lean` for step 3, in the sandbox if there is one.
  `Rehearse` runs the model's text and is not trusted. It can only refuse: a proof it
  lets through is compiled again by a new `lean`, and step 4 is always a new process.
- **Lake is asked once** for the environment of Aeneas's packages.

`tests/gate.sh` checks that none of this changes an answer.

`lean/.native/` is ignored by git, so a program changed there would not show in a diff as
a changed gate would. Whoever can write to the checkout can do either; to start clean,
delete the folder.

The parser and the kernel exist only in Lean, so `ProofGate.lean` is Lean. The rest
is Rust, in `src/propose.rs`. Nothing uses Python.

## Has the model seen the proof?

This repository is public, so a model may have been trained on it. Three signs:

- **Fresh variants.** A private, unpublished set has goals with `twin_of`: the same
  kind of theorem with other names and a changed statement. The summary prints each
  pair. Solving the published goal and not its variant points to memory.
- **Overlap.** `overlap` in `results.jsonl` is the share of the proof's 5-token runs
  that are also in the published proof. From 0.6 the summary lists the proof apart.
  Short proofs are not scored, since everyone writes the same ones.
- **First attempts.** A hard goal solved at attempt 1 with high overlap is recall.

A fresh set works only while it is unpublished. Do not add one to this repository.

## Reading the results

`<out>/results.jsonl` has a line per goal and repeat: label, repository, every stage,
axioms, overlap, seconds. `<out>/goals/<id>/` has the prompt, each attempt with Lean's
answer, and `r1-proved.lean`. Model replies are cached in `<out>/cache/r<n>/`, so a
rerun resumes; use a new `--out` for a new model version or changed settings. Exit
code: 0 all proved, 1 some open, 2 a goal could not be run.

Count goals, not runs: at temperature 0, repeats are near copies of each other.

Tests: `tests/propose.sh` (stand-in model, ten ways of cheating, forged results).
Checked with Lean 4.29.1, 4.31.0 and 4.37.1.
