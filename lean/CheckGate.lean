/-
  CheckGate.lean — the trusted side of `lift check` (docs/CHECK.md).

      CheckGate <answer> <module,module,…> <theorem[:example]>…

  The modules are the check's own files in order: its libraries, the model, the proofs.

  `lift check` tests a Lean definition, `answer`, against real code. This program
  decides which theorems count as proved about that same definition. It reads the
  compiled modules as data, puts every constant of theirs through the kernel again,
  and accepts a theorem only if

    - it is a theorem, and rests on propext, Classical.choice and Quot.sound at most
      (no `sorry`, no `native_decide`, no axiom of its own);
    - its statement mentions a definition that `answer` runs: a theorem about some
      other model says nothing about the code that was tested;
    - if it has hypotheses, an example theorem shows that they can all hold.

  What it prints about axioms it works out itself; nothing in the proof file is
  believed. One line per theorem, tab separated:

      theorem  ok|<why not>  definitions it speaks about  axioms  its own words  statement

  "Its own words" are the other definitions of the folder that the statement uses. A
  reader needs them to know what it says.

  First line: `floats yes|no`, whether `answer` computes with floats.
  Checked with Lean 4.29, 4.30 and 4.37.
-/
import Lean
import Lean.Replay
import LeanLift.Claim

open Lean

namespace CheckGate

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

abbrev Consts := Std.HashMap Name ConstantInfo

def constsOf (data : ModuleData) : Consts :=
  data.constNames.zip data.constants |>.foldl (fun m (n, c) => m.insert n c) {}

/-- Every constant reachable from `roots`, stepping only into those `into` allows. -/
partial def reach (find? : Name → Option ConstantInfo) (into : Name → Bool) (roots : Array Name) :
    NameSet := Id.run do
  let mut todo := roots
  let mut seen : NameSet := {}
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if into n then
      if let some ci := find? n then
        for d in ci.getUsedConstantsAsSet do
          unless seen.contains d do todo := todo.push d
  return seen

def oneLine (s : String) : String :=
  " ".intercalate ((s.split Char.isWhitespace).toList.map (·.toString) |>.filter (· ≠ ""))

structure World where
  kernel : Kernel.Environment -- the modules' constants, checked again
  shown : Environment         -- the same modules, with their notations, to print with
  mine : Consts               -- what the model and proof files define
  runs : NameSet              -- what `answer` runs

/-- How many of the theorem's arguments are hypotheses. -/
def hypotheses (w : World) (type : Expr) : IO Nat := do
  let m : MetaM Nat := Meta.forallTelescope type fun xs _ => return (← xs.filterM Meta.isProof).size
  let (n, _) ← (m.run' {}).toIO { fileName := "", fileMap := default } { env := w.shown }
  return n

def statement (w : World) (type : Expr) : IO String := do
  let (f, _) ← ((Meta.ppExpr type).run' {}).toIO { fileName := "", fileMap := default } { env := w.shown }
  return oneLine (f.pretty 100000)

/-- `none` if the theorem counts, otherwise why not. -/
def sound (w : World) (thm : Name) : Option String := Id.run do
  let some ci := w.mine[thm]? | return some "missing: no such theorem in the proofs, the model or the libraries"
  unless ci matches .thmInfo _ do return some "not a theorem"
  unless (w.kernel.find? thm).isSome do return some "the kernel did not accept it"
  let below := reach (w.kernel.find? ·) (fun _ => true) #[thm]
  for n in below do
    match w.kernel.find? n with
    | none => return some s!"rests on `{n}`, which the kernel has not seen"
    | some (.axiomInfo _) =>
      unless allowedAxioms.contains n do
        return some (if n == ``sorryAx then "unfinished: it rests on `sorry`" else s!"rests on the axiom `{n}`")
    | _ => pure ()
  return none

def judge (w : World) (thm : Name) (ex : Option Name) : IO String := do
  let row (verdict : String) (about axs words : List Name) (st : String) :=
    "\t".intercalate [thm.toString, verdict, ", ".intercalate (about.map toString),
      ", ".intercalate (axs.map toString), ", ".intercalate (words.map toString), st]
  if let some why := sound w thm then return row why [] [] [] ""
  let some ci := w.mine[thm]? | return row "missing" [] [] [] ""
  let st ← statement w ci.type
  let isDef n := match w.mine[n]? with | some (.defnInfo _) => true | _ => false
  let direct := ci.type.getUsedConstants
  let spoken := (direct.filter fun n => w.runs.contains n && isDef n).toList
  let spoken := if spoken.isEmpty then
      (reach (w.kernel.find? ·) w.mine.contains direct).toList.filter fun n => w.runs.contains n && isDef n
    else spoken
  let words := (direct.filter fun n => (isDef n || w.mine[n]? matches some (.inductInfo _)) && !spoken.contains n && !n.isInternalDetail).toList
  if spoken.isEmpty then
    return row "not about the tested code: its statement uses no definition that `answer` runs" [] [] words st
  let axs := (reach (w.kernel.find? ·) (fun _ => true) #[thm]).toList.filter allowedAxioms.contains
  let hyps ← hypotheses w ci.type
  match ex with
  | none =>
    if hyps > 0 then
      return row s!"no example: it has {hyps} hypotheses, and nothing shows that they can hold together" spoken axs words st
  | some e =>
    if let some why := sound w e then return row s!"its example `{e}` does not count: {why}" spoken axs words st
    unless (w.mine[e]?.map (·.type)) == some (LeanLift.notVacuous ci.type) do
      return row s!"its example `{e}` must state `not_vacuous% {thm}`" spoken axs words st
  return row "ok" spoken axs words st

set_option linter.deprecated false in
def main (answer : Name) (modules : List Name) (claims : List String) : IO UInt32 := do
  -- First, because Lean runs initializers only for the first import of a process.
  let shown ← importModules (modules.toArray.map fun m => { module := m }) {} (loadExts := true)
  let mut datas := #[]
  for m in modules do
    let (d, _) ← readModuleData (← findOLean m)
    datas := datas.push d
  let base := (datas.flatMap (·.imports)).filter fun i => !modules.contains i.module
  let mut env ← importModules base {}
  let mut mine : Consts := {}
  for d in datas do
    let cs := constsOf d
    match ← (env.replay cs).toBaseIO with
    | .ok e => env := e
    | .error e => IO.println s!"kernel\t{oneLine (toString e)}"; return 1
    mine := cs.fold (fun m n c => m.insert n c) mine
  let some a := mine[answer]? | IO.println s!"kernel\tthe model has no `{answer}`"; return 1
  if a.isUnsafe || a.isPartial then IO.println s!"kernel\t`{answer}` is partial or unsafe"; return 1
  -- The kernel's own table: on Lean 4.30 and 4.31 `env.find?` does not see replayed constants.
  let kernel := env.toKernelEnv
  let runs := reach (kernel.find? ·) mine.contains #[answer]
  let w : World := { kernel, shown, mine, runs }
  IO.println s!"floats\t{if runs.contains ``Float || runs.contains ``Float32 then "yes" else "no"}"
  for c in claims do
    match c.splitOn ":" with
    | [t] => IO.println (← judge w t.toName none)
    | [t, e] => IO.println (← judge w t.toName (some e.toName))
    | _ => IO.eprintln s!"bad claim {c}"; return 2
  return 0

end CheckGate

unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  initSearchPath (← findSysroot) ((← IO.getEnv "LEAN_PATH").map (System.SearchPath.parse ·) |>.getD {})
  match args with
  | answer :: modules :: claims => CheckGate.main answer.toName ((modules.splitOn ",").map String.toName) claims
  | _ => IO.eprintln "usage: CheckGate <answer> <module,module,…> <theorem[:example]>…"; return 2
