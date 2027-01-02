/-
  ProofGate.lean — the trusted side of `lift propose` (docs/PROPOSE.md).

  A model writes a proof body; this program decides whether it counts. It runs in
  its own process and never elaborates the model's text, so nothing in that text
  can change the verdict. Three commands:

    parse  <ctxModule> <scope.lean> <body.txt>
        Before elaboration. The body must parse as ONE term, to the end of the
        input, so it cannot close the theorem and open another command. The
        syntax tree is then walked for tokens that are never allowed (`sorry`,
        `native_decide`, `run_tac`, …). Comments and strings are not tokens.

    parser <ctxModule> <scope.lean>
        `parse` for each body file named on stdin, with the context loaded once.

    verify <ctxModule> <ref.olean> <prop.olean> <theorem>
        After elaboration. `ref.olean` holds the theorem as the repository states
        it (body `sorry`), compiled without the model's text. The proposal is
        accepted only if the theorem has exactly that type, every constant it
        added re-checks in the kernel on top of the context alone, none of them
        is an axiom/opaque/unsafe/partial or an undeclared extra, and the axioms
        below it are within `propext, Classical.choice, Quot.sound`.

  Prints `GATE ok …` or `GATE reject <reason>`; exit code 0 / 1. Any other exit
  (a crash, a missing file) is an error of the harness, not a verdict.
  Core Lean only. Checked with Lean 4.29, 4.31 and 4.37.
-/
import Lean
import Lean.Replay

open Lean

namespace ProofGate

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Tokens and identifiers a proof body may not contain. `verify` already makes the
    unsound ones useless; they are refused here so the model hears why at once, and
    so that text which would run code or reach the network is never elaborated. -/
def bannedWords : List String :=
  [ -- gives up or trusts something other than the kernel
    "sorry", "sorryAx", "lcProof", "native_decide", "native", "bv_decide",
    "bv_decide?", "ofReduceBool", "ofReduceNat", "trustCompiler",
    -- runs code while elaborating
    "run_tac", "by_elab", "eval%", "include_str", "dbg_trace", "unsafe", "unsafeCast",
    "unsafeIO", "unsafeBaseIO", "unsafeEIO", "unsafePerformIO", "ptrAddrUnsafe",
    -- changes options (e.g. `debug.skipKernelTC`, unlimited heartbeats)
    "set_option",
    -- calls an outside program or service
    "polyrith", "hammer" ]

/-- Tactics that give up. Only the tactic is refused: in `unfold admit` the same word is
    an identifier, and real code has functions and parameters with these names. -/
def bannedTactics : List String := ["admit", "stop"]

/-- The word itself, or the last component of a dotted identifier (`Lean.ofReduceBool`). -/
def isBanned (s : String) : Bool :=
  bannedWords.contains s || bannedWords.contains ((s.splitOn ".").getLastD "")

partial def findBanned : Syntax → Option String
  | .atom _ v => let v := v.trimAscii.toString; if isBanned v || bannedTactics.contains v then some v else none
  | .ident _ _ n _ =>
    let s := n.eraseMacroScopes.toString (escape := false)
    if isBanned s then some s else none
  | .node _ _ args => args.findSome? findBanned
  | .missing => none

def reject (why : String) : IO UInt32 := do
  IO.println s!"GATE reject {why}"
  return 1

/-- Elaborate the trusted scope commands (`open`, `namespace`, …) on top of the
    context, so that scoped notation is active when the body is parsed. -/
def scopeEnv (ctx : Name) (scope : String) : IO Environment := do
  let env ← importModules #[{ module := ctx }] {} (loadExts := true)
  let ictx := Parser.mkInputContext scope "<scope>"
  let s ← Elab.IO.processCommands ictx {} (Elab.Command.mkState env)
  if s.commandState.messages.hasErrors then
    throw <| IO.userError "the scope commands did not elaborate"
  return s.commandState.env

def parseIn (env : Environment) (bodyFile : String) : IO UInt32 := do
  match Parser.runParserCategory env `term (← IO.FS.readFile bodyFile) "proof" with
  | .error e => reject s!"parse: the proof is not one complete term: {e}"
  | .ok stx =>
    match findBanned stx with
    | some w => reject s!"banned: `{w}` is not allowed in a proof"
    | none => IO.println "GATE ok"; return 0

def parse (ctx : Name) (scopeFile bodyFile : String) : IO UInt32 := do
  parseIn (← scopeEnv ctx (← IO.FS.readFile scopeFile)) bodyFile

/-- `parse` for every line `<number> <body file>` on stdin, loading the context once; `DONE
    <number>` ends each answer. Like `parse` it never
    elaborates a body, so one body cannot change what is said about the next. -/
def parser (ctx : Name) (scopeFile : String) : IO UInt32 := do
  let env ← scopeEnv ctx (← IO.FS.readFile scopeFile)
  let (i, o) := (← IO.getStdin, ← IO.getStdout)
  repeat
    let line := (← i.getLine).trimAscii.toString
    if line.isEmpty then break
    let (n, body) := (line.takeWhile (· ≠ ' ') |>.toString, (line.dropWhile (· ≠ ' ') |>.drop 1).toString)
    discard <| parseIn env body
    o.putStrLn s!"DONE {n}"
    o.flush
  return 0

abbrev ConstMap := Std.HashMap Name ConstantInfo

def constsOf (olean : String) : IO ConstMap := do
  let (data, _) ← readModuleData olean
  return data.constNames.zip data.constants |>.foldl (fun m (n, c) => m.insert n c) {}

/-- Names Lean itself makes while it elaborates one theorem: everything under the
    theorem's own name (`T.match_1`, `T._proof_2`), lemmas it derives for an existing
    constant (`f.eq_1`, `f.match_1.congr_eq_2`), private and internal names. Anything
    else in the proposal's module was declared on purpose. This keeps reports clean;
    soundness does not rest on it, since every extra is re-checked below. -/
partial def isAuxiliary (env : Environment) (thm n : Name) : Bool :=
  go n || n.isInternalDetail || isPrivateName n || isReservedName env n
where
  go (p : Name) : Bool := p == thm || env.contains p || (!p.isAnonymous && go p.getPrefix)

/-- Everything `root` rests on, by walking types and values from scratch. -/
partial def axiomsBelow (find? : Name → Option ConstantInfo) (root : Name) : List Name := Id.run do
  let mut todo := #[root]
  let mut seen : NameSet := {}
  let mut axs : List Name := []
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := find? n | axs := n :: axs; continue   -- unknown constant: never allowed
    if ci matches .axiomInfo _ then axs := n :: axs
    for d in ci.getUsedConstantsAsSet do
      unless seen.contains d do todo := todo.push d
  return axs

-- Lean 4.37 deprecates this `replay` for one on kernel environments; older toolchains
-- (Aeneas pins its own) only have this one.
set_option linter.deprecated false in
def verify (ctx : Name) (refFile propFile : String) (thm : Name) : IO UInt32 := do
  let env ← importModules #[{ module := ctx }] {}
  let ref ← constsOf refFile
  let prop ← constsOf propFile
  let some want := ref[thm]? | throw <| IO.userError s!"no `{thm}` in the reference"
  let some got := prop[thm]? | return ← reject s!"missing: the proposal does not define `{thm}`"
  unless got matches .thmInfo _ do return ← reject s!"kind: `{thm}` is not a theorem"
  unless got.levelParams == want.levelParams && got.type == want.type do
    return ← reject "statement: the theorem's statement changed"
  -- A helper that the statement itself mentions must be the same helper.
  for d in want.type.getUsedConstants do
    if let some r := ref[d]? then
      let same := match prop[d]? with
        | some p => p.type == r.type && p.value? == r.value?
        | none => false
      unless same do return ← reject s!"statement: `{d}`, used by the statement, changed"
  for (n, ci) in prop.toList do
    if env.contains n then return ← reject s!"redeclared: `{n}` already exists"
    if ci.isUnsafe || ci.isPartial then return ← reject s!"unsafe: `{n}` is unsafe or partial"
    match ci with
    | .axiomInfo _ => return ← reject s!"axiom: the proposal declares the axiom `{n}`"
    | .opaqueInfo _ => return ← reject s!"opaque: the proposal declares the opaque constant `{n}`"
    | _ => pure ()
    unless n == thm || isAuxiliary env thm n do
      return ← reject s!"extra: the proposal declares `{n}`"
  let env' ←
    try
      env.replay prop
    catch e => return ← reject s!"kernel: {e}"
  -- Look in the kernel's environment: on Lean 4.31 `env'.find?` does not see replayed constants.
  let axs := axiomsBelow (env'.toKernelEnv.find? ·) thm
  let bad := axs.filter (!allowedAxioms.contains ·)
  unless bad.isEmpty do return ← reject s!"axioms: rests on {bad}"
  IO.println s!"GATE ok axioms: {", ".intercalate (axs.map toString)}"
  return 0

end ProofGate

unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  match args with
  | ["parse", ctx, scope, body] => ProofGate.parse ctx.toName scope body
  | ["parser", ctx, scope] => ProofGate.parser ctx.toName scope
  | ["verify", ctx, ref, prop, thm] => ProofGate.verify ctx.toName ref prop thm.toName
  | _ => IO.eprintln "usage: ProofGate parse|parser|verify …"; return 2
