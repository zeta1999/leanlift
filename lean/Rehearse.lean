/-
  Rehearse.lean — a Lean that stays loaded, for `lift propose` (docs/PROPOSE.md).

      Rehearse <ctxModule>

  Importing the context takes most of an attempt when it brings Mathlib. This program
  imports it once. For each line `<number> <file>` on stdin it elaborates that file on top
  of the context, as `lean` would, writes what Lean says to `<file>.said` and prints
  `DONE <number> ok` or `DONE <number> errors`.

  It is not trusted. It runs a model's text, so nothing it says can accept a proof:
  a proof that passes here is still compiled by a new `lean` and judged by a new
  `ProofGate`. It can only refuse sooner.
-/
import Lean
open Lean

def rehearse (ctx : Environment) (file : String) : IO Bool := do
  let ictx := Parser.mkInputContext (← IO.FS.readFile file) file
  let (_, start, msgs) ← Parser.parseHeader ictx
  let s ← Elab.IO.processCommands ictx start (Elab.Command.mkState ctx msgs)
  let said ← s.commandState.messages.toList.mapM (·.toString)
  IO.FS.writeFile (file ++ ".said") (String.join said)
  return s.commandState.messages.hasErrors

unsafe def main (args : List String) : IO UInt32 := do
  let [ctx] := args | IO.eprintln "usage: Rehearse <ctxModule>"; return 2
  enableInitializersExecution
  initSearchPath (← findSysroot)
  -- 1024 is the trust level of `lean` itself.
  let env ← importModules #[{ module := `Init }, { module := ctx.toName }] {} (trustLevel := 1024) (loadExts := true)
  let env := env.setMainModule `Prop
  let (i, o) := (← IO.getStdin, ← IO.getStdout)
  repeat
    let line := (← i.getLine).trimAscii.toString
    if line.isEmpty then break
    let (n, file) := (line.takeWhile (· ≠ ' ') |>.toString, (line.dropWhile (· ≠ ' ') |>.drop 1).toString)
    let bad ← rehearse env file
    o.putStrLn s!"DONE {n} {if bad then "errors" else "ok"}"
    o.flush
  return 0
