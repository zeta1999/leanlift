/-
  LeanLift.Claim — `not_vacuous% thm` (docs/CHECK.md).

  A theorem whose hypotheses can never all hold is true and says nothing.
  `not_vacuous% thm` is the proposition that they can: there is no proof of `False`
  from them. It is the theorem's own statement with the conclusion replaced, so it
  cannot drift away from the theorem. Prove it by giving one example:

      theorem step_mono_holds : not_vacuous% step_mono := fun h => h 3 5 (by decide)
-/
import Lean.Elab.Command
open Lean Elab

namespace LeanLift

partial def hypothesesOnly : Expr → Expr
  | .forallE n t b i => .forallE n t (hypothesesOnly b) i
  | .mdata _ e => hypothesesOnly e
  | _ => mkConst ``False

def notVacuous (thmType : Expr) : Expr := mkNot (hypothesesOnly thmType)

elab "not_vacuous% " n:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo n
  return notVacuous (← getConstInfo c).type

end LeanLift
