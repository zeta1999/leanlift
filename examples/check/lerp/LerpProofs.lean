import Lerp
import LeanLift.Claim
namespace Lerp

/-- Exactly, the point lies between the ends. -/
theorem between (a b t : Rat) (h : a ≤ b) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    a ≤ lerp a b t ∧ lerp a b t ≤ b := by
  have d : 0 ≤ b - a := by grind
  have l := Rat.mul_le_mul_of_nonneg_right h0 d
  have u := Rat.mul_le_mul_of_nonneg_right h1 d
  unfold lerp; constructor <;> grind

/-- Exactly, t = 1 gives b. With floats it need not: see `cases.txt`. -/
theorem reaches_the_end (a b : Rat) : lerp a b 1 = b := by unfold lerp; grind

theorem between_holds : not_vacuous% between := fun h => h 1 2 (1/2) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Lerp
