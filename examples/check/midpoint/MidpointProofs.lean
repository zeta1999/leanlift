import Midpoint
import LeanLift.Claim
namespace Midpoint

/-- No overflow: the answer is the true middle, rounded down. -/
theorem exact_middle (a b : Int) (ha : 0 ≤ a) (ha' : a < 2^32) (hb : 0 ≤ b) (hb' : b < 2^32) :
    midpoint a b = (a + b) / 2 := by
  simp only [midpoint, add, sub, LeanLift.Wire.wrapU]
  split <;> omega

theorem exact_middle_holds : not_vacuous% exact_middle :=
  fun h => h 3 4294967295 (by decide) (by decide) (by decide) (by decide)

end Midpoint
