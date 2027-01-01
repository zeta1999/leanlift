import Rule
import LeanLift.Claim
namespace Accrual

def monthLength (y m : Int) : Int :=
  if m = 2 then (if isLeap y then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- A real calendar date, written YYYYMMDD. -/
def IsDate (n : Int) : Prop :=
  0 ≤ n ∧ 1 ≤ n / 100 % 100 ∧ n / 100 % 100 ≤ 12 ∧
  1 ≤ n % 100 ∧ n % 100 ≤ monthLength (n / 10000) (n / 100 % 100)

instance (n : Int) : Decidable (IsDate n) := by unfold IsDate; infer_instance

/-- A date against itself is 0 days. -/
theorem rule_same_day (s : Int) (_ : IsDate s) : rule s s = 0 := by
  simp only [rule, ruleEndDay, ruleStartDay, IsDate, monthLength, lastOfFebruary] at *
  grind

/-- The end day stays in 1..31, and within a month a later day never lowers it. -/
theorem ruleEndDay_range (y1 m1 d1 y m d : Int) (h : 1 ≤ d) (h' : d ≤ monthLength y m) :
    1 ≤ ruleEndDay y1 m1 d1 y m d ∧ ruleEndDay y1 m1 d1 y m d ≤ 31 := by
  simp only [ruleEndDay, monthLength] at *; grind

theorem ruleEndDay_mono (y1 m1 d1 y m d d' : Int) (h : d ≤ d') (h' : d' ≤ monthLength y m) :
    ruleEndDay y1 m1 d1 y m d ≤ ruleEndDay y1 m1 d1 y m d' := by
  simp only [ruleEndDay, lastOfFebruary, monthLength] at *; grind

/-- The start day stays in 1..30. -/
theorem ruleStartDay_range (y m d : Int) (h : 1 ≤ d) (h' : d ≤ monthLength y m) :
    1 ≤ ruleStartDay y m d ∧ ruleStartDay y m d ≤ 30 := by
  have : monthLength y m ≤ 31 := by unfold monthLength; split <;> (try split) <;> omega
  unfold ruleStartDay; split <;> (try split) <;> omega

/-- Within a month, the end day is not below the start day. -/
theorem same_month (y m d d' : Int) (h : d ≤ d') (h' : d' ≤ monthLength y m) :
    ruleStartDay y m d ≤ ruleEndDay y m d y m d' := by
  simp only [ruleStartDay, ruleEndDay, lastOfFebruary, monthLength] at *; grind

/-- Never negative when the start is not after the end. -/
theorem rule_not_negative (s e : Int) (hs : IsDate s) (he : IsDate e) (h : s ≤ e) :
    0 ≤ rule s e := by
  obtain ⟨_, _, _, s1, s2⟩ := hs
  obtain ⟨_, _, _, e1, e2⟩ := he
  have a := ruleStartDay_range _ _ _ s1 s2
  have b := ruleEndDay_range (s / 10000) (s / 100 % 100) (s % 100) _ _ _ e1 e2
  simp only [rule]
  by_cases c : s / 100 = e / 100
  · have y : e / 10000 = s / 10000 := by omega
    have m : e / 100 % 100 = s / 100 % 100 := by omega
    rw [y, m] at e2
    have k := same_month _ _ (s % 100) (e % 100) (by omega) e2
    rw [y, m]; omega
  · omega

/-- A later end never gives fewer days. -/
theorem rule_later_end (s e f : Int) (he : IsDate e) (hf : IsDate f)
    (h : e ≤ f) : rule s e ≤ rule s f := by
  obtain ⟨_, _, _, e1, e2⟩ := he
  obtain ⟨_, _, _, f1, f2⟩ := hf
  have a := ruleEndDay_range (s / 10000) (s / 100 % 100) (s % 100) _ _ _ e1 e2
  have b := ruleEndDay_range (s / 10000) (s / 100 % 100) (s % 100) _ _ _ f1 f2
  simp only [rule]
  by_cases c : e / 100 = f / 100
  · have y : e / 10000 = f / 10000 := by omega
    have m : e / 100 % 100 = f / 100 % 100 := by omega
    have k := ruleEndDay_mono (s / 10000) (s / 100 % 100) (s % 100) _ _ (e % 100) _ (by omega) f2
    rw [y, m]; omega
  · omega

theorem rule_same_day_holds : not_vacuous% rule_same_day := fun h => h 20240131 (by decide)
theorem rule_not_negative_holds : not_vacuous% rule_not_negative :=
  fun h => h 20240131 20240229 (by decide) (by decide) (by decide)
theorem rule_later_end_holds : not_vacuous% rule_later_end :=
  fun h => h 20240131 20240229 20240331 (by decide) (by decide) (by decide)

end Accrual
