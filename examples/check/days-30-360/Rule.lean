/-
  `days_30_360` by its rule, 30/360 US, steps 1 to 5 in that order. Written from
  the rule in daycount.hpp's comment and not from its code, so that it can disagree with it.
  Dates are whole numbers YYYYMMDD and never negative, so `/` is the division of C++.
-/
import LeanLift.Wire
namespace Accrual

def isLeap (y : Int) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)
def lastOfFebruary (y m d : Int) : Bool := m == 2 && d == (if isLeap y then 29 else 28)

/-- The start day after steps 2 and 4. -/
def ruleStartDay (y1 m1 d1 : Int) : Int :=
  if lastOfFebruary y1 m1 d1 then 30 else if d1 = 31 then 30 else d1

/-- The end day after steps 1 and 3. Step 3 looks at the start day after step 2, before step 4. -/
def ruleEndDay (y1 m1 d1 y2 m2 d2 : Int) : Int :=
  let febStart := lastOfFebruary y1 m1 d1
  let e := if febStart && lastOfFebruary y2 m2 d2 then 30 else d2   -- step 1
  let s := if febStart then 30 else d1                              -- step 2
  if e = 31 ∧ (s = 30 ∨ s = 31) then 30 else e                      -- step 3

def rule (s e : Int) : Int :=
  let y1 := s / 10000; let m1 := s / 100 % 100; let d1 := s % 100
  let y2 := e / 10000; let m2 := e / 100 % 100; let d2 := e % 100
  360 * (y2 - y1) + 30 * (m2 - m1) + (ruleEndDay y1 m1 d1 y2 m2 d2 - ruleStartDay y1 m1 d1)

def answer : List Int → String
  | [s, e] => toString (rule s e)
  | _ => "?"

end Accrual
