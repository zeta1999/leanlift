/-
  LeanLift.Wire — how a `lift check` model reads its inputs and writes its answer
  (docs/CHECK.md). Every argument arrives as a whole number: integers and dates as
  themselves, `true` as 1, a float as its IEEE-754 bit pattern. The answer is one
  word. No imports, so a model that uses it stays quick to load.
-/
namespace LeanLift.Wire

def f64 (bits : Int) : Float := Float.ofBits bits.toNat.toUInt64
def f32 (bits : Int) : Float32 := Float32.ofBits bits.toNat.toUInt32
def bool (n : Int) : Bool := n != 0

/-- A float's answer: its bit pattern, and `nan` for every NaN. `-0.0` is not `0.0`. -/
def ofF64 (x : Float) : String := if x.isNaN then "nan" else toString x.toBits
def ofF32 (x : Float32) : String := if x.isNaN then "nan" else toString x.toBits
def ofBool (b : Bool) : String := if b then "1" else "0"

/-- Two's complement: the value an `n`-bit register holds after wrapping around. -/
def wrapU (n : Nat) (x : Int) : Int := x % 2 ^ n
def wrapS (n : Nat) (x : Int) : Int := (x + 2 ^ (n - 1)) % 2 ^ n - 2 ^ (n - 1)

/-- `n`-bit unsigned arithmetic that stops at its limits (Rust's `saturating_*`). -/
def satU (n : Nat) (x : Int) : Int := max 0 (min (2 ^ n - 1) x)

/-! Dates written YYYYMMDD, the argument type `ymd`. -/

def leap (y : Int) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

def monthLength (y m : Int) : Int :=
  if m = 2 then (if leap y then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- A day that exists. An `abbrev`, so that `decide` settles it for a given date. -/
abbrev IsDate (ymd : Int) : Prop :=
  1 ≤ ymd / 100 % 100 ∧ ymd / 100 % 100 ≤ 12 ∧
  1 ≤ ymd % 100 ∧ ymd % 100 ≤ monthLength (ymd / 10000) (ymd / 100 % 100)

end LeanLift.Wire
