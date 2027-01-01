/-
  LeanLift.Post — what a right answer is, once per function.

  `lift verify` evaluates these on the source's own answers, and the theorems that
  `lift prove` checks state them, so the test and the proof cannot mean different
  things. The engine carries this file's text (src/post.rs) and puts it in front of
  both. So it imports nothing, and a definition has the name of the function it is
  about: the arguments in order, then the result, all as `Nat`. Its first doc line
  is what the report prints.

  `abbrev`, so that a proof sees through the name and Lean can decide each case.
  Float examples keep their checks in src/compare.rs: Lean proves nothing about its
  built-in floats.
-/
namespace LeanLift.Post

/-- r·r ≤ n < (r+1)² -/
abbrev isqrt (n r : Nat) : Prop :=
  r * r ≤ n ∧ n < (r + 1) * (r + 1)

/-- lo·lo ≤ n < (lo+eps+1)² -/
abbrev bisect_sqrt (n eps lo : Nat) : Prop :=
  lo * lo ≤ n ∧ n < (lo + eps + 1) * (lo + eps + 1)

/-- q representable, |q−n| ≤ ulp/2

`n` has `log2 n + 1` binary digits. If `prec` digits after the first are enough,
nothing is rounded; otherwise `2 ^ (log2 n - prec)` is the spacing of the format. -/
abbrev quantize_rne (prec n q : Nat) : Prop :=
  if Nat.log2 n ≤ prec then q = n
  else
    q % 2 ^ (Nat.log2 n - prec) = 0 ∧
    2 * (q - n) ≤ 2 ^ (Nat.log2 n - prec) ∧ 2 * (n - q) ≤ 2 ^ (Nat.log2 n - prec)

end LeanLift.Post
