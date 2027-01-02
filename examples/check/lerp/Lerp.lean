/-
  Linear interpolation. One definition, read with the program's floats for the test
  and with exact numbers for the proof.
-/
import LeanLift.Wire
open LeanLift
namespace Lerp

def lerp {α : Type} [Add α] [Sub α] [Mul α] (a b t : α) : α := a + t * (b - a)

def answer : List Int → String
  | [a, b, t] => Wire.ofF64 (lerp (Wire.f64 a) (Wire.f64 b) (Wire.f64 t))
  | _ => "?"

end Lerp
