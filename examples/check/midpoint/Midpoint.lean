/-
  The middle of two u32 numbers, as midpoint.hpp, .rs and .go compute it. Every `u32`
  operation wraps around, so an overflow in the code would be one here too.
-/
import LeanLift.Wire
open LeanLift
namespace Midpoint

def add (a b : Int) : Int := Wire.wrapU 32 (a + b)
def sub (a b : Int) : Int := Wire.wrapU 32 (a - b)

def midpoint (a b : Int) : Int :=
  let lo := if a > b then b else a
  let hi := if a > b then a else b
  add lo (sub hi lo / 2)

def answer : List Int → String
  | [a, b] => toString (midpoint a b)
  | _ => "?"

end Midpoint
