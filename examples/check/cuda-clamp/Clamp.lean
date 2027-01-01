/-
  A CUDA kernel with one thread for each element, and the launch around it: which
  threads exist, which element each one writes, and what it writes there.
-/
namespace Clamp

def blocks (n block : Int) : Int := (n + block - 1) / block

/-- The kernel, for thread `t` of block `b`: the element it writes and the value. -/
def thread (x : Int → Int) (n block bias top b t : Int) : Option (Int × Int) :=
  let i := b * block + t
  if i ≥ n then none
  else
    let v := x i + bias
    some (i, if v < top then v else top)

/-- Does this thread exist in the launch? -/
abbrev launched (n block b t : Int) : Prop := 0 ≤ b ∧ b < blocks n block ∧ 0 ≤ t ∧ t < block

/-- The input of the test. -/
def input (i : Int) : Int := 37 * i - 500

/-- Element `at` after the launch. The only thread that can write it is found by division. -/
def element (n block at_ bias top : Int) : Option Int :=
  let b := at_ / block
  if b < blocks n block then (thread input n block bias top b (at_ % block)).map (·.2) else none

def answer : List Int → String
  | [n, block, at_, bias, top] =>
    match element n block at_ bias top with
    | some v => toString v
    | none => "untouched"
  | _ => "?"

end Clamp
