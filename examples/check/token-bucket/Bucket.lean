/-
  The token bucket of bucket.rs. Each operation of the code is one here: the
  saturating ones stop at 0 and at the largest u64.
-/
namespace Bucket

def maxU64 : Int := 2 ^ 64 - 1
def satSub (a b : Int) : Int := max (a - b) 0
def satMul (a b : Int) : Int := min (a * b) maxU64
def satAdd (a b : Int) : Int := min (a + b) maxU64

structure State where
  capacity : Int
  refill : Int
  tokens : Int
  last : Int

def new (capacity refill : Int) : State := ⟨capacity, refill, capacity, 0⟩

/-- The first half of `take`: the refill. -/
def refilled (s : State) (now : Int) : State :=
  { s with
    tokens := min (satAdd s.tokens (satMul (satSub now s.last) s.refill)) s.capacity
    last := now }

def take (s : State) (now want : Int) : State × Bool :=
  let s := refilled s now
  if want ≤ s.tokens then ({ s with tokens := s.tokens - want }, true) else (s, false)

/-- Calls one after another, each a time and a wish: the answers, and the state at the end. -/
def run (s : State) : List (Int × Int) → List Bool × State
  | [] => ([], s)
  | (now, want) :: rest =>
    let (s, ok) := take s now want
    let (oks, s) := run s rest
    (ok :: oks, s)

/-- A new bucket and three calls. `show` is 0 for the calls granted (1 + 2 + 4), 1 for the
tokens left, as in driver.rs. -/
def answer : List Int → String
  | [capacity, refill, t1, w1, t2, w2, t3, w3, show_] =>
    let (oks, s) := run (new capacity refill) [(t1, w1), (t2, w2), (t3, w3)]
    if show_ = 1 then toString s.tokens
    else toString (oks.foldr (fun ok n => 2 * n + if ok then 1 else 0) 0)
  | _ => "?"

end Bucket
