#!/usr/bin/env bash
# tests/prove_gate.sh — what `lift prove` must refuse to call L3.
#
# The gate is under test, not the extraction: Charon and Aeneas are stand-ins that
# hand over `admit n = n`, so this needs only `lean` and `lake` and takes seconds.
# The real proofs run in tests/run.sh once Aeneas is built.
set -uo pipefail
cd "$(dirname "$0")/.."
command -v lake >/dev/null 2>&1 && command -v lean >/dev/null 2>&1 \
  || { printf '  \033[33mSKIP\033[0m  lift prove gate (lean not on PATH)\n'; exit 0; }
LIFT="$(pwd)/target/release/lift"
[ -x "$LIFT" ] || cargo build --release --quiet || exit 1
T="$(mktemp -d)"; trap 'rm -rf "$T"' EXIT
fails=0

mkdir -p "$T/aen/bin" "$T/aen/charon/bin" "$T/aen/backends/lean" "$T/ex/examples/models" "$T/ex/examples/rust-kernels" "$T/tmp"
printf '#!/bin/sh\ntouch stub.llbc\n' > "$T/aen/charon/bin/charon"
cat > "$T/aen/bin/aeneas" <<'A'
#!/bin/sh
while [ "$1" != "-dest" ]; do shift; done
cat "$(dirname "$0")/../K.lean" > "$2/K.lean"
A
cat > "$T/aen/K.lean" <<'A'
namespace k
def admit (n : Nat) : Nat := n

-- Square roots as a plain recursion, in place of the extracted loops.
def isqrt (n : Std.U32) : Result Std.U32 := ok ⟨isqrt.go n.val n.val⟩
where go (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (k + 1) * (k + 1) ≤ n then k + 1 else go n k

def bisect_sqrt (n eps : Std.U32) : Result Std.U32 := ok ⟨bisect_sqrt.go n.val n.val⟩
where go (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (k + 1) * (k + 1) ≤ n then k + 1 else go n k
end k
A
chmod +x "$T/aen/charon/bin/charon" "$T/aen/bin/aeneas"
# Just the namespaces that `lift prove` opens, and what the statements of the square
# roots need: Aeneas's own `⦃ r => … ⦄` on a stand-in integer. Like Aeneas, it
# imports Lean and makes `name` a keyword, so the audit cannot use it as a variable.
cat > "$T/aen/backends/lean/Aeneas.lean" <<'A'
import Lean
namespace Aeneas
structure Std.U32 where val : Nat
inductive Result (α : Type) where | ok (a : α) | fail
def Std.WP.spec (x : Result α) (p : α → Prop) : Prop := match x with | .ok a => p a | .fail => False
scoped syntax:54 term:55 " ⦃ " term " => " term " ⦄" : term
macro_rules | `($e ⦃ $x => $p ⦄) => `(_root_.Aeneas.Std.WP.spec $e (fun $x => $p))
syntax (name := standInAttr) "stand_in_spec" "(" "name" " := " ident ")" : attr
end Aeneas
def Aeneas.ControlFlow.stub := 0
def Aeneas.Error.stub := 0
A
printf 'name = "Aeneas"\n[[lean_lib]]\nname = "Aeneas"\n' > "$T/aen/backends/lean/lakefile.toml"
(cd "$T/aen/backends/lean" && lake build Aeneas >"$T/lake.out" 2>&1) || { cat "$T/lake.out"; exit 1; }

# gate <proved|refused> <label> <proof fragment> [text the output must have]
gate() {
  printf '%s\n' "$3" > "$T/ex/examples/models/BufferProofs.lean"
  (cd "$T/ex" && LEANLIFT_AENEAS="$T/aen" TMPDIR="$T/tmp" "$LIFT" prove link-buffer --out p.json) >"$T/out" 2>&1
  local rc=$? got=refused
  [ $rc -eq 0 ] && grep -q 'L3 proved' "$T/out" && grep -q '"level": "L3_proved"' "$T/ex/p.json" && got=proved
  [ $rc -ne 0 ] && grep -q 'L3 proved' "$T/out" && got="both (exit $rc, L3 printed)"
  if [ "$got" = "$1" ] && grep -qF -- "${4:-}" "$T/out"; then
    printf '  \033[32mPASS\033[0m  prove gate: %s %s\n' "$2" "$1"
  else
    printf '  \033[31mFAIL\033[0m  prove gate: %s: want %s, got %s\n' "$2" "$1" "$got"; cat "$T/out"; fails=$((fails+1))
  fi
  rm -f "$T/ex/p.json"
}

gate proved  "honest proof"               'theorem admit_id (n : Nat) : admit n = n := rfl
#print axioms admit_id' '✓ admit_id'
gate proved  "honest proof, no print"     'theorem admit_id (n : Nat) : admit n = n := rfl' '✓ admit_id'
gate proved  "the three standard axioms"  'theorem em_admit (n : Nat) (p : Prop) : admit n = n ∧ (p ∨ ¬p) := ⟨rfl, Classical.em p⟩' 'propext'
gate refused "sorry, printed"             'theorem one_eq_two : 1 = 2 := by sorry
#print axioms one_eq_two' '✗ kernel.one_eq_two: sorryAx'
gate refused "sorry, not printed"         'theorem one_eq_two : 1 = 2 := by sorry' '✗ kernel.one_eq_two: sorryAx'
gate refused "sorry in a private helper"  'private theorem h : 1 = 2 := by sorry
theorem one_eq_two : 1 = 2 := h'          '✗ kernel.one_eq_two: sorryAx'
gate refused "sorry beside a good print"  'theorem admit_id (n : Nat) : admit n = n := rfl
theorem one_eq_two : 1 = 2 := by sorry
#print axioms admit_id'                   '✗ kernel.one_eq_two: sorryAx'
gate refused "an axiom of its own"        'axiom bad : False
theorem one_eq_two : 1 = 2 := bad.elim
#print axioms one_eq_two'                 '✗ kernel.one_eq_two: kernel.bad'
# By the audit, or from Lean 4.38 on by Lean itself.
gate refused "native_decide"              'theorem big : 2 ^ 70 % 3 = 1 := by native_decide'
gate refused "#exit before the audit"     'theorem one_eq_two : 1 = 2 := by sorry
#exit'                                    'the proof file ends early'
gate refused "a theorem in a comment"     '/-
theorem one_eq_two : 1 = 2 := by sorry
-/'                                       'states no theorem'
gate refused "a false statement"          'theorem one_eq_two : 1 = 2 := rfl' 'did NOT close'

# The theorems that state a definition of lean/LeanLift/Post.lean: the statement and
# its `show` line come from the real proof file, the proof after it is for the
# stand-in. So this checks that the name is found in the engine's file, that `show`
# says the same, and that a wrong statement fails. The real proofs need Aeneas.
shared() { # shared <proved|refused> <label> <example> <frag path> <sed edit> [text]
  mkdir -p "$T/ex/$(dirname "$4")"
  { cat <<'L'
theorem go_spec (go : Nat → Nat → Nat) (h0 : ∀ n, go n 0 = 0)
    (hs : ∀ n k, go n (k + 1) = if (k + 1) * (k + 1) ≤ n then k + 1 else go n k) (n : Nat) :
    ∀ k, n < (k + 1) * (k + 1) → go n k * go n k ≤ n ∧ n < (go n k + 1) * (go n k + 1)
  | 0, h => by rw [h0]; exact ⟨Nat.zero_le _, h⟩
  | k + 1, h => by
    rw [hs]; split
    · exact ⟨‹_›, h⟩
    · exact go_spec go h0 hs n k (Nat.lt_of_not_le ‹_›)
theorem below (n : Nat) : n < (n + 1) * (n + 1) :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
L
    sed -n '/^theorem /,/^  unfold /p' "$4" | sed '$d' | sed "$5"
    case $3 in
      *isqrt)  echo '  exact go_spec isqrt.go (fun _ => rfl) (fun _ _ => rfl) n.val n.val (below _)' ;;
      *bisect) cat <<'L'
  have h := go_spec bisect_sqrt.go (fun _ => rfl) (fun _ _ => rfl) n.val n.val (below _)
  have e := Nat.succ_le_succ (Nat.le_add_right (bisect_sqrt.go n.val n.val) eps.val)
  exact ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.mul_le_mul e e)⟩
L
    esac; } > "$T/ex/$4"
  (cd "$T/ex" && LEANLIFT_AENEAS="$T/aen" TMPDIR="$T/tmp" "$LIFT" prove "$3" --out p.json) >"$T/out" 2>&1
  local rc=$? got=refused
  [ $rc -eq 0 ] && grep -q '"level": "L3_proved"' "$T/ex/p.json" && got=proved
  if [ "$got" = "$1" ] && grep -qF -- "${6:-}" "$T/out"; then
    printf '  \033[32mPASS\033[0m  prove gate: %s %s\n' "$2" "$1"
  else
    printf '  \033[31mFAIL\033[0m  prove gate: %s: want %s, got %s\n' "$2" "$1" "$got"; cat "$T/out" "$T/tmp/leanlift-work/proof.err"; fails=$((fails+1))
  fi
  rm -f "$T/ex/p.json"
}
IS=examples/isqrt/IsqrtProofs.lean BI=examples/bisect/BisectProofs.lean
shared proved  "the isqrt statement, shared with verify"   rust-isqrt  $IS '' '✓ isqrt_correct'
shared proved  "the bisect statement, shared with verify"  rust-bisect $BI '' '✓ bisect_correct'
shared refused "a show that says something else"           rust-isqrt  $IS 's/< (r.val + 1) \* (r.val + 1)/< r.val * (r.val + 1)/' 'did NOT close'
shared refused "a definition that does not exist"          rust-isqrt  $IS 's/Post.isqrt/Post.isqrtt/' 'did NOT close'

exit "$fails"
