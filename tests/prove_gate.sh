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
printf 'namespace k\ndef admit (n : Nat) : Nat := n\nend k\n' > "$2/K.lean"
A
chmod +x "$T/aen/charon/bin/charon" "$T/aen/bin/aeneas"
# Just the namespaces that `lift prove` opens. Like Aeneas, it imports Lean.
cat > "$T/aen/backends/lean/Aeneas.lean" <<'A'
import Lean
def Aeneas.Std.stub := 0
def Aeneas.Result.stub := 0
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
gate refused "native_decide"              'theorem big : 2 ^ 70 % 3 = 1 := by native_decide' '✗ kernel.big'
gate refused "#exit before the audit"     'theorem one_eq_two : 1 = 2 := by sorry
#exit'                                    'the proof file ends early'
gate refused "a theorem in a comment"     '/-
theorem one_eq_two : 1 = 2 := by sorry
-/'                                       'states no theorem'
gate refused "a false statement"          'theorem one_eq_two : 1 = 2 := rfl' 'did NOT close'

exit "$fails"
