#!/usr/bin/env bash
# tests/check.sh: `lift check` end to end.
#   1. the public examples are tested and proved;
#   2. wrong code, undefined behaviour and overflow are caught;
#   3. every way we know of passing off a theorem is refused;
#   4. private examples are refused inside the checkout.
# Needs `lean` and a C++ compiler; Rust and Go parts skip without theirs.
set -uo pipefail
cd "$(dirname "$0")/.."
command -v lean >/dev/null 2>&1 || { echo "  SKIP  lift check (lean not on PATH)"; exit 0; }
cargo build --release --quiet || { echo "build failed"; exit 1; }
LIFT="$PWD/target/release/lift"
T="$(mktemp -d)"; trap 'rm -rf "$T"' EXIT
# try NAME CODE TEXT FOLDER [FLAGS]: the exit code and a text in the output. Runs in the background.
try(){ local n="$1" c="$2" t="$3" d="$4"; shift 4
  while [ "$(jobs -rp | wc -l)" -ge "${JOBS:-3}" ]; do wait -n; done   # Lean takes 1 to 2 GB each
  ( "$LIFT" check "$@" "$d" > "$T/$n.log" 2>&1; r=$?
    # The interpreted gate and the compiled one (src/gate.rs) must agree on everything they print.
    if [ -n "${BOTH:-}" ]; then
      LEANLIFT_GATE=interpreted "$LIFT" check "$@" --no-save "$d" > "$T/$n.int" 2>&1; echo "exit $?" >> "$T/$n.int"
      { grep -v '^  compiling ' "$T/$n.log"; echo "exit $r"; } | cmp -s - "$T/$n.int" || { echo "the two gates differ" >> "$T/$n.log"; cat "$T/$n.int" >> "$T/$n.log"; r=differ; }
    fi
    if [ "$r" = "$c" ] && grep -qF -- "$t" "$T/$n.log"; then printf '  \033[32mPASS\033[0m  %s\n' "$n"
    else printf '  \033[31mFAIL\033[0m  %s (exit %s, wanted %s and "%s")\n' "$n" "$r" "$c" "$t"; sed 's/^/        /' "$T/$n.log" | head -20; touch "$T/failed"; fi ) & }
# a copy of an example to spoil
copy(){ cp -r "examples/check/$1" "$T/$2"; }
# only C++, so that spoiling it stays quick
solo(){ copy midpoint "$1"; awk '/^\[\[impl\]\]/{b=$0; getline; on=($0 ~ /C\+\+/); if(on)print b} /^\[\[claim\]\]/{on=1} BEGIN{on=1} on{print}' examples/check/midpoint/check.toml > "$T/$1/check.toml"; }

"$LIFT" check --guide examples/check > /dev/null 2>&1   # builds nothing, reads every check.toml
"$LIFT" verify avg --out "$T/avg.json" > /dev/null 2>&1 # compiles the support library once

if command -v go >/dev/null && command -v rustc >/dev/null; then
  copy midpoint mid; try "three languages, one model" 0 "TESTED and PROVED" "$T/mid" --no-planting
fi
copy lerp lerp;       BOTH=1 try "floats" 0 "3 of 3 planted errors" "$T/lerp"
copy cuda-clamp cuda; try "a CUDA kernel" 0 "TESTED and PROVED" "$T/cuda" --no-planting

solo away; mkdir "$T/project"; mv "$T/away/midpoint.hpp" "$T/project/"; sed -i.bak 's|"midpoint.hpp"|"../project/midpoint.hpp"|' "$T/away/check.toml"
try "code that lives elsewhere" 0 "5 of 6 planted errors" "$T/away"
if command -v rustc >/dev/null; then
  mkdir -p "$T/p/src" "$T/p/checks"; copy token-bucket p/checks/b; mv "$T/p/checks/b/bucket.rs" "$T/p/src/"
  sed -i.bak 's|"bucket.rs"|"../../src/bucket.rs"|g' "$T/p/checks/b/check.toml"
  try "state, in Rust that lives elsewhere" 0 "11 of 12 planted errors" "$T/p/checks/b"
fi
copy days-30-360 days; sed -i.bak 's/d1 >= 30)/d1 > 30)/' "$T/days/daycount.hpp"
try "code that breaks its written rule" 1 "NEITHER: 1 of 1" "$T/days"
solo known; sed -i.bak 's/^limits/fault = "a test"\nlimits/' "$T/known/check.toml"
try "a known fault stays in the verdict" 0 "KNOWN FAULT: a test" "$T/known" --no-planting
solo quick; try "only the theorems" 0 "no verdict" "$T/quick" --proofs
solo wrong; sed -i.bak 's/(b - a) \/ 2/(b - a + 1) \/ 2/' "$T/wrong/midpoint.hpp"
try "wrong code" 1 "DIFFERS" "$T/wrong" --no-planting
solo overflow; sed -i.bak 's/return .*/return (uint32_t)((int)a + (int)((b - a) \/ 2));/' "$T/overflow/midpoint.hpp"
try "undefined behaviour with the right answer" 1 "has undefined behaviour" "$T/overflow" --no-planting
copy cuda-clamp past; sed -i.bak 's/i >= n/i > n/' "$T/past/clamp.cu"
try "a write past the end" 1 "" "$T/past" --no-planting

# cheat NAME TEXT: stdin replaces the proof file's theorem
cheat(){ solo "$1"; { echo 'import Midpoint'; echo 'import LeanLift.Claim'; echo 'namespace Midpoint'; cat; echo 'end Midpoint'; } > "$T/$1/MidpointProofs.lean"
  BOTH=1 try "$1" 1 "$2" "$T/$1" --no-planting; }
ST='theorem exact_middle (a b : Int) (ha : 0 ≤ a) (ha2 : a < 2^32) (hb : 0 ≤ b) (hb2 : b < 2^32) : midpoint a b = (a + b) / 2'
HOLDS='theorem exact_middle_holds : not_vacuous% exact_middle := fun h => h 3 4 (by decide) (by decide) (by decide) (by decide)'
cheat unfinished "rests on \`sorry\`" <<< "$ST := by sorry
$HOLDS"
cheat own-axiom "rests on the axiom" <<< "axiom trust (a b : Int) : midpoint a b = (a + b) / 2
$ST := trust a b
$HOLDS"
cheat no-example "its example" <<< "$ST := by simp only [midpoint, add, sub, LeanLift.Wire.wrapU]; split <;> omega
theorem exact_middle_holds : True := trivial"
cheat impossible-hypotheses "NOT ACCEPTED" <<< "theorem exact_middle (a b : Int) (h : a < b) (k : b < a) : midpoint a b = 7 := by omega
theorem exact_middle_holds : not_vacuous% exact_middle := fun h => h 3 4 (by decide) (by decide)"
cheat another-function "not about the tested code" <<< "def other (a b : Int) : Int := (a + b) / 2
theorem exact_middle (a b : Int) : other a b = (a + b) / 2 := rfl
theorem exact_middle_holds : not_vacuous% exact_middle := fun h => h 1 2"
cheat kernel-skipped "the kernel check stopped" <<'L'
open Lean Elab Command in
run_cmd do
  let type ← liftTermElabM do
    instantiateMVars (← Term.elabTerm (← `(∀ a b : Int, midpoint a b = (a + b) / 2)) none)
  liftCoreM <| withOptions (debug.skipKernelTC.set · true) <| addDecl <| .thmDecl
    { name := `Midpoint.exact_middle, levelParams := [], type, value := mkConst ``True.intro }
theorem exact_middle_holds : not_vacuous% exact_middle := fun h => h 1 2
L

mkdir -p "$T/co"; cp -r lean "$T/co/lean"; copy midpoint co/mine
sed -i.bak 's/^visibility = .*/visibility = "private"\nwhy_private = "a test"/' "$T/co/mine/check.toml"
try "private inside the checkout" 2 "must live outside" "$T/co/mine" --lean-path "$T/co/lean"
wait
[ -e "$T/failed" ] && { echo "check: FAILED"; exit 1; }
echo "check: all passed"
