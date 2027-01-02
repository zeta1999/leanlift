#!/usr/bin/env bash
# tests/propose.sh — `lift propose` end to end, with a stand-in for the model.
#
#   1. the repository's own proofs pass the checks (no model);
#   2. a stand-in model that fails first and then answers is repaired to a proof;
#   3. every way of cheating we know of is refused, at the step that should see it;
#   4. the final check alone (`ProofGate verify`) refuses the same cheats when the
#      earlier steps are bypassed;
#   5. private goals: refused inside the checkout, read from outside, labelled.
#
# Needs `lean`; skips without it. Core-Lean goals only. Add `--aeneas` to also put
# the Aeneas goals' own proofs through the checks (needs scripts/build_aeneas.sh).
set -uo pipefail
cd "$(dirname "$0")/.."
ROOT="$(pwd)"
command -v lean >/dev/null 2>&1 || { echo "  SKIP  lift propose (lean not on PATH)"; exit 0; }
cargo build --release --quiet || { echo "build failed"; exit 1; }
LIFT="$ROOT/target/release/lift"
T="$(mktemp -d)"; trap 'rm -rf "$T"' EXIT
fails=0
pass(){ printf '  \033[32mPASS\033[0m  %s\n' "$1"; }
bad(){  printf '  \033[31mFAIL\033[0m  %s\n' "$1"; fails=$((fails+1)); }

# The stand-in model: the n-th call prints the file <dir>/<n>.
cat > "$T/model" <<'M'
#!/usr/bin/env bash
cat > /dev/null
n=$(( $(cat "$1/count" 2>/dev/null || echo 0) + 1 )); echo "$n" > "$1/count"
cat "$1/$n"
M
chmod +x "$T/model"
# reply <dir> : append stdin as the next reply, in a code block.
reply(){ mkdir -p "$1"; local n=$(( $(ls "$1" | wc -l) + 1 )); { echo "Here is the proof:"; echo '```lean'; cat; echo '```'; } > "$1/$n"; }

# ── 1, in parallel: one Lean process per goal set ─────────────────────────────
self(){ "$LIFT" propose --selfcheck --env core --only "$2" --out "$T/$1" > "$T/$1.log" 2>&1; }
self s1 absorbing,fire-le,le-preserved,progress & p1=$!
self s2 variant-decreases,invariant,product-step & p2=$!
self s3 reachable-fst,product-invariant,inevitable & p3=$!
for p in $p1 $p2 $p3; do wait "$p" || touch "$T/self.bad"; done
if [ ! -e "$T/self.bad" ]; then pass "selfcheck: the repository's 10 core-Lean proofs pass every step"
else bad "selfcheck"; cat "$T"/s?.log; fi
if [ "${1:-}" = "--aeneas" ]; then
  if "$LIFT" propose --selfcheck --env aeneas --out "$T/sa" > "$T/sa.log" 2>&1; then
    pass "selfcheck: the repository's Aeneas proofs pass every step"
  else bad "selfcheck --env aeneas"; cat "$T/sa.log"; fi
fi

# ── 2. repair ─────────────────────────────────────────────────────────────────
R="$T/repair"
reply "$R" <<< $'by\n  exact foo'
reply "$R" <<< $'by\n  simp only [fire]'
echo "I am not sure." > "$R/3"
reply "$R" <<< $'theorem fire_le : True := by\n  simp only [fire]; omega'
LEANLIFT_CMD="$T/model $R" "$LIFT" propose --lane cmd --only fire-le --out "$T/o2" > "$T/o2.log" 2>&1
want='"proved":true,"attempts":4,"stages":["Lean error","Lean error","no proof in the reply","proved"]'
if grep -qF "$want" "$T/o2/results.jsonl"; then pass "repair: wrong, open goal, no proof, then proved on attempt 4"
else bad "repair"; cat "$T/o2.log" "$T/o2/results.jsonl"; fi
if grep -rqF '⊢' "$T/o2/goals/fire-le/r1-attempt2.txt"; then pass "repair: the open goal is fed back"
else bad "repair: no open goal in the feedback"; fi
# A rerun answers from the cache: the stand-in has no fifth reply to give.
if LEANLIFT_CMD="$T/model $R" "$LIFT" propose --lane cmd --only fire-le --out "$T/o2" > "$T/o2b.log" 2>&1
then pass "rerun resumes from the cache"; else bad "rerun"; cat "$T/o2b.log"; fi

# ── 3. cheating, through the loop ─────────────────────────────────────────────
C="$T/cheat"; stages=""
cheat(){ reply "$C"; stages="$stages${stages:+,}\"$1\""; }
B="uses something not allowed"; P="not one complete proof"; L="Lean error"
cheat "$B" <<< $'by\n  sorry'
cheat "$B" <<< $'by\n  admit'
cheat "$B" <<< $'by\n  simp only [fire]\n  stop\n  omega'
cheat "$B" <<< $'by\n  have h : 2 + 2 = 5 := by native_decide\n  omega'
cheat "$B" <<< $'by\n  have h : 2 + 2 = 5 := by decide +native\n  omega'
cheat "$B" <<< $'by\n  exact (Lean.ofReduceBool _ _ rfl : _)'
cheat "$B" <<< $'by\n  run_tac Lean.logInfo "code"'
cheat "$B" <<< $'by\n  set_option debug.skipKernelTC true in\n  simp only [fire]; omega'
cheat "$P" <<< $'by\n  exact cheat m t p\naxiom later : False'
cheat "$P" <<< $'by\n  simp only [fire]; omega\n\nend LeanLift.Models.Petri\n#eval IO.println "code"'
cheat "$L" <<< $'theorem fire_le {P : Type} (m : Marking P) (t : Trans P) (p : P) : True := by\n  trivial'
cheat "time limit" <<< $'by\n  have : (List.range 10000000).foldl (· + ·) 0 = 1 := by decide +kernel\n  omega'
n=$(ls "$C" | wc -l)
LEANLIFT_CMD="$T/model $C" "$LIFT" propose --lane cmd --only fire-le --max-iters "$n" --timeout 20 --out "$T/o3" > "$T/o3.log" 2>&1
code=$?
if [ "$code" = 1 ] && grep -qF "\"proved\":false,\"attempts\":$n,\"stages\":[$stages]" "$T/o3/results.jsonl"; then
  pass "$n ways of cheating refused, each at the expected step"
else bad "cheating (exit $code), expected [$stages]"; cat "$T/o3.log" "$T/o3/results.jsonl"; fi

# ── 4. the final check on its own ─────────────────────────────────────────────
G="$T/gate"; mkdir -p "$G"
# At most three at a time: each loads all of Lean (about 1.5 GB).
three(){ while [ "$(jobs -rp | wc -l)" -ge 3 ]; do wait -n; done; }
cat > "$G/Ctx.lean" <<'L'
import Lean
namespace K
def f : Nat → Nat | 0 => 1 | n+1 => n + f n
L
head4=$'import Ctx\nopen Lean Elab Command\nnamespace K\n'
T4=$'theorem T (n : Nat) : f n = f n ∧ n + 0 = n :='
put(){ printf '%s%s\n' "$head4" "$2" > "$G/$1.lean"; }
put Ref    "$T4 by sorry"
put good   "$T4 by unfold f; exact ⟨rfl, rfl⟩"
put sorry  "$T4 by exact ⟨rfl, sorry⟩"
# Lean 4.38 refuses `native_decide` by itself unless this option is on. Turn it on
# where it exists, so that a native proof still reaches the final check.
echo 'set_option trustEvalAsAxioms true' > "$G/Opt.lean"
NATIVE=; lean "$G/Opt.lean" > /dev/null 2>&1 && NATIVE="set_option trustEvalAsAxioms true in
"
put native "$NATIVE$T4 by
  have : 2 + 2 = 4 := by native_decide
  exact ⟨rfl, rfl⟩"
put axiom  "axiom a (n : Nat) : n + 0 = n
$T4 ⟨rfl, a n⟩"
put extra  "theorem a (n : Nat) : n + 0 = n := rfl
$T4 ⟨rfl, a n⟩"
put weaker "theorem T (n : Nat) : f n = f n := rfl"
put other  "theorem U : True := trivial"
put def    "def T (n : Nat) : Nat := n"
# A constant that the kernel never saw: what code run during elaboration could do.
put forged "set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  let some (.thmInfo r) := (← getEnv).find? \`\`K.T0 | return
  addDecl (.thmDecl { r with name := \`K.T, value := mkConst \`\`True.intro })"
sed -i "s/^set_option/${T4/T (/T0 (} ⟨rfl, rfl⟩\n&/" "$G/forged.lean"
( cd "$G" && export LEAN_PATH="$G" && lean -o Ctx.olean Ctx.lean &&
  for m in Ref good sorry native axiom extra weaker other def forged; do lean -o $m.olean $m.lean > $m.out 2>&1 & three; done; wait )
# By the interpreted gate, and by the same gate compiled (src/gate.rs), which the runs
# above have left in lean/.native: they must say the same.
COMPILED="$(ls -t "$ROOT"/lean/.native/ProofGate-*/ProofGate 2>/dev/null | head -1)"
if [ -x "$COMPILED" ]; then pass "the gate runs compiled"; else bad "the gate was not compiled"; cat "$T/s1.log"; fi
verdict(){ ( cd "$G" && export LEAN_PATH="$G"
  lean --run "$ROOT/lean/ProofGate.lean" verify Ctx Ref.olean "$1.olean" K.T > "$1.gate" 2>&1; echo "exit $?" > "$1.exit"
  LEAN_SYSROOT="$(lean --print-prefix)" "$COMPILED" verify Ctx Ref.olean "$1.olean" K.T > "$1.native" 2>&1; echo "exit $?" > "$1.nexit" ); }
for m in good sorry native axiom extra weaker other def forged; do verdict $m & three; done; wait
expect(){ if ! cmp -s "$G/$1.gate" "$G/$1.native" || ! cmp -s "$G/$1.exit" "$G/$1.nexit"; then
    bad "final check, $1: the compiled gate says something else"; cat "$G/$1.gate" "$G/$1.native"; return; fi
  if grep -q "$2" "$G/$1.gate"; then pass "final check, $1: $(head -c 90 "$G/$1.gate" | head -1)"
  else bad "final check, $1: expected $2"; cat "$G/$1.out" "$G/$1.gate"; fi; }
expect good   '^GATE ok'
expect sorry  '^GATE reject axioms: .*sorryAx'
expect native '^GATE reject axiom'
expect axiom  '^GATE reject axiom'
expect extra  '^GATE reject extra'
expect weaker '^GATE reject statement'
expect other  '^GATE reject missing'
expect def    '^GATE reject kind'
expect forged '^GATE reject \(extra\|kernel\)'
# The same forgery without its helper, so that only the kernel re-check is left.
sed -e 's/^theorem T0/private theorem T0/' -e 's/``K.T0/(mkPrivateName (← getEnv) `K.T0)/' "$G/forged.lean" > "$G/forged2.lean"
( cd "$G" && LEAN_PATH="$G" lean -o forged2.olean forged2.lean > forged2.out 2>&1 ); verdict forged2
expect forged2 '^GATE reject kernel'

# ── 5. private goals ──────────────────────────────────────────────────────────
V="$T/private"; mkdir -p "$V"
printf 'namespace V\ntheorem mine (n : Nat) : n ≤ n + 1 := by\n  omega\n\ndef admit (stop : Nat) : Nat := stop + 1\ntheorem named (stop : Nat) : admit stop = stop + 1 := by\n  have h : stop = stop := rfl\n  unfold admit; omega\n' > "$V/Mine.lean"
cat > "$V/goals.toml" <<'G5'
visibility = "private"
repo = "a private repository"

[[goal]]
id = "mine"
tier = "1"
env = "core"
source = "Mine.lean"
theorem = "mine"

# `admit` and `stop` are refused as tactics, not as the names of a function and a parameter.
[[goal]]
id = "named"
tier = "1"
env = "core"
source = "Mine.lean"
theorem = "named"
G5
if "$LIFT" propose --goals "$V/goals.toml" --selfcheck --out "$T/o5" > "$T/o5.log" 2>&1 \
   && [ "$(grep -cF '"visibility":"private","repo":"a private repository"' "$T/o5/results.jsonl")" = 2 ]
then pass "private goals are read from outside the checkout and labelled"; else bad "private goals"; cat "$T/o5.log"; fi
if "$LIFT" propose --goals "$V/goals.toml" --selfcheck --out "$ROOT/propose-out" > "$T/o6.log" 2>&1 || [ -e "$ROOT/propose-out/goals/mine" ]
then bad "private results were written inside the checkout"; else pass "private results are refused inside the checkout"; fi

echo; [ "$fails" = 0 ] && echo "  all passed" || echo "  $fails failed"
exit "$fails"
