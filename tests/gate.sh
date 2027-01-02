#!/usr/bin/env bash
# tests/gate.sh: the compiled gates and the loaded Lean (src/gate.rs, src/loaded.rs) only
# change how long a check takes.
#   1. a repair loop gets the same message at every attempt as with new, interpreted processes;
#   2. a loaded Lean that lies accepts nothing;
#   3. a gate whose source changed is compiled again, and a damaged one is not used;
#   4. without a place to keep them, the gates are interpreted and say the same.
# Needs `lean`. tests/propose.sh and tests/check.sh compare the two gates on every cheat.
set -uo pipefail
cd "$(dirname "$0")/.."
command -v lean >/dev/null 2>&1 || { echo "  SKIP  gates (lean not on PATH)"; exit 0; }
cargo build --release --quiet || { echo "build failed"; exit 1; }
ROOT="$PWD"; LIFT="$ROOT/target/release/lift"; T="$(mktemp -d)"; trap 'rm -rf "$T"' EXIT; fails=0
pass(){ printf '  \033[32mPASS\033[0m  %s\n' "$1"; }
bad(){  printf '  \033[31mFAIL\033[0m  %s\n' "$1"; fails=$((fails+1)); }

# ── 1 ─────────────────────────────────────────────────────────────────────────
printf '#!/bin/sh\ncat >/dev/null\nn=$(( $(cat "$1/count" 2>/dev/null || echo 0) + 1 )); echo "$n" > "$1/count"; cat "$1/$n"\n' > "$T/model"; chmod +x "$T/model"
replies(){ mkdir -p "$1"; awk -v d="$1/" 'BEGIN{n=1;f=d n;print "```lean">f} /^%%$/{print "```">f;n++;f=d n;print "```lean">f;next} {print>f} END{print "```">f}'; }
loop(){ LEANLIFT_CMD="$T/model $T/$1" "$LIFT" propose --lane cmd --only fire-le --out "$T/out-$1" > "$T/$1.log" 2>&1; echo $? > "$T/$1.exit"; }
for w in new old; do replies "$T/$w" <<'L'
by
  simp only [fire]
%%
by
  exact foo
%%
fun h => h
%%
by
  intro h; cases h
%%
by
  simp only [fire]
  rw [Nat.add_comm]
%%
by sorry
%%
by
  unfold fire
  decide
%%
by
  simp only [fire]; omega
L
done
loop new; LEANLIFT_GATE=interpreted loop old
same=1
for i in 1 2 3 4 5 6 7 8; do
  for w in new old; do sed "s#/out-$w/#/out/#g" "$T/out-$w/goals/fire-le/r1-attempt$i.txt" > "$T/$w.$i" 2>/dev/null; done
  [ -s "$T/new.$i" ] && cmp -s "$T/new.$i" "$T/old.$i" || { same=0; echo "attempt $i"; diff "$T/new.$i" "$T/old.$i"; }
done
if [ $same = 1 ] && grep -q '"attempts":8' "$T/out-new/results.jsonl" && [ "$(cat "$T/new.exit")$(cat "$T/old.exit")" = 00 ]
then pass "8 attempts, the same message each time, loaded or not"; else bad "the loaded Lean says something else"; cat "$T/new.log"; fi

# ── 2 ─────────────────────────────────────────────────────────────────────────
# In place of the loaded Lean: a program that passes everything.
R="$(ls -td "$ROOT"/lean/.native/Rehearse-*/ | head -1)"
mv "${R}Rehearse" "$T/honest"
printf '#!/bin/sh\nwhile read -r n f; do echo "said $f" >> "%s/lies"; echo "DONE $n ok"; done\n' "$T" > "${R}Rehearse"; chmod +x "${R}Rehearse"
rm -f "$T/new/count"; mv "$T/out-new" "$T/out-first"; loop new
mv "$T/honest" "${R}Rehearse"
if [ -s "$T/lies" ] && cmp -s <(grep -o '"stages":.*' "$T/out-new/results.jsonl" | sed 's/"seconds.*//') <(grep -o '"stages":.*' "$T/out-old/results.jsonl" | sed 's/"seconds.*//')
then pass "a loaded Lean that passes everything: the same 7 refusals"; else bad "a lying loaded Lean changed a result"; cat "$T/new.log" "$T/out-new/results.jsonl"; fi

# ── 3 and 4, with `lift check`, which takes the gate's folder as an option ────
cp -r examples/check/midpoint "$T/mid"; cp -r lean "$T/lean"; rm -rf "$T/lean/.native"
proofs(){ "$LIFT" check --proofs --lean-path "$T/lean" "$T/mid" > "$T/c.log" 2>&1; }
said(){ # said NAME EXIT TEXT
  proofs; local r=$?
  if [ $r = "$2" ] && grep -qF "$3" "$T/c.log"; then pass "$1"; else bad "$1 (exit $r)"; cat "$T/c.log"; fi; }
said "a first check compiles the gate" 0 "compiling"
proofs && ! grep -q compiling "$T/c.log" && pass "a second one does not" || { bad "compiled twice"; cat "$T/c.log"; }
D="$(ls -d "$T"/lean/.native/CheckGate-*/)"
echo x >> "${D}key";                      said "a key that does not match: compiled again" 0 "compiling"
rm "${D}CheckGate";                       said "a program that is gone: compiled again" 0 "compiling"
sed -i.bak 's/^def allowedAxioms.*/def allowedAxioms : List Name := []/' "$T/lean/CheckGate.lean"
said "a stricter gate counts at once" 1 "REFUSED"
mv "$T/lean/CheckGate.lean.bak" "$T/lean/CheckGate.lean"
rm -rf "$T/lean/.native"; touch "$T/lean/.native"
said "no place to keep it: interpreted" 0 "is interpreted"
exit "$fails"
