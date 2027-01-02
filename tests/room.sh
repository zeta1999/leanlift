# Sourced by the tests that run things side by side; needs $LIFT.
# `room` waits until one more may start: at most $JOBS at once, which is what fits in the
# free memory at the start, and later only while there is still room. The largest thing
# the tests run is the interpreted gate, 2 GB. JOBS=1 sets the number by hand.
if [ -n "${JOBS:-}" ]; then BY_HAND=1; else BY_HAND=; JOBS="$("$LIFT" jobs 2200)"; fi
room(){ local n
  while n="$(jobs -rp | wc -l)"; [ "$n" -ge "$JOBS" ] ||
    { [ "$n" -gt 0 ] && [ -z "$BY_HAND" ] && ! "$LIFT" jobs 2200 --room; }
  do wait -n; done; }
