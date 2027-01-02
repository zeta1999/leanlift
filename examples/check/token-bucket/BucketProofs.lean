import Bucket
import LeanLift.Claim
namespace Bucket

/-- A state the code can hold: u64 numbers, and no more tokens than the capacity. -/
structure Valid (s : State) : Prop where
  capacity : 0 ≤ s.capacity ∧ s.capacity ≤ maxU64
  refill : 0 ≤ s.refill ∧ s.refill ≤ maxU64
  last : 0 ≤ s.last ∧ s.last ≤ maxU64
  tokens : 0 ≤ s.tokens ∧ s.tokens ≤ s.capacity

abbrev U64 (x : Int) : Prop := 0 ≤ x ∧ x ≤ maxU64

/-- Time gone forward: 0 when the clock went back. -/
def forward (a b : Int) : Int := max (b - a) 0

theorem gain_nonneg {s : State} (h : Valid s) (now : Int) : 0 ≤ forward s.last now * s.refill :=
  Int.mul_nonneg (by simp only [forward]; omega) h.refill.1

/-- Saturation changes nothing: the level is the one of exact arithmetic. -/
theorem refill_exact (s : State) (now : Int) (h : Valid s) :
    (refilled s now).tokens = min (s.tokens + forward s.last now * s.refill) s.capacity := by
  have g := gain_nonneg h now
  have := h.capacity; have := h.tokens
  simp only [refilled, satAdd, satMul, satSub, forward] at *
  generalize max (now - s.last) 0 * s.refill = x at *
  omega

theorem all_or_nothing (s : State) (now want : Int) :
    (want ≤ (refilled s now).tokens →
      (take s now want).2 = true ∧ (take s now want).1.tokens = (refilled s now).tokens - want) ∧
    (¬ want ≤ (refilled s now).tokens →
      (take s now want).2 = false ∧ (take s now want).1.tokens = (refilled s now).tokens) := by
  constructor <;> intro h <;> simp [take, h]

theorem take_valid (s : State) (now want : Int) (h : Valid s) (hn : U64 now) (hw : U64 want) :
    Valid (take s now want).1 := by
  have e := refill_exact s now h
  have g := gain_nonneg h now
  have hc := h.capacity; have ht := h.tokens
  have hw := hw.1
  have a := all_or_nothing s now want
  have c : (take s now want).1.capacity = s.capacity ∧ (take s now want).1.refill = s.refill
      ∧ (take s now want).1.last = now := by
    simp only [take]; split <;> simp [refilled]
  refine ⟨c.1 ▸ hc, c.2.1 ▸ h.refill, by rw [c.2.2]; exact hn, ?_⟩
  rw [c.1]
  by_cases k : want ≤ (refilled s now).tokens
  · have := (a.1 k).2; omega
  · have := (a.2 k).2; omega

theorem new_valid (c r : Int) (hc : U64 c) (hr : U64 r) : Valid (new c r) :=
  ⟨hc, hr, (by decide : U64 0), ⟨hc.1, Int.le_refl _⟩⟩

/-- After any calls on a new bucket: between 0 and capacity. -/
theorem within_capacity (c r : Int) (calls : List (Int × Int)) (hc : U64 c) (hr : U64 r)
    (h : ∀ x ∈ calls, U64 x.1 ∧ U64 x.2) :
    0 ≤ (run (new c r) calls).2.tokens ∧ (run (new c r) calls).2.tokens ≤ c := by
  have gen : ∀ (calls : List (Int × Int)) (s : State), Valid s → (∀ x ∈ calls, U64 x.1 ∧ U64 x.2) →
      Valid (run s calls).2 ∧ (run s calls).2.capacity = s.capacity := by
    intro calls
    induction calls with
    | nil => intro s hs _; exact ⟨hs, rfl⟩
    | cons x rest ih =>
      intro s hs h
      have hx := h x (by simp)
      have k := ih (take s x.1 x.2).1 (take_valid s _ _ hs hx.1 hx.2) (fun y hy => h y (by simp [hy]))
      have c : (take s x.1 x.2).1.capacity = s.capacity := by
        simp only [take]; split <;> simp [refilled]
      exact ⟨k.1, k.2.trans c⟩
  have k := gen calls (new c r) (new_valid c r hc hr) h
  have t := k.1.tokens
  rw [k.2] at t
  exact t

/-- No time gone by, or a clock that went back: no new tokens, and time counts from `now`. -/
theorem backwards (s : State) (now : Int) (h : Valid s) (hb : now ≤ s.last) :
    (refilled s now).tokens = s.tokens ∧ (refilled s now).last = now := by
  have e := refill_exact s now h
  have z : forward s.last now = 0 := by simp only [forward]; omega
  have := h.tokens
  rw [z, Int.zero_mul] at e
  exact ⟨by omega, rfl⟩

/-- The tokens handed out by a list of calls, from its answers. -/
def granted : List (Int × Int) → List Bool → Int
  | (_, w) :: rest, ok :: oks => (if ok then w else 0) + granted rest oks
  | _, _ => 0

/-- The time gone forward over a list of calls, counted from `last`. -/
def elapsed (last : Int) : List (Int × Int) → Int
  | [] => 0
  | (now, _) :: rest => forward last now + elapsed now rest

theorem budget (calls : List (Int × Int)) : ∀ (s : State), Valid s → (∀ x ∈ calls, U64 x.1 ∧ U64 x.2) →
    granted calls (run s calls).1 ≤ s.tokens + elapsed s.last calls * s.refill := by
  induction calls with
  | nil => intro s hs _; have := hs.tokens; simp [granted, elapsed]; omega
  | cons x rest ih =>
    intro s hs h
    have hx := h x (by simp)
    have k := ih (take s x.1 x.2).1 (take_valid s _ _ hs hx.1 hx.2) (fun y hy => h y (by simp [hy]))
    have c : (take s x.1 x.2).1.refill = s.refill ∧ (take s x.1 x.2).1.last = x.1 := by
      simp only [take]; split <;> simp [refilled]
    have e := refill_exact s x.1 hs
    have a := all_or_nothing s x.1 x.2
    rw [c.1, c.2] at k
    simp only [run, granted, elapsed, Int.add_mul]
    by_cases q : x.2 ≤ (refilled s x.1).tokens
    · have := a.1 q; rw [this.1]; simp only [ite_true]; omega
    · have := a.2 q; rw [this.1]; simp only [Bool.false_eq_true, ite_false]; omega

/-- The promise of a rate limiter, for any stretch of calls from any state. -/
theorem rate_limit (s : State) (t w : Int) (rest : List (Int × Int)) (hs : Valid s)
    (h : ∀ x ∈ (t, w) :: rest, U64 x.1 ∧ U64 x.2) :
    granted ((t, w) :: rest) (run s ((t, w) :: rest)).1 ≤ s.capacity + elapsed t rest * s.refill := by
  have hx := h (t, w) (by simp)
  have k := budget rest (take s t w).1 (take_valid s _ _ hs hx.1 hx.2) (fun y hy => h y (by simp [hy]))
  have c : (take s t w).1.refill = s.refill ∧ (take s t w).1.last = t := by
    simp only [take]; split <;> simp [refilled]
  have e := refill_exact s t hs
  have a := all_or_nothing s t w
  rw [c.1, c.2] at k
  simp only [run, granted]
  by_cases q : w ≤ (refilled s t).tokens
  · have := a.1 q; rw [this.1]; simp only [ite_true]; omega
  · have := a.2 q; rw [this.1]; simp only [Bool.false_eq_true, ite_false]; omega

/-- With a clock that never goes back, `elapsed` is the last time less the first. -/
theorem elapsed_steady (rest : List (Int × Int)) : ∀ (t : Int),
    List.Pairwise (fun a b => a ≤ b) (t :: rest.map (·.1)) →
    elapsed t rest = (rest.map (·.1)).getLastD t - t := by
  induction rest with
  | nil => intro t _; simp [elapsed]
  | cons x rest ih =>
    intro t h
    have h' := List.pairwise_cons.1 h
    have k := ih x.1 h'.2
    have m := h'.1 x.1 (by simp)
    simp only [elapsed, forward, List.map_cons, List.getLastD_cons, k]
    omega

theorem rate_limit_steady (s : State) (t w : Int) (rest : List (Int × Int)) (hs : Valid s)
    (h : ∀ x ∈ (t, w) :: rest, U64 x.1 ∧ U64 x.2)
    (steady : List.Pairwise (fun a b => a ≤ b) (t :: rest.map (·.1))) :
    granted ((t, w) :: rest) (run s ((t, w) :: rest)).1
      ≤ s.capacity + ((rest.map (·.1)).getLastD t - t) * s.refill := by
  rw [← elapsed_steady rest t steady]
  exact rate_limit s t w rest hs h

/-- It does not matter which time a new bucket starts with. -/
theorem any_start (c r last now want : Int) (hc : U64 c) (hr : U64 r) (hl : U64 last) :
    take { new c r with last := last } now want = take (new c r) now want := by
  have a := refill_exact { new c r with last := last } now ⟨hc, hr, hl, ⟨hc.1, Int.le_refl _⟩⟩
  have b := refill_exact (new c r) now (new_valid c r hc hr)
  have ga := gain_nonneg (s := { new c r with last := last }) ⟨hc, hr, hl, ⟨hc.1, Int.le_refl _⟩⟩ now
  have gb := gain_nonneg (new_valid c r hc hr) now
  have e : (refilled { new c r with last := last } now).tokens = (refilled (new c r) now).tokens := by
    simp only [new] at *; omega
  have : refilled { new c r with last := last } now = refilled (new c r) now := by
    simp only [refilled, new] at *; simp [e]
  simp only [take, this]

-- One example for each, so that no theorem is about nothing.
def ex : State := ⟨10, 3, 4, 100⟩
theorem ex_valid : Valid ex := by constructor <;> decide

theorem refill_exact_holds : not_vacuous% refill_exact := fun h => h ex 101 ex_valid
theorem backwards_holds : not_vacuous% backwards := fun h => h ex 50 ex_valid (by decide)
theorem within_capacity_holds : not_vacuous% within_capacity :=
  fun h => h 10 3 [(100, 10), (50, 1)] (by decide) (by decide) (by decide)
theorem rate_limit_holds : not_vacuous% rate_limit :=
  fun h => h ex 101 5 [(50, 1), (102, 9)] ex_valid (by decide)
theorem rate_limit_steady_holds : not_vacuous% rate_limit_steady :=
  fun h => h ex 101 5 [(102, 1), (110, 9)] ex_valid (by decide) (by simp)
theorem any_start_holds : not_vacuous% any_start :=
  fun h => h 10 3 77 100 5 (by decide) (by decide) (by decide)

end Bucket
