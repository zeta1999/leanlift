import Clamp
import LeanLift.Claim
namespace Clamp

theorem div_split {block b t : Int} (ht : 0 ≤ t) (ht' : t < block) :
    (b * block + t) / block = b ∧ (b * block + t) % block = t := by
  constructor
  · rw [Int.add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt ht ht']; omega
  · rw [Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt ht ht']

/-- **One writer**: two launched threads that write the same element are the same thread. -/
theorem one_writer (x : Int → Int) (n block bias top b t c u i v w : Int)
    (h : launched n block b t) (k : launched n block c u)
    (hw : thread x n block bias top b t = some (i, v)) (kw : thread x n block bias top c u = some (i, w)) :
    b = c ∧ t = u := by
  obtain ⟨_, _, h1, h2⟩ := h
  obtain ⟨_, _, k1, k2⟩ := k
  simp only [thread] at hw kw
  split at hw <;> simp at hw
  split at kw <;> simp at kw
  have e : b * block + t = c * block + u := by omega
  have p := div_split (b := b) h1 h2
  have q := div_split (b := c) k1 k2
  rw [e] at p
  exact ⟨by omega, by omega⟩

/-- **Nobody writes outside the buffer.** -/
theorem in_bounds (x : Int → Int) (n block bias top b t i v : Int)
    (h : launched n block b t) (hw : thread x n block bias top b t = some (i, v)) : 0 ≤ i ∧ i < n := by
  obtain ⟨h0, _, h1, h2⟩ := h
  simp only [thread] at hw
  split at hw <;> simp at hw
  have := Int.mul_nonneg h0 (show 0 ≤ block by omega)
  omega

/-- **Every element is written**: for each one below n there is a launched thread. -/
theorem all_written (x : Int → Int) (n block bias top i : Int) (hb : 0 < block) (h0 : 0 ≤ i) (h1 : i < n) :
    ∃ b t v, launched n block b t ∧ thread x n block bias top b t = some (i, v) := by
  have e : i / block * block + i % block = i := by rw [Int.mul_comm]; exact Int.mul_ediv_add_emod i block
  refine ⟨i / block, i % block, if x i + bias < top then x i + bias else top, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Int.ediv_nonneg h0 (by omega)
  · unfold blocks
    have : i / block + 1 ≤ (n + block - 1) / block := by
      rw [Int.le_ediv_iff_mul_le hb, Int.add_mul]
      have := Int.emod_nonneg i (show block ≠ 0 by omega)
      omega
    omega
  · exact Int.emod_nonneg i (by omega)
  · exact Int.emod_lt_of_pos i hb
  · simp only [thread, e]; rw [if_neg (by omega)]

theorem one_writer_holds : not_vacuous% one_writer := fun h =>
  h (fun i => i) 10 4 1 5 1 2 1 2 6 5 5 (by decide) (by decide) (by decide) (by decide)
theorem in_bounds_holds : not_vacuous% in_bounds := fun h => h (fun i => i) 10 4 1 5 1 2 6 5 (by decide) (by decide)
theorem all_written_holds : not_vacuous% all_written := fun h => h (fun i => i) 10 4 1 5 6 (by decide) (by decide) (by decide)

end Clamp
