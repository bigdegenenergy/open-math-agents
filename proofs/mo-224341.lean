import OMAStatements.S_mo_224341

open OMA.S_mo_224341

theorem OMA.solution : type_of% @OMA.S_mo_224341.main := by
  classical
  intro a b
  have hu : (Finset.univ : Finset (Bool × Bool)) =
      {(false, false), (false, true), (true, false), (true, true)} := by
    ext ⟨x, y⟩
    cases x <;> cases y <;> simp
  have hff : form a b (false, false) = 2 * b := by
    norm_num [form, sign] <;> ring
  have hft : form a b (false, true) = -(2 * b) := by
    norm_num [form, sign] <;> ring
  have htf : form a b (true, false) = -(2 * b) := by
    norm_num [form, sign] <;> ring
  have htt : form a b (true, true) = 2 * b := by
    norm_num [form, sign] <;> ring
  rcases lt_trichotomy b 0 with h | rfl | h
  · have hp : ¬ 0 ≤ 2 * b := by linarith
    have hn : 0 ≤ -(2 * b) := by linarith
    simp only [count, hu, Finset.filter_insert, Finset.filter_singleton,
      hff, hft, htf, htt, hp, hn, if_true, if_false] <;> simp
  · simp [count, hu, Finset.filter_insert, hff, hft, htf, htt]
  · have hp : 0 ≤ 2 * b := by linarith
    have hn : ¬ 0 ≤ -(2 * b) := by linarith
    simp only [count, hu, Finset.filter_insert, Finset.filter_singleton,
      hff, hft, htf, htt, hp, hn, if_true, if_false] <;> simp
