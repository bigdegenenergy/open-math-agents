import OMAReductions.R_mo_504693_R2

/- Reduction credit: @bigdegenenergy. -/

open OMA.S_mo_504693 (IsCototient)

private theorem even_preimage_bound (a : ℕ) : Nat.totient (2 * a) ≤ a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hz : a = 0
    · simp [hz]
    rcases Nat.even_or_odd a with he | ho
    · obtain ⟨b, hb⟩ := he
      have hab : a = 2 * b := by omega
      rw [Nat.totient_two_mul_of_even ⟨b, hb⟩, hab]
      have hbound := ih b (by omega)
      omega
    · rw [Nat.totient_two_mul_of_odd ho]
      exact Nat.totient_le a

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem no_preimage_in_range :
    ∀ j : Fin 271,
      let n := 532 + 2 * j.val
      n - Nat.totient n ≠ 532 ∧ n - Nat.totient n ≠ 534 ∧ n - Nat.totient n ≠ 536 := by
  decide

theorem OMA.solution : OMA.R_mo_504693_R2.H1 := by
  intro m hlo hhi hm hc
  obtain ⟨n, _, hn⟩ := hc
  have htot := Nat.totient_le n
  have hnlarge : 2 < n := by omega
  obtain ⟨a, ha⟩ := Nat.totient_even hnlarge
  obtain ⟨b, hb⟩ := hm
  have hdouble : n = 2 * (a + b) := by omega
  have hbound := even_preimage_bound (a + b)
  rw [← hdouble] at hbound
  let j : Fin 271 := ⟨a + b - 266, by omega⟩
  have hj : 532 + 2 * j.val = n := by
    change 532 + 2 * (a + b - 266) = n
    omega
  have h := no_preimage_in_range j
  dsimp only at h
  rw [hj, hn] at h
  obtain ⟨_, _, _⟩ := h
  omega
