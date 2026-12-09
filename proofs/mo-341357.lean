import OMAStatements.S_mo_341357

open OMA.S_mo_341357

theorem OMA.solution : type_of% @OMA.S_mo_341357.main := by
  have hfirst : ∀ c N : ℤ, 1 ≤ N → c ^ 2 ≤ 4 * N → N ∣ c → c ≠ 0 → N ≤ 4 := by
    intro c N hN hc hd hn
    obtain ⟨k, hk⟩ := hd
    have hk0 : k ≠ 0 := by
      intro h
      apply hn
      simp [hk, h]
    have hk2 : 1 ≤ k ^ 2 := by
      rcases (show k ≤ -1 ∨ 1 ≤ k by omega) with h | h
      · nlinarith [mul_nonneg (show 0 ≤ -k - 1 by omega) (show 0 ≤ -k + 1 by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ k - 1 by omega) (show 0 ≤ k + 1 by omega)]
    have hsq : N ^ 2 ≤ c ^ 2 := by
      rw [hk]
      have h := mul_le_mul_of_nonneg_left hk2 (sq_nonneg N)
      nlinarith only [h]
    by_contra hn4
    have h := mul_pos (show 0 < N by omega) (show 0 < N - 4 by omega)
    nlinarith
  refine ⟨hfirst, ?_, ?_⟩
  · intro p c hp hp2 hc hm hd
    have hp1 : 1 ≤ (p : ℤ) := by exact_mod_cast hp.pos
    have hp4 := hfirst c (p : ℤ) hp1 hc hd (by omega)
    have hp3 : p = 3 := by
      have h := hp.eq_two_or_odd.resolve_left hp2
      have hpmin := hp.two_le
      omega
    subst p
    norm_num at hc hd
    have hbound : -3 ≤ c ∧ c ≤ 3 := by
      apply abs_le_of_sq_le_sq' (b := (3 : ℤ)) <;> try norm_num
      by_contra h
      have h' : c ≤ -4 ∨ 4 ≤ c := by
        by_contra h'
        push_neg at h'
        have : -3 ≤ c ∧ c ≤ 3 := by omega
        exact h (sq_le_sq' this.1 this.2)
      rcases h' with h' | h'
      · nlinarith [mul_nonneg (show 0 ≤ -c - 4 by omega) (show 0 ≤ -c + 4 by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ c - 4 by omega) (show 0 ≤ c + 4 by omega)]
    obtain ⟨hl, hu⟩ := hbound
    interval_cases c <;> norm_num at *
  · intro p c hp hp2 hc hm hd
    have hp0 : 0 < (p : ℤ) := by exact_mod_cast hp.pos
    have hpodd := hp.eq_two_or_odd.resolve_left hp2
    obtain ⟨k, hk⟩ := hd
    have hb : -(2 * (p : ℤ)) ≤ c ∧ c ≤ 2 * (p : ℤ) :=
      abs_le_of_sq_le_sq' (by nlinarith only [hc]) (by positivity)
    have hl : -2 ≤ k := by
      by_contra h
      have ht := mul_lt_mul_of_pos_left (show k < -2 by omega) hp0
      rw [hk] at hb
      nlinarith
    have hu : k ≤ 2 := by
      by_contra h
      have ht := mul_lt_mul_of_pos_left (show 2 < k by omega) hp0
      rw [hk] at hb
      nlinarith
    interval_cases k <;> try simp at hk
    · right
      linarith
    · omega
    · omega
    · omega
    · left
      linarith
