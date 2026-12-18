import OMAReductions.R_mo_501888_R2

/-! Credit: @bigdegenenergy. -/

open scoped BigOperators

private lemma deletedDigits_cast (m N n : ℕ) (a : ℕ → ℕ)
    (heq : 5 ^ N - 1 = n ^ 2 * ∑ i ∈ Finset.Icc 1 N, a i * 5 ^ (N - i)) :
    (5 : ZMod m) ^ N - 1 = (n : ZMod m) ^ 2 *
      ∑ i ∈ Finset.Icc 1 N, (a i : ZMod m) * 5 ^ (N - i) := by
  have hp : 1 ≤ (5 : ℕ) ^ N := Nat.succ_le_of_lt (by positivity)
  have hc := congrArg (fun x : ℕ => (x : ZMod m)) heq
  simpa only [Nat.cast_sub hp, Nat.cast_mul, Nat.cast_pow, Nat.cast_sum,
    Nat.cast_one, Nat.cast_ofNat] using hc

theorem OMA.solution : OMA.R_mo_501888_R2.H1 := by
  intro N n a hN _ ha hbad heq
  have h5 : (n : ZMod 5) ^ 2 * (a N : ZMod 5) = -1 := by
    have hs : (∑ i ∈ Finset.Icc 1 N, (a i : ZMod 5) * 5 ^ (N - i)) = a N := by
      rw [Finset.sum_eq_single N]
      · simp
      · intro i hi hne
        have hi' := (Finset.mem_Icc.mp hi).2
        have hexp : N - i ≠ 0 := by omega
        have hz : (5 : ZMod 5) = 0 := by decide
        rw [hz, zero_pow hexp, mul_zero]
      · intro hm
        exact (hm (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)).elim
    have h := deletedDigits_cast 5 N n a heq
    have hz : (5 : ZMod 5) = 0 := by decide
    rw [hs, hz, zero_pow (Nat.ne_of_gt hN), zero_sub] at h
    exact h.symm
  have hdN : a N = 4 := by
    rcases ha N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩) with h | h
    · rw [h, Nat.cast_zero, mul_zero] at h5
      exact ((by decide : (0 : ZMod 5) ≠ -1) h5).elim
    · exact h
  rw [hdN, Nat.cast_ofNat, ← ZMod.natCast_mod n 5] at h5
  rcases hbad with h | h | h | ⟨hn, hlen⟩
  · rw [h] at h5
    exact (by decide : ¬ ((↑(0 : ℕ) : ZMod 5) ^ 2 * 4 = -1)) h5
  · rw [h] at h5
    exact (by decide : ¬ ((↑(2 : ℕ) : ZMod 5) ^ 2 * 4 = -1)) h5
  · rw [h] at h5
    exact (by decide : ¬ ((↑(3 : ℕ) : ZMod 5) ^ 2 * 4 = -1)) h5
  · have hs : (4 : ℕ) ∣ ∑ i ∈ Finset.Icc 1 N, a i * 5 ^ (N - i) := by
      apply Finset.dvd_sum
      intro i hi
      rcases ha i hi with hd | hd <;> simp [hd]
    obtain ⟨k, hk⟩ := hs
    have hfac : n = 2 * (n / 2) := by omega
    have hdiv : (16 : ℕ) ∣ 5 ^ N - 1 := by
      refine ⟨(n / 2) ^ 2 * k, ?_⟩
      rw [heq, hk]
      conv_lhs => rw [hfac]
      ring
    obtain ⟨q, hq⟩ := hdiv
    have hc := congrArg (fun x : ℕ => (x : ZMod 16)) hq
    have hp : 1 ≤ (5 : ℕ) ^ N := Nat.succ_le_of_lt (by positivity)
    have hz : (16 : ZMod 16) = 0 := by decide
    have hpow : (5 : ZMod 16) ^ N = 1 := by
      apply sub_eq_zero.mp
      simpa only [Nat.cast_sub hp, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
        Nat.cast_mul, hz, zero_mul] using hc
    have hperiod : (5 : ZMod 16) ^ 4 = 1 := by decide
    have hrem : (5 : ZMod 16) ^ (N % 4) = 1 := by
      calc
        (5 : ZMod 16) ^ (N % 4) = (5 : ZMod 16) ^ (N % 4 + 4 * (N / 4)) := by
          rw [pow_add, pow_mul, hperiod, one_pow, mul_one]
        _ = 1 := by rwa [show N % 4 + 4 * (N / 4) = N by omega]
    have hlt : N % 4 < 4 := Nat.mod_lt _ (by decide)
    have hr : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · exact hlen hr
    · rw [hr] at hrem
      exact (by decide : (5 : ZMod 16) ^ 1 ≠ 1) hrem
    · rw [hr] at hrem
      exact (by decide : (5 : ZMod 16) ^ 2 ≠ 1) hrem
    · rw [hr] at hrem
      exact (by decide : (5 : ZMod 16) ^ 3 ≠ 1) hrem
