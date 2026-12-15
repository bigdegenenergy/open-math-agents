import OMAReductions.R_mo_484996_R1

/-!
Credit: @bigdegenenergy

At a sufficiently late block boundary `t = k * n`, all factorial exponents
strictly below `t` are at least `k` away from it. The only possible nonzero
contribution modulo `3^k` comes from a factorial exponent equal to `t`.
-/

open OMA.S_mo_484996 (digit)
open LiouvilleNumber

private theorem ternaryBlock (k n : ℕ) (hk : 0 < k) (hn : k.factorial + 2 ≤ n) :
    digit (liouvilleNumber 3) (3 ^ k) n = 0 ∨
    digit (liouvilleNumber 3) (3 ^ k) n = 1 := by
  let t := k * n
  have hb : k.factorial + k ≤ t := by
    have h := Nat.mul_le_mul_right (n - 1) (show 1 ≤ k by omega)
    simp only [Nat.one_mul] at h
    have he : t = k * (n - 1) + k := by
      have hsucc : (n - 1).succ = n := by omega
      rw [← Nat.mul_succ, hsucc]
    omega
  have ht : 2 ≤ t := by
    have := Nat.factorial_pos k
    omega
  have hex : ∃ i : ℕ, t < i.factorial :=
    ⟨t + 1, (Nat.lt_succ_self t).trans_le (Nat.self_le_factorial _)⟩
  have hfind := Nat.find_spec hex
  have hi : 2 < Nat.find hex := by
    by_contra! hle
    have hfac := Nat.factorial_le hle
    norm_num at hfac
    omega
  let m := Nat.find hex - 1
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hm' : m + 1 = Nat.find hex := by dsimp [m]; omega
  have hmt : m.factorial ≤ t :=
    Nat.le_of_not_gt (Nat.find_min hex (by omega : m < Nat.find hex))
  have htm : t < (m + 1).factorial := by rwa [hm']
  have hdvd (j : ℕ) (hj : j.factorial < t) :
      (3 : ℤ) ^ k ∣ (3 : ℤ) ^ (t - j.factorial) := by
    apply pow_dvd_pow
    by_cases hjk : j ≤ k
    · have := Nat.factorial_le hjk
      omega
    · have htk : k ∣ t := ⟨n, rfl⟩
      exact Nat.le_of_dvd (Nat.sub_pos_of_lt hj)
        (Nat.dvd_sub htk (Nat.dvd_factorial hk (by omega)))
  have hprefix : (3 : ℤ) ^ k ∣ ∑ j ∈ Finset.range m, (3 : ℤ) ^ (t - j.factorial) := by
    apply Finset.dvd_sum
    intro j hj
    have hjm := Finset.mem_range.mp hj
    apply hdvd
    refine lt_of_lt_of_le ?_ hmt
    by_cases hj0 : j = 0
    · simpa [hj0] using (Nat.one_lt_factorial.mpr (show 1 < m by omega))
    · exact Nat.factorial_lt_of_lt (Nat.pos_of_ne_zero hj0) hjm
  have hbase : (1 : ℤ) < (3 : ℤ) ^ k := one_lt_pow₀ (by norm_num) (by omega)
  unfold digit
  push_cast
  rw [← pow_mul, OMA.R_mo_484996_R1.floor_factorial_series t m hmt htm,
    Finset.sum_range_succ, Int.add_emod, Int.emod_eq_zero_of_dvd hprefix, zero_add,
    Int.emod_emod]
  by_cases he : m.factorial = t
  · right
    rw [he, Nat.sub_self, pow_zero, Int.emod_eq_of_lt (by norm_num) hbase]
  · left
    exact Int.emod_eq_zero_of_dvd (hdvd m (lt_of_le_of_ne hmt he))

theorem OMA.solution : OMA.R_mo_484996_R1.H1 := by
  refine ⟨(liouville_liouvilleNumber (m := 3) (by norm_num)).irrational, ?_⟩
  intro k hk
  exact ⟨k.factorial + 2, fun n hn ↦ ternaryBlock k n hk hn⟩
