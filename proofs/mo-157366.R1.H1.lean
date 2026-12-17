import OMAReductions.R_mo_157366_R1

/-! The small-reduced-entry estimate in the reduction credited to @bigdegenenergy. -/

open scoped BigOperators
open OMA.S_mo_157366 (primorial')

private theorem primorialCard (M : ℕ) : (primorial' M).divisors.card = 2 ^ M := by
  induction M with
  | zero => simp [primorial']
  | succ M ih =>
    have hinj : Function.Injective (Nat.nth Nat.Prime) :=
      Nat.nth_injective Nat.infinite_setOfPred_prime
    have hc : Nat.Coprime (primorial' M) (Nat.nth Nat.Prime M) := by
      unfold primorial'
      apply Nat.Coprime.prod_left
      intro i hi
      exact (Nat.coprime_primes (Nat.prime_nth_prime i) (Nat.prime_nth_prime M)).2
        (fun e => (ne_of_lt (Finset.mem_range.mp hi)) (hinj e))
    have hp : (Nat.nth Nat.Prime M).divisors.card = 2 := by
      calc
        _ = ((Nat.nth Nat.Prime M) ^ 1).divisors.card := by rw [pow_one]
        _ = _ := by rw [Nat.divisors_prime_pow (Nat.prime_nth_prime M)]; simp
    rw [show primorial' (M + 1) = primorial' M * Nat.nth Nat.Prime M by
      simp only [primorial', Finset.prod_range_succ]]
    rw [hc.card_divisors_mul, ih, hp, pow_succ]

private theorem reciprocalLogGap {u v : ℕ} (hv : 0 < v) (hvu : v < u) :
    1 / |Real.log (u : ℝ) - Real.log (v : ℝ)| ≤ (v : ℝ) + 1 := by
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have hstep : (v : ℝ) + 1 ≤ (u : ℝ) := by exact_mod_cast (show v + 1 ≤ u by omega)
  have hnext : 0 < (v : ℝ) + 1 := by positivity
  have huR : 0 < (u : ℝ) := hnext.trans_le hstep
  have hsmall : 1 / ((v : ℝ) + 1) ≤ Real.log (((v : ℝ) + 1) / (v : ℝ)) := by
    convert Real.one_sub_inv_le_log_of_pos (div_pos hnext hvR) using 1
    rw [inv_div]
    field_simp
    ring
  have hbound : 1 / ((v : ℝ) + 1) ≤ Real.log (u : ℝ) - Real.log (v : ℝ) := by
    rw [← Real.log_div huR.ne' hvR.ne']
    exact hsmall.trans (Real.log_le_log (div_pos hnext hvR)
      (div_le_div_of_nonneg_right hstep hvR.le))
  have hpos : 0 < (1 : ℝ) / ((v : ℝ) + 1) := one_div_pos.mpr hnext
  rw [abs_of_pos (hpos.trans_le hbound)]
  simpa only [one_div, inv_inv] using (one_div_le_one_div_of_le hpos hbound)

private theorem reducedGap {a b K : ℕ} (hb : 0 < b) (hba : b < a)
    (hK : b / Nat.gcd a b ≤ K) :
    1 / |Real.log (a : ℝ) - Real.log (b : ℝ)| ≤ (K : ℝ) + 1 := by
  let d := Nat.gcd a b
  let u := a / d
  let v := b / d
  have hda : d * u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hdb : d * v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right a b) hb
  have hv : 0 < v := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at hdb
    exact (ne_of_gt hb) hdb.symm
  have hvu : v < u := by
    by_contra! hvu
    have h := Nat.mul_le_mul_left d hvu
    rw [hda, hdb] at h
    omega
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have huR : (u : ℝ) ≠ 0 := by exact_mod_cast (hv.trans hvu).ne'
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hdaR : (d : ℝ) * (u : ℝ) = (a : ℝ) := by exact_mod_cast hda
  have hdbR : (d : ℝ) * (v : ℝ) = (b : ℝ) := by exact_mod_cast hdb
  have hlog : Real.log (a : ℝ) - Real.log (b : ℝ) =
      Real.log (u : ℝ) - Real.log (v : ℝ) := by
    rw [← hdaR, ← hdbR, Real.log_mul hdR huR, Real.log_mul hdR hvR]
    ring
  have hvK : (v : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  rw [hlog]
  exact (reciprocalLogGap hv hvu).trans (by linarith)

theorem OMA.solution : OMA.R_mo_157366_R1.H1 := by
  unfold OMA.R_mo_157366_R1.H1
  intro M _
  let D := (primorial' M).divisors
  let N := (2 : ℝ) ^ M
  have hcard : (D.card : ℝ) = N := by simp [D, N, primorialCard]
  have hN : 0 ≤ N + 1 := by dsimp [N]; positivity
  change (∑ a ∈ D, ∑ b ∈ (D.erase a).filter
      (fun b => min a b / Nat.gcd a b ≤ (2 : ℕ) ^ M),
      1 / |Real.log (a : ℝ) - Real.log (b : ℝ)|) ≤ N ^ 2 * (N + 1)
  calc
    _ ≤ ∑ _a ∈ D, N * (N + 1) := by
      apply Finset.sum_le_sum
      intro a ha
      let E := (D.erase a).filter (fun b => min a b / Nat.gcd a b ≤ (2 : ℕ) ^ M)
      change (∑ b ∈ E, 1 / |Real.log (a : ℝ) - Real.log (b : ℝ)|) ≤ N * (N + 1)
      have hE : (E.card : ℝ) ≤ N := by
        rw [← hcard]
        exact_mod_cast (Finset.card_le_card (show E ⊆ D from
          (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)))
      calc
        _ ≤ ∑ _b ∈ E, (N + 1) := by
          apply Finset.sum_le_sum
          intro b hb
          have hfb := Finset.mem_filter.mp (show b ∈ (D.erase a).filter _ from hb)
          obtain ⟨hne, hbD⟩ := Finset.mem_erase.mp hfb.1
          have ha0 := Nat.pos_of_mem_divisors ha
          have hb0 := Nat.pos_of_mem_divisors hbD
          have hmin := hfb.2
          rcases lt_or_gt_of_ne hne with hba | hab
          · rw [min_eq_right hba.le] at hmin
            simpa [N] using reducedGap hb0 hba hmin
          · rw [min_eq_left hab.le, Nat.gcd_comm] at hmin
            rw [abs_sub_comm]
            simpa [N] using reducedGap ha0 hab hmin
        _ = (E.card : ℝ) * (N + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ N * (N + 1) := mul_le_mul_of_nonneg_right hE hN
    _ = N ^ 2 * (N + 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      ring
