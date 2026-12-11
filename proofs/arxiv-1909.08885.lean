import OMAStatements.S_arxiv_1909_08885

open OMA.S_arxiv_1909_08885

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_08885.main := by
  intro n A B _ _ hB Φ _ _ hR hRR t r ht hr
  let p := rho n B
  have hind : p * (p + (n : ℝ) - 2) = B := by
    have hrad : 0 ≤ ((n : ℝ) - 2) ^ 2 + 4 * B := by linarith
    have hs := Real.sq_sqrt hrad
    dsimp [p, rho]
    linear_combination (1 / 4 : ℝ) * hs
  have first (u : ℝ) (hu : 0 < u) :
      deriv (fun x => x ^ p * Φ t x) u =
        p * u ^ (p - 1) * Φ t u + u ^ p * deriv (Φ t) u :=
    ((Real.hasDerivAt_rpow_const (Or.inl hu.ne')).mul
      (hR t u ht hu).hasDerivAt).deriv
  have second :
      deriv (fun u => deriv (fun x => x ^ p * Φ t x) u) r =
        (p * ((p - 1) * r ^ (p - 1 - 1))) * Φ t r +
          p * r ^ (p - 1) * deriv (Φ t) r +
          (p * r ^ (p - 1) * deriv (Φ t) r +
            r ^ p * deriv (deriv (Φ t)) r) := by
    have hp := Real.hasDerivAt_rpow_const (p := p) (Or.inl hr.ne')
    have hp' := Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hr.ne')
    have hs := (((hp'.const_mul p).mul (hR t r ht hr).hasDerivAt).add
      (hp.mul (hRR t r ht hr).hasDerivAt))
    apply (hs.congr_of_eventuallyEq ?_).deriv
    filter_upwards [eventually_gt_nhds hr] with u hu
    exact first u hu
  change radialAdjoint A B n (fun s u => u ^ p * Φ s u) t r = 0 ↔
    radialAdjoint A 0 ((n : ℝ) + 2 * p) Φ t r = 0
  have hfactor : radialAdjoint A B n (fun s u => u ^ p * Φ s u) t r =
      r ^ p * radialAdjoint A 0 ((n : ℝ) + 2 * p) Φ t r := by
    have hcalc : radialAdjoint A B n (fun s u => u ^ p * Φ s u) t r =
        r ^ p * radialAdjoint A 0 ((n : ℝ) + 2 * p) Φ t r +
          (B - p * (p + (n : ℝ) - 2)) * (r ^ p * Φ t r / r ^ 2) := by
      unfold radialAdjoint
      simp only [deriv_const_mul_field, second, first r hr, Real.rpow_sub_one hr.ne']
      field_simp [hr.ne']
      <;> ring
    simpa only [hind, sub_self, zero_mul, add_zero] using hcalc
  rw [hfactor, mul_eq_zero]
  simp [(Real.rpow_pos_of_pos hr p).ne']
