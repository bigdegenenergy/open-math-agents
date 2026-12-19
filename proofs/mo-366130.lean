import OMAStatements.S_mo_366130

open MeasureTheory Set OMA.S_mo_366130

namespace OMA.P_mo_366130

private def bump : ContDiffBump (0 : ℝ) :=
  ⟨100, 150, by norm_num, by norm_num⟩

private noncomputable def cutoff : SchwartzMap ℝ ℂ :=
  (bump.hasCompactSupport.toSchwartzMap bump.contDiff).postcompCLM Complex.ofRealCLM

private lemma cutoff_even (r : ℝ) : cutoff (-r) = cutoff r := by
  change (bump (-r) : ℂ) = (bump r : ℂ)
  rw [bump.neg]

private lemma cutoff_one {r : ℝ} (hr : |r| ≤ 100) : cutoff r = 1 := by
  have h : bump r = 1 := by
    apply bump.one_of_mem_closedBall
    simpa [bump, Metric.mem_closedBall, Real.dist_eq] using hr
  change (bump r : ℂ) = 1
  simp [h]

private lemma cutoff_zero {r : ℝ} (hr : 150 ≤ |r|) : cutoff r = 0 := by
  have h : bump r = 0 := by
    apply bump.zero_of_le_dist
    simpa [bump, Real.dist_eq] using hr
  change (bump r : ℂ) = 0
  simp [h]

private lemma sphereTransform_three {r : ℝ} (hr : r ≠ 0) :
    sphereTransform 3 r = Real.sin r / r := by
  have weight (t : ℝ) : latitudeWeight 3 t = 1 := by
    unfold latitudeWeight
    norm_num
  have integral_cos :
      r * (∫ t in (-1 : ℝ)..1, Real.cos (r * t)) = 2 * Real.sin r := by
    rw [intervalIntegral.mul_integral_comp_mul_left, integral_cos]
    simp [Real.sin_neg, two_mul]
  simp only [sphereTransform, show (3 : ℕ) ≠ 1 by decide, if_false, weight, mul_one]
  rw [intervalIntegral.integral_const]
  simp only [sub_neg_eq_add, smul_eq_mul, mul_one]
  apply (div_eq_div_iff (by norm_num) hr).2
  linarith

private lemma abs_sin_cos_le_one (r : ℝ) : |Real.sin r * Real.cos r| ≤ 1 := by
  rw [abs_mul]
  simpa using
    mul_le_mul (Real.abs_sin_le_one r) (Real.abs_cos_le_one r) (abs_nonneg _) zero_le_one

private lemma integral_sin_sq_lower {R : ℝ} (hR : 1 ≤ R) :
    R ≤ ∫ r in (150 * R)..(200 * R), Real.sin r ^ 2 := by
  rw [integral_sin_sq]
  have hlo := (abs_le.mp (abs_sin_cos_le_one (150 * R))).1
  have hhi := (abs_le.mp (abs_sin_cos_le_one (200 * R))).2
  linarith

private lemma dyadic_lower (m : ℕ) :
    ENNReal.ofReal (((2 : ℝ) ^ m) ^ 2) ≤ kernelL1 3 cutoff (m + 1) := by
  let R : ℝ := 2 ^ m
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hpos : 0 < R := by linarith
  have hab : 150 * R ≤ 200 * R := by linarith
  let g : ℝ → ℝ := fun r => R * Real.sin r ^ 2
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hgi : IntegrableOn g (Ioc (150 * R) (200 * R)) :=
    (hg.intervalIntegrable (150 * R) (200 * R)).1
  have hgn : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc (150 * R) (200 * R)), 0 ≤ g r :=
    Filter.Eventually.of_forall fun r => mul_nonneg hpos.le (sq_nonneg _)
  calc
    ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (∫ r in Ioc (150 * R) (200 * R), g r) := by
      apply ENNReal.ofReal_le_ofReal
      rw [← intervalIntegral.integral_of_le hab]
      dsimp [g]
      rw [intervalIntegral.integral_const_mul, pow_two]
      exact mul_le_mul_of_nonneg_left (integral_sin_sq_lower hR) hpos.le
    _ = ∫⁻ r in Ioc (150 * R) (200 * R), ENNReal.ofReal (g r) :=
      ofReal_integral_eq_lintegral_ofReal hgi hgn
    _ ≤ ∫⁻ r in Ioc (150 * R) (200 * R),
          ENNReal.ofReal (r ^ (3 - 1 : ℕ) * ‖dyadicKernel 3 cutoff (m + 1) r‖) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hrpos : 0 < r := by linarith [hr.1]
      have hrR : R ≤ r := by linarith [hr.1]
      have hinner : |r / (R * 2)| ≤ 100 := by
        rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
        linarith [hr.2]
      have houter : 150 ≤ |r / R| := by
        rw [abs_of_nonneg (by positivity), le_div_iff₀ hpos]
        exact hr.1.le
      have hker : dyadicKernel 3 cutoff (m + 1) r = ((Real.sin r / r : ℝ) : ℂ) := by
        unfold dyadicKernel
        rw [Nat.add_sub_cancel, pow_succ]
        change (cutoff (r / (R * 2)) - cutoff (r / R)) * (sphereTransform 3 r : ℂ) = _
        rw [cutoff_one hinner, cutoff_zero houter, sub_zero, one_mul,
          sphereTransform_three hrpos.ne']
      have hs : Real.sin r ^ 2 ≤ |Real.sin r| := by
        calc
          Real.sin r ^ 2 = |Real.sin r| * |Real.sin r| := by rw [← abs_mul, ← pow_two, abs_of_nonneg (sq_nonneg _)]
          _ ≤ |Real.sin r| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
          _ = |Real.sin r| := mul_one _
      apply ENNReal.ofReal_le_ofReal
      change R * Real.sin r ^ 2 ≤ r ^ 2 * ‖dyadicKernel 3 cutoff (m + 1) r‖
      rw [hker, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hrpos]
      have hcancel : r ^ 2 * (|Real.sin r| / r) = r * |Real.sin r| := by
        field_simp
      rw [hcancel]
      exact (mul_le_mul_of_nonneg_left hs hpos.le).trans (mul_le_mul_of_nonneg_right hrR (abs_nonneg _))
    _ ≤ kernelL1 3 cutoff (m + 1) := by
      apply lintegral_mono_set
      intro r hr
      exact lt_trans (by positivity) hr.1

theorem noBound :
    ¬ (∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, 1 ≤ k → kernelL1 3 cutoff k ≤ ENNReal.ofReal (C * (2 : ℝ) ^ k)) := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 * C) (show (1 : ℝ) < 2 by norm_num)
  have hpos : 0 < (2 : ℝ) ^ m := by positivity
  have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    ((dyadic_lower m).trans (hbound (m + 1) (by omega)))
  rw [pow_two, pow_succ (2 : ℝ) m] at h
  apply (mul_lt_mul_of_pos_right hm hpos).not_ge
  calc
    (2 : ℝ) ^ m * 2 ^ m ≤ C * (2 ^ m * 2) := h
    _ = (2 * C) * 2 ^ m := by ring

end OMA.P_mo_366130

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366130.main) := by
  intro h
  apply OMA.P_mo_366130.noBound
  exact h 3 (by norm_num) OMA.P_mo_366130.cutoff OMA.P_mo_366130.cutoff_even
    (fun _ hr => OMA.P_mo_366130.cutoff_one hr.le)
