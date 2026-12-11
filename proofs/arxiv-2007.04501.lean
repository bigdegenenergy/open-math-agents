import OMAStatements.S_arxiv_2007_04501

open OMA.S_arxiv_2007_04501
open MeasureTheory Set Filter

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_04501.main := by
  intro χ hχ _ hnonneg _ _
  let S := Ioc (-(1 / 2 : ℝ)) (1 / 2)
  let μ := volume.restrict S
  let k : ℝ := (2 * Real.pi)⁻¹
  let F (x ξ : ℝ) := χ ξ * Real.cos (x * ξ)
  let D (x ξ : ℝ) := χ ξ * (-Real.sin (x * ξ)) * ξ
  have hc : Continuous χ := hχ.continuous
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hInt (f : ℝ → ℝ) (hf : Continuous f) : Integrable f μ :=
    (hf.integrableOn_Icc (μ := volume) (a := -(1 / 2 : ℝ)) (b := 1 / 2)).mono_set
      Ioc_subset_Icc_self
  have hF (x : ℝ) : Continuous (F x) := by dsimp [F]; fun_prop
  have hD (x : ℝ) : Continuous (D x) := by dsimp [D]; fun_prop
  have hmem : ∀ᵐ ξ ∂μ, ξ ∈ S := ae_restrict_mem measurableSet_Ioc
  have hξ (ξ : ℝ) (h : ξ ∈ S) : |ξ| ≤ 1 := by
    change -(1 / 2 : ℝ) < ξ ∧ ξ ≤ 1 / 2 at h
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hFbound (x ξ : ℝ) : ‖F x ξ‖ ≤ χ ξ := by
    rw [Real.norm_eq_abs]
    simp only [F, abs_mul, abs_of_nonneg (hnonneg ξ)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (x * ξ)) (hnonneg ξ)
  have hDbound (x ξ : ℝ) (h : ξ ∈ S) : ‖D x ξ‖ ≤ χ ξ := by
    rw [Real.norm_eq_abs]
    simp only [D, abs_mul, abs_neg, abs_of_nonneg (hnonneg ξ)]
    calc
      χ ξ * |Real.sin (x * ξ)| * |ξ| ≤ χ ξ * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (hnonneg ξ))
          (hξ ξ h) (abs_nonneg _) (mul_nonneg (hnonneg ξ) zero_le_one)
      _ = χ ξ := by ring
  have hder (x ξ : ℝ) : HasDerivAt (fun y => F y ξ) (D x ξ) x := by
    have hlin : HasDerivAt (fun y : ℝ => y * ξ) ξ x := by
      simpa using (hasDerivAt_id x).mul_const ξ
    simpa [F, D, mul_assoc] using hlin.cos.const_mul (χ ξ)
  have hcut (x : ℝ) : HasDerivAt (inverseCutoff χ) (k * ∫ ξ, D x ξ ∂μ) x := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (F := F) (F' := D) (bound := χ) (s := univ) (x₀ := x)
      univ_mem (Eventually.of_forall fun y => (hF y).aestronglyMeasurable)
      (hInt _ (hF x)) (hD x).aestronglyMeasurable
      (hmem.mono fun ξ hm y _ => hDbound y ξ hm) (hInt _ hc)
      (Eventually.of_forall fun ξ y _ => hder y ξ)
    exact h.2.const_mul k
  have hzero : inverseCutoff χ 0 = k * ∫ ξ, χ ξ ∂μ := by
    simp [inverseCutoff, k, μ, S]
  have hmass : 0 ≤ inverseCutoff χ 0 := by
    rw [hzero]
    exact mul_nonneg hk (integral_nonneg hnonneg)
  have hb (f : ℝ → ℝ) (hf : Continuous f) (hm : ∀ᵐ ξ ∂μ, ‖f ξ‖ ≤ χ ξ) :
      |k * ∫ ξ, f ξ ∂μ| ≤ inverseCutoff χ 0 := by
    rw [abs_mul, abs_of_nonneg hk, hzero]
    apply mul_le_mul_of_nonneg_left _ hk
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm f).trans
      (integral_mono_ae (hInt _ hf).norm (hInt _ hc) hm)
  have hcutbound (x : ℝ) : |inverseCutoff χ x| ≤ inverseCutoff χ 0 :=
    hb (F x) (hF x) (Eventually.of_forall (hFbound x))
  refine ⟨3, by norm_num, ?_⟩
  intro n x
  let p : ℝ := 2 ^ n
  let q : ℝ := (Real.sqrt 2) ^ n
  let a : ℝ := (q ^ 3)⁻¹
  let b : ℝ := (17 / 12) * p
  let m := inverseCutoff χ 0
  have ha : 0 ≤ a := by dsimp [a, q]; positivity
  have hbpos : 0 ≤ b := by dsimp [b, p]; positivity
  have hp : 1 ≤ p := by dsimp [p]; exact one_le_pow₀ (by norm_num)
  have hq : 0 < q := by dsimp [q]; positivity
  have hpq : q ^ 2 = p := by
    dsimp [q, p]
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  have hap : a * p = q⁻¹ := by
    rw [← hpq]
    dsimp [a]
    field_simp [ne_of_gt hq]
    <;> ring
  have hsize : |inverseCutoff χ x| * |Real.sin (b * x)| ≤ m := by
    calc
      _ ≤ m * 1 := mul_le_mul (hcutbound x) (Real.abs_sin_le_one _)
        (abs_nonneg _) hmass
      _ = m := mul_one _
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (b * y)) (Real.cos (b * x) * b) x := by
    have hlin : HasDerivAt (fun y : ℝ => b * y) b x := by
      simpa using (hasDerivAt_id x).const_mul b
    exact hlin.sin
  let d := k * ∫ ξ, D x ξ ∂μ
  have hd : |d| ≤ m := hb (D x) (hD x) (hmem.mono fun ξ hm => hDbound x ξ hm)
  have hprof : HasDerivAt (highProfile χ n)
      (a * d * Real.sin (b * x) + a * inverseCutoff χ x * (Real.cos (b * x) * b)) x := by
    exact ((hcut x).const_mul a).mul hsin
  constructor
  · change |a * inverseCutoff χ x * Real.sin (b * x)| ≤ 3 * a * m
    rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg ha]
    calc
      _ ≤ a * m := mul_le_mul_of_nonneg_left hsize ha
      _ ≤ 3 * a * m := by nlinarith [mul_nonneg ha hmass]
  · change |deriv (highProfile χ n) x| ≤ 3 * q⁻¹ * m
    rw [hprof.deriv]
    have hs : |d| * |Real.sin (b * x)| ≤ m := by
      simpa only [mul_one] using
        mul_le_mul hd (Real.abs_sin_le_one (b * x)) (abs_nonneg _) hmass
    have ht : |inverseCutoff χ x| * |Real.cos (b * x)| ≤ m := by
      simpa only [mul_one] using
        mul_le_mul (hcutbound x) (Real.abs_cos_le_one (b * x)) (abs_nonneg _) hmass
    calc
      _ ≤ |a * d * Real.sin (b * x)| +
          |a * inverseCutoff χ x * (Real.cos (b * x) * b)| := abs_add_le _ _
      _ = a * (|d| * |Real.sin (b * x)|) +
          a * ((|inverseCutoff χ x| * |Real.cos (b * x)|) * b) := by
            simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hbpos]
            ring
      _ ≤ a * m + a * (m * b) :=
        add_le_add (mul_le_mul_of_nonneg_left hs ha)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hbpos) ha)
      _ = a * (1 + b) * m := by ring
      _ ≤ a * (3 * p) * m := by
        have hfreq : 1 + b ≤ 3 * p := by dsimp [b]; linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfreq ha) hmass
      _ = 3 * q⁻¹ * m := by rw [← hap]; ring
