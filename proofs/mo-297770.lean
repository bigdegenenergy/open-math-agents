import OMAStatements.S_mo_297770

open OMA.S_mo_297770
open MeasureTheory Filter Topology

namespace OMA.P_mo_297770

noncomputable def arcsineDensity (x : ℝ) : ℝ :=
  if x ∈ Set.Ioo (-1 : ℝ) 1 then (Real.pi * Real.sqrt (1 - x ^ 2))⁻¹ else 0

noncomputable def arcsineMeasure : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (arcsineDensity x))

lemma measurable_arcsineDensity : Measurable arcsineDensity := by
  unfold arcsineDensity
  exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

lemma arcsineDensity_nonneg (x : ℝ) : 0 ≤ arcsineDensity x := by
  unfold arcsineDensity
  split_ifs
  · positivity
  · exact le_rfl

lemma cos_image_Ioo_zero_pi : Real.cos '' Set.Ioo 0 Real.pi = Set.Ioo (-1 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have h1 : Real.cos Real.pi < Real.cos θ :=
      Real.strictAntiOn_cos (Set.Ioo_subset_Icc_self hθ) (Set.right_mem_Icc.mpr Real.pi_pos.le) hθ.2
    have h2 : Real.cos θ < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) (Set.Ioo_subset_Icc_self hθ) hθ.1
    rw [Real.cos_pi] at h1
    rw [Real.cos_zero] at h2
    exact ⟨h1, h2⟩
  · intro hx
    refine ⟨Real.arccos x, ?_, Real.cos_arccos hx.1.le hx.2.le⟩
    constructor
    · exact Real.arccos_pos.mpr hx.2
    · exact Real.arccos_lt_pi.mpr hx.1

lemma abs_neg_sin_mul_arcsineDensity_cos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    |-Real.sin θ| * arcsineDensity (Real.cos θ) = Real.pi⁻¹ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hcos : Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [← cos_image_Ioo_zero_pi]
    exact ⟨θ, hθ, rfl⟩
  rw [arcsineDensity, if_pos hcos, abs_neg, abs_of_pos hsin]
  have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [← Real.sin_sq, Real.sqrt_sq hsin.le]
  rw [hsq, mul_inv, ← mul_assoc, mul_comm (Real.sin θ) Real.pi⁻¹, mul_assoc,
    mul_inv_cancel₀ hsin.ne', mul_one]

lemma arcsineMeasure_univ : arcsineMeasure Set.univ = 1 := by
  rw [arcsineMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hind : (fun x => ENNReal.ofReal (arcsineDensity x)) =
      (Set.Ioo (-1 : ℝ) 1).indicator (fun x => ENNReal.ofReal (arcsineDensity x)) := by
    ext x
    by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
    · simp [hx]
    · simp [hx, arcsineDensity]
  rw [hind, lintegral_indicator measurableSet_Ioo, ← cos_image_Ioo_zero_pi]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    (Real.strictAntiOn_cos.injOn.mono Set.Ioo_subset_Icc_self)]
  have hcongr : ∫⁻ θ in Set.Ioo 0 Real.pi,
      ENNReal.ofReal |-Real.sin θ| * ENNReal.ofReal (arcsineDensity (Real.cos θ)) =
      ∫⁻ _ in Set.Ioo 0 Real.pi, ENNReal.ofReal (Real.pi⁻¹) := by
    refine setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
    rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_neg_sin_mul_arcsineDensity_cos hθ]
  rw [hcongr, setLIntegral_const, Real.volume_Ioo, sub_zero,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), inv_mul_cancel₀ Real.pi_ne_zero,
    ENNReal.ofReal_one]

lemma isProbabilityMeasure_arcsineMeasure : IsProbabilityMeasure arcsineMeasure :=
  ⟨arcsineMeasure_univ⟩

lemma arcsineMeasure_ac : arcsineMeasure ≪ volume :=
  withDensity_absolutelyContinuous _ _

lemma arcsineMeasure_compl_Icc : arcsineMeasure (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  rw [arcsineMeasure, withDensity_apply _ measurableSet_Icc.compl]
  have hzero : ∀ x ∈ (Set.Icc (-1 : ℝ) 1)ᶜ, ENNReal.ofReal (arcsineDensity x) = 0 := by
    intro x hx
    have hnot : x ∉ Set.Ioo (-1 : ℝ) 1 := fun h => hx (Set.Ioo_subset_Icc_self h)
    simp [arcsineDensity, hnot]
  rw [setLIntegral_congr_fun measurableSet_Icc.compl hzero, lintegral_zero]

lemma integral_arcsineMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂arcsineMeasure = Real.pi⁻¹ * ∫ θ in Set.Ioo 0 Real.pi, f (Real.cos θ) := by
  rw [arcsineMeasure,
    integral_withDensity_eq_integral_toReal_smul (measurable_arcsineDensity.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h1 : (fun x => (ENNReal.ofReal (arcsineDensity x)).toReal • f x) =
      (Set.Ioo (-1 : ℝ) 1).indicator (fun x => arcsineDensity x * f x) := by
    ext x
    rw [ENNReal.toReal_ofReal (arcsineDensity_nonneg x), smul_eq_mul]
    by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
    · simp [hx]
    · simp [hx, arcsineDensity]
  rw [h1, integral_indicator measurableSet_Ioo, ← cos_image_Ioo_zero_pi]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    (Real.strictAntiOn_cos.injOn.mono Set.Ioo_subset_Icc_self)]
  have h2 : ∫ θ in Set.Ioo 0 Real.pi, |-Real.sin θ| • (arcsineDensity (Real.cos θ) * f (Real.cos θ)) =
      ∫ θ in Set.Ioo 0 Real.pi, Real.pi⁻¹ * f (Real.cos θ) := by
    refine setIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
    rw [smul_eq_mul, ← mul_assoc, abs_neg_sin_mul_arcsineDensity_cos hθ]
  rw [h2, integral_const_mul]

lemma integral_arcsineMeasure_eq_interval (f : ℝ → ℝ) :
    ∫ x, f x ∂arcsineMeasure = Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) := by
  rw [integral_arcsineMeasure, intervalIntegral.integral_of_le Real.pi_pos.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

lemma integrable_arcsineMeasure_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    Integrable f arcsineMeasure := by
  haveI : IsProbabilityMeasure arcsineMeasure := isProbabilityMeasure_arcsineMeasure
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hae : ∀ᵐ x ∂arcsineMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [ae_iff]
    exact arcsineMeasure_compl_Icc
  have hmeas : AEStronglyMeasurable f arcsineMeasure := by
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    exact hf.aestronglyMeasurable measurableSet_Icc
  refine Integrable.of_bound hmeas M ?_
  filter_upwards [hae] with x hx
  exact hM x hx

lemma integrable_arcsineMeasure_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f arcsineMeasure :=
  integrable_arcsineMeasure_of_continuousOn hf.continuousOn

noncomputable def chebPhi (n : ℕ) : Polynomial ℝ :=
  if n = 0 then 1 else Polynomial.C (Real.sqrt 2) * Polynomial.Chebyshev.T ℝ n

lemma chebPhi_natDegree (n : ℕ) : (chebPhi n).natDegree = n := by
  unfold chebPhi
  split_ifs with h
  · subst h
    simp
  · rw [Polynomial.natDegree_C_mul (Real.sqrt_ne_zero'.mpr (by norm_num))]
    simpa using Polynomial.Chebyshev.natDegree_T ℝ (n : ℤ)

lemma chebPhi_eval_cos (n : ℕ) (θ : ℝ) :
    (chebPhi n).eval (Real.cos θ) = if n = 0 then 1 else Real.sqrt 2 * Real.cos ((n : ℝ) * θ) := by
  unfold chebPhi
  split_ifs with h
  · simp
  · simp only [Polynomial.eval_mul, Polynomial.eval_C]
    rw [show (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ) by
      simpa using Polynomial.Chebyshev.T_real_cos θ (n : ℤ)]

lemma intervalIntegral_cos_nat_mul (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = if k = 0 then Real.pi else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t => Real.sin ((k : ℝ) * t) / (k : ℝ)) (Real.cos ((k : ℝ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t => (k : ℝ) * t) (k : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
      have h2 : HasDerivAt (fun t => Real.sin ((k : ℝ) * t)) (Real.cos ((k : ℝ) * θ) * (k : ℝ)) θ :=
        h1.sin
      have h3 := h2.div_const (k : ℝ)
      rwa [mul_div_cancel_right₀ _ hk'] at h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp [Real.sin_nat_mul_pi]

lemma chebPhi_orthonormal (i j : ℕ) :
    ∫ x, (chebPhi i).eval x * (chebPhi j).eval x ∂arcsineMeasure = if i = j then 1 else 0 := by
  wlog hij : j ≤ i generalizing i j
  · have h := this j i (le_of_not_ge hij)
    simpa [mul_comm, eq_comm] using h
  rw [integral_arcsineMeasure_eq_interval]
  by_cases hj : j = 0
  · subst hj
    by_cases hi : i = 0
    · subst hi
      simp [chebPhi_eval_cos, Real.pi_ne_zero]
    · simp only [chebPhi_eval_cos, hi, ↓reduceIte, mul_one]
      rw [intervalIntegral.integral_const_mul, intervalIntegral_cos_nat_mul]
      simp [hi]
  · have hi : i ≠ 0 := fun h => hj (Nat.le_zero.mp (h ▸ hij))
    have hfun : (fun θ => (chebPhi i).eval (Real.cos θ) * (chebPhi j).eval (Real.cos θ)) =
        fun θ => Real.cos (((i + j : ℕ) : ℝ) * θ) + Real.cos (((i - j : ℕ) : ℝ) * θ) := by
      ext θ
      simp only [chebPhi_eval_cos, hi, hj, ↓reduceIte]
      have hsub : ((i - j : ℕ) : ℝ) * θ = (i : ℝ) * θ - (j : ℝ) * θ := by
        rw [Nat.cast_sub hij, sub_mul]
      have hadd : ((i + j : ℕ) : ℝ) * θ = (i : ℝ) * θ + (j : ℝ) * θ := by
        rw [Nat.cast_add, add_mul]
      rw [hadd, hsub, Real.cos_add, Real.cos_sub]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc Real.sqrt 2 * Real.cos ((i : ℝ) * θ) * (Real.sqrt 2 * Real.cos ((j : ℝ) * θ))
          = (Real.sqrt 2 * Real.sqrt 2) * (Real.cos ((i : ℝ) * θ) * Real.cos ((j : ℝ) * θ)) := by ring
        _ = 2 * (Real.cos ((i : ℝ) * θ) * Real.cos ((j : ℝ) * θ)) := by rw [hsq]
        _ = Real.cos ((i : ℝ) * θ) * Real.cos ((j : ℝ) * θ) -
              Real.sin ((i : ℝ) * θ) * Real.sin ((j : ℝ) * θ) +
              (Real.cos ((i : ℝ) * θ) * Real.cos ((j : ℝ) * θ) +
                Real.sin ((i : ℝ) * θ) * Real.sin ((j : ℝ) * θ)) := by ring
    have hi1 : IntervalIntegrable (fun θ => Real.cos (((i + j : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
      (by fun_prop : Continuous fun θ => Real.cos (((i + j : ℕ) : ℝ) * θ)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ => Real.cos (((i - j : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
      (by fun_prop : Continuous fun θ => Real.cos (((i - j : ℕ) : ℝ) * θ)).intervalIntegrable _ _
    rw [hfun, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral_cos_nat_mul, intervalIntegral_cos_nat_mul]
    have hij_ne : i + j ≠ 0 := by omega
    simp only [hij_ne, ↓reduceIte, zero_add]
    by_cases heq : i = j
    · subst heq
      simp [Real.pi_ne_zero]
    · have hsub_ne : i - j ≠ 0 := by omega
      simp [heq, hsub_ne]

lemma chebPhi_abs_le_on_Icc (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(chebPhi n).eval x| ≤ Real.sqrt 2 := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  rw [← hcos, chebPhi_eval_cos]
  split_ifs
  · rw [abs_one]
    exact Real.one_le_sqrt.mpr (by norm_num)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    calc Real.sqrt 2 * |Real.cos ((n : ℝ) * Real.arccos x)|
        ≤ Real.sqrt 2 * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 := mul_one _

lemma norm_aeval_chebyshev_T_le {R δ : ℝ} (hR : 1 < R) (hδ : δ ≤ (R ^ 2 - 1) / (2 * R))
    {z : ℂ} (hz : ‖z‖ ≤ δ) :
    ∀ n : ℕ, ‖Polynomial.aeval z (Polynomial.Chebyshev.T ℝ n)‖ ≤ R ^ n := by
  have hR_pos : 0 < R := by linarith
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp
    | 1 =>
      simp only [Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.aeval_X, pow_one]
      have hδR : δ ≤ R := by
        calc δ ≤ (R ^ 2 - 1) / (2 * R) := hδ
          _ ≤ R := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith
      exact hz.trans hδR
    | k + 2 =>
      have hrec : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.T ℝ (k : ℤ) := by
        simpa [Nat.cast_add, add_assoc] using Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
      rw [hrec, map_sub, map_mul, map_mul, map_ofNat, Polynomial.aeval_X]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have h2z : ‖(2 : ℂ) * z‖ ≤ (R ^ 2 - 1) / R := by
        rw [norm_mul, Complex.norm_ofNat]
        calc 2 * ‖z‖ ≤ 2 * δ := by linarith
          _ ≤ 2 * ((R ^ 2 - 1) / (2 * R)) := by linarith
          _ = (R ^ 2 - 1) / R := by field_simp
      calc ‖(2 : ℂ) * z * Polynomial.aeval z (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)) -
              Polynomial.aeval z (Polynomial.Chebyshev.T ℝ (k : ℤ))‖
          ≤ ‖(2 : ℂ) * z * Polynomial.aeval z (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ))‖ +
              ‖Polynomial.aeval z (Polynomial.Chebyshev.T ℝ (k : ℤ))‖ := norm_sub_le _ _
        _ = ‖(2 : ℂ) * z‖ * ‖Polynomial.aeval z (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ))‖ +
              ‖Polynomial.aeval z (Polynomial.Chebyshev.T ℝ (k : ℤ))‖ := by rw [norm_mul]
        _ ≤ ((R ^ 2 - 1) / R) * R ^ (k + 1) + R ^ k := by
            have hnn : 0 ≤ (R ^ 2 - 1) / R := div_nonneg (by nlinarith) hR_pos.le
            gcongr
        _ = R ^ (k + 2) := by
            field_simp [hR_pos.ne']
            ring

lemma norm_aeval_chebPhi_le {R δ : ℝ} (hR : 1 < R) (hδ : δ ≤ (R ^ 2 - 1) / (2 * R))
    {z : ℂ} (hz : ‖z‖ ≤ δ) (n : ℕ) :
    ‖Polynomial.aeval z (chebPhi n)‖ ≤ Real.sqrt 2 * R ^ n := by
  unfold chebPhi
  split_ifs with h
  · subst h
    simp only [map_one, norm_one, pow_zero, mul_one]
    exact Real.one_le_sqrt.mpr (by norm_num)
  · rw [map_mul, Polynomial.aeval_C, norm_mul]
    have hnorm : ‖algebraMap ℝ ℂ (Real.sqrt 2)‖ = Real.sqrt 2 := by
      simp [abs_of_nonneg (Real.sqrt_nonneg 2)]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left
      (norm_aeval_chebyshev_T_le hR hδ hz n) (Real.sqrt_nonneg 2)

lemma bessel_sq_le (g : ℝ → ℝ) (hg : Continuous g) (p : ℕ) :
    (∫ y, g y * (chebPhi p).eval y ∂arcsineMeasure) ^ 2 ≤
      ∫ x, (g x - ∑ i ∈ Finset.range p,
        (∫ y, g y * (chebPhi i).eval y ∂arcsineMeasure) * (chebPhi i).eval x) ^ 2 ∂arcsineMeasure := by
  set c : ℕ → ℝ := fun i => ∫ y, g y * (chebPhi i).eval y ∂arcsineMeasure
  set S : ℝ → ℝ := fun x => ∑ i ∈ Finset.range p, c i * (chebPhi i).eval x
  set r : ℝ → ℝ := fun x => g x - S x
  have hS_cont : Continuous S :=
    continuous_finset_sum _ fun i _ => continuous_const.mul (chebPhi i).continuous
  have hr_cont : Continuous r := hg.sub hS_cont
  have hφp_cont : Continuous (fun x => (chebPhi p).eval x) := (chebPhi p).continuous
  have hrφ : ∫ x, r x * (chebPhi p).eval x ∂arcsineMeasure = c p := by
    have hfun : (fun x => r x * (chebPhi p).eval x) =
        fun x => g x * (chebPhi p).eval x -
          ∑ i ∈ Finset.range p, c i * ((chebPhi i).eval x * (chebPhi p).eval x) := by
      ext x
      simp only [r, S, sub_mul, Finset.sum_mul, mul_assoc]
    have hint1 : Integrable (fun x => g x * (chebPhi p).eval x) arcsineMeasure :=
      integrable_arcsineMeasure_of_continuous (hg.mul hφp_cont)
    have hterms : ∀ i ∈ Finset.range p,
        Integrable (fun x => c i * ((chebPhi i).eval x * (chebPhi p).eval x)) arcsineMeasure :=
      fun i _ => integrable_arcsineMeasure_of_continuous (by fun_prop)
    have hint2 : Integrable (fun x => ∑ i ∈ Finset.range p,
        c i * ((chebPhi i).eval x * (chebPhi p).eval x)) arcsineMeasure :=
      integrable_finset_sum _ hterms
    rw [hfun, integral_sub hint1 hint2, integral_finset_sum _ hterms]
    have hsum_zero : ∑ i ∈ Finset.range p,
        ∫ x, c i * ((chebPhi i).eval x * (chebPhi p).eval x) ∂arcsineMeasure = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [integral_const_mul, chebPhi_orthonormal, if_neg (Nat.ne_of_lt (Finset.mem_range.mp hi)),
        mul_zero]
    rw [hsum_zero, sub_zero]
  have hnonneg : 0 ≤ ∫ x, (r x - c p * (chebPhi p).eval x) ^ 2 ∂arcsineMeasure :=
    integral_nonneg fun _ => sq_nonneg _
  have hexp : (fun x => (r x - c p * (chebPhi p).eval x) ^ 2) =
      fun x => (r x ^ 2 - (2 * c p) * (r x * (chebPhi p).eval x)) +
        (c p) ^ 2 * ((chebPhi p).eval x * (chebPhi p).eval x) := by
    ext x
    ring
  have hi1 : Integrable (fun x => r x ^ 2) arcsineMeasure :=
    integrable_arcsineMeasure_of_continuous (by fun_prop)
  have hi2 : Integrable (fun x => (2 * c p) * (r x * (chebPhi p).eval x)) arcsineMeasure :=
    integrable_arcsineMeasure_of_continuous (by fun_prop)
  have hi3 : Integrable (fun x => (c p) ^ 2 * ((chebPhi p).eval x * (chebPhi p).eval x)) arcsineMeasure :=
    integrable_arcsineMeasure_of_continuous (by fun_prop)
  have hi12 : Integrable (fun x => r x ^ 2 - (2 * c p) * (r x * (chebPhi p).eval x)) arcsineMeasure :=
    hi1.sub hi2
  rw [hexp, integral_add hi12 hi3, integral_sub hi1 hi2,
    integral_const_mul, integral_const_mul, hrφ, chebPhi_orthonormal, if_pos rfl, mul_one] at hnonneg
  linarith

lemma cheb_series_analyticOnNhd (c : ℕ → ℝ) {M ρ R δ : ℝ} (hM : 0 ≤ M)
    (hρ_pos : 0 < ρ) (hR1 : 1 < R) (hRρ : R < ρ)
    (hδR : δ ≤ (R ^ 2 - 1) / (2 * R))
    (hc_bound : ∀ p : ℕ, |c p| ≤ M * (1 / ρ) ^ p) :
    AnalyticOnNhd ℂ (fun z => ∑' n, (c n : ℂ) * Polynomial.aeval z (chebPhi n))
      (Metric.ball (0 : ℂ) δ) := by
  have hu : Summable (fun n : ℕ => (M * Real.sqrt 2) * (R / ρ) ^ n) := by
    refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left _
    exact (div_lt_one hρ_pos).mpr hRρ
  have hF_diff : DifferentiableOn ℂ (fun z => ∑' n, (c n : ℂ) * Polynomial.aeval z (chebPhi n))
      (Metric.ball (0 : ℂ) δ) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu ?_ Metric.isOpen_ball ?_
    · intro n
      have hpoly : Differentiable ℂ (fun z : ℂ => Polynomial.aeval z (chebPhi n)) := by
        simpa [Polynomial.aeval_def] using
          ((chebPhi n).map (algebraMap ℝ ℂ)).differentiable
      exact (hpoly.const_mul (c n : ℂ)).differentiableOn
    · intro n z hz
      have hz' : ‖z‖ ≤ δ := by
        rw [Metric.mem_ball, dist_zero_right] at hz
        exact hz.le
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |c n| * ‖Polynomial.aeval z (chebPhi n)‖
          ≤ (M * (1 / ρ) ^ n) * (Real.sqrt 2 * R ^ n) :=
            mul_le_mul (hc_bound n) (norm_aeval_chebPhi_le hR1 hδR hz' n) (norm_nonneg _)
              (by positivity)
        _ = (M * Real.sqrt 2) * (R / ρ) ^ n := by
            rw [div_pow, one_pow, div_pow]
            ring
  exact (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hF_diff

lemma eq_tsum_on_Ioo_of_l2_tendsto (g : ℝ → ℝ) (hg_cont : Continuous g) (c : ℕ → ℝ)
    {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 1 < ρ)
    (hc_bound : ∀ p : ℕ, |c p| ≤ M * (1 / ρ) ^ p)
    (hS_tendsto_g : Tendsto
      (fun p => ∫ x, (g x - ∑ i ∈ Finset.range p, c i * (chebPhi i).eval x) ^ 2 ∂arcsineMeasure)
      atTop (𝓝 0)) :
    ∀ x ∈ Set.Ioo (-1 : ℝ) 1, g x = ∑' n, c n * (chebPhi n).eval x := by
  haveI : IsProbabilityMeasure arcsineMeasure := isProbabilityMeasure_arcsineMeasure
  have hρ_pos : 0 < ρ := by linarith
  let S : ℕ → ℝ → ℝ := fun p x => ∑ i ∈ Finset.range p, c i * (chebPhi i).eval x
  let h : ℝ → ℝ := fun x => ∑' n, c n * (chebPhi n).eval x
  let v : ℕ → ℝ := fun n => (M * Real.sqrt 2) * (1 / ρ) ^ n
  have hv : Summable v := by
    refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left _
    exact (div_lt_one hρ_pos).mpr hρ
  have hv_bound : ∀ n : ℕ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖c n * (chebPhi n).eval x‖ ≤ v n := by
    intro n x hx
    rw [Real.norm_eq_abs, abs_mul]
    calc |c n| * |(chebPhi n).eval x|
        ≤ (M * (1 / ρ) ^ n) * Real.sqrt 2 :=
          mul_le_mul (hc_bound n) (chebPhi_abs_le_on_Icc n hx) (abs_nonneg _) (by positivity)
      _ = v n := by
          dsimp only [v]
          ring
  have hh_cont : ContinuousOn h (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_tsum (fun n => (continuous_const.mul (chebPhi n).continuous).continuousOn)
      hv hv_bound
  have hS_cont : ∀ p : ℕ, Continuous (S p) := fun p =>
    continuous_finset_sum _ fun i _ => continuous_const.mul (chebPhi i).continuous
  have hS_tendsto_h : Tendsto (fun p => ∫ x, (h x - S p x) ^ 2 ∂arcsineMeasure) atTop (𝓝 0) := by
    let B : ℝ := ∑' n, v n
    have hB_nonneg : 0 ≤ B := tsum_nonneg fun n => by
      dsimp only [v]
      positivity
    have hae : ∀ᵐ x ∂arcsineMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [ae_iff]
      exact arcsineMeasure_compl_Icc
    have hmeas : ∀ p : ℕ, AEStronglyMeasurable (fun x => (h x - S p x) ^ 2) arcsineMeasure := by
      intro p
      exact (integrable_arcsineMeasure_of_continuousOn
        ((hh_cont.sub (hS_cont p).continuousOn).pow 2)).aestronglyMeasurable
    have hbound_ae : ∀ p : ℕ, ∀ᵐ x ∂arcsineMeasure, ‖(h x - S p x) ^ 2‖ ≤ (2 * B) ^ 2 := by
      intro p
      filter_upwards [hae] with x hx
      have hsum_x : Summable (fun n => ‖c n * (chebPhi n).eval x‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hv_bound n x hx) hv
      have hS_le : ‖S p x‖ ≤ B := by
        calc ‖∑ i ∈ Finset.range p, c i * (chebPhi i).eval x‖
            ≤ ∑ i ∈ Finset.range p, ‖c i * (chebPhi i).eval x‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range p, v i := Finset.sum_le_sum fun i _ => hv_bound i x hx
          _ ≤ ∑' n, v n := hv.sum_le_tsum (Finset.range p) (fun n _ => by dsimp only [v]; positivity)
      have hh_le : ‖h x‖ ≤ B := by
        calc ‖∑' n, c n * (chebPhi n).eval x‖
            ≤ ∑' n, ‖c n * (chebPhi n).eval x‖ := norm_tsum_le_tsum_norm hsum_x
          _ ≤ ∑' n, v n := hsum_x.tsum_le_tsum (fun n => hv_bound n x hx) hv
      have hdiff_le : |h x - S p x| ≤ 2 * B := by
        rw [← Real.norm_eq_abs]
        calc ‖h x - S p x‖ ≤ ‖h x‖ + ‖S p x‖ := norm_sub_le _ _
          _ ≤ B + B := add_le_add hh_le hS_le
          _ = 2 * B := by ring
      rw [Real.norm_eq_abs, abs_sq, ← sq_abs (h x - S p x)]
      nlinarith [abs_nonneg (h x - S p x)]
    have hlim : ∀ᵐ x ∂arcsineMeasure,
        Tendsto (fun p => (h x - S p x) ^ 2) atTop (𝓝 0) := by
      filter_upwards [hae] with x hx
      have hsum_x : Summable (fun n => c n * (chebPhi n).eval x) :=
        Summable.of_norm_bounded hv (fun n => hv_bound n x hx)
      have h1 : Tendsto (fun p => S p x) atTop (𝓝 (h x)) := hsum_x.hasSum.tendsto_sum_nat
      have h2 : Tendsto (fun p => (h x - S p x) ^ 2) atTop (𝓝 ((h x - h x) ^ 2)) :=
        (tendsto_const_nhds.sub h1).pow 2
      simpa using h2
    have := tendsto_integral_of_dominated_convergence (fun _ => (2 * B) ^ 2) hmeas
      (integrable_const _) hbound_ae hlim
    simpa using this
  have hgh_int : ∫ x, (g x - h x) ^ 2 ∂arcsineMeasure = 0 := by
    apply le_antisymm _ (integral_nonneg fun _ => sq_nonneg _)
    have hle : ∀ p : ℕ, ∫ x, (g x - h x) ^ 2 ∂arcsineMeasure ≤
        2 * ∫ x, (g x - S p x) ^ 2 ∂arcsineMeasure +
          2 * ∫ x, (h x - S p x) ^ 2 ∂arcsineMeasure := by
      intro p
      have hpt : ∀ x : ℝ, (g x - h x) ^ 2 ≤ 2 * (g x - S p x) ^ 2 + 2 * (h x - S p x) ^ 2 := by
        intro x
        nlinarith [sq_nonneg ((g x - S p x) + (h x - S p x))]
      have hint_gh : Integrable (fun x => (g x - h x) ^ 2) arcsineMeasure :=
        integrable_arcsineMeasure_of_continuousOn
          (ContinuousOn.pow (hg_cont.continuousOn.sub hh_cont) 2)
      have hint_gS : Integrable (fun x => (g x - S p x) ^ 2) arcsineMeasure :=
        integrable_arcsineMeasure_of_continuous
          (Continuous.pow (hg_cont.sub (hS_cont p)) 2)
      have hint_hS : Integrable (fun x => (h x - S p x) ^ 2) arcsineMeasure :=
        integrable_arcsineMeasure_of_continuousOn
          (ContinuousOn.pow (hh_cont.sub (hS_cont p).continuousOn) 2)
      have hint_2gS : Integrable (fun x => 2 * (g x - S p x) ^ 2) arcsineMeasure :=
        hint_gS.const_mul 2
      have hint_2hS : Integrable (fun x => 2 * (h x - S p x) ^ 2) arcsineMeasure :=
        hint_hS.const_mul 2
      have hint_rhs : Integrable (fun x => 2 * (g x - S p x) ^ 2 + 2 * (h x - S p x) ^ 2) arcsineMeasure :=
        hint_2gS.add hint_2hS
      calc ∫ x, (g x - h x) ^ 2 ∂arcsineMeasure
          ≤ ∫ x, (2 * (g x - S p x) ^ 2 + 2 * (h x - S p x) ^ 2) ∂arcsineMeasure :=
            integral_mono hint_gh hint_rhs hpt
        _ = (∫ x, 2 * (g x - S p x) ^ 2 ∂arcsineMeasure) +
              (∫ x, 2 * (h x - S p x) ^ 2 ∂arcsineMeasure) :=
            integral_add hint_2gS hint_2hS
        _ = 2 * ∫ x, (g x - S p x) ^ 2 ∂arcsineMeasure +
              2 * ∫ x, (h x - S p x) ^ 2 ∂arcsineMeasure := by
            rw [integral_const_mul, integral_const_mul]
    have hlim_rhs : Tendsto (fun p => 2 * ∫ x, (g x - S p x) ^ 2 ∂arcsineMeasure +
        2 * ∫ x, (h x - S p x) ^ 2 ∂arcsineMeasure) atTop (𝓝 0) := by
      simpa using (hS_tendsto_g.const_mul 2).add (hS_tendsto_h.const_mul 2)
    exact ge_of_tendsto' hlim_rhs hle
  rw [integral_arcsineMeasure] at hgh_int
  have htheta_int : ∫ θ in Set.Ioo 0 Real.pi, (g (Real.cos θ) - h (Real.cos θ)) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hgh_int with hpi | h0
    · exact absurd hpi (inv_ne_zero Real.pi_ne_zero)
    · exact h0
  have hcont_theta : ContinuousOn (fun θ => (g (Real.cos θ) - h (Real.cos θ)) ^ 2)
      (Set.Icc 0 Real.pi) := by
    have hmaps : Set.MapsTo Real.cos (Set.Icc 0 Real.pi) (Set.Icc (-1 : ℝ) 1) :=
      fun θ _ => ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    exact ((hg_cont.continuousOn.comp Real.continuous_cos.continuousOn hmaps).sub
      (hh_cont.comp Real.continuous_cos.continuousOn hmaps)).pow 2
  have hint_theta : IntegrableOn (fun θ => (g (Real.cos θ) - h (Real.cos θ)) ^ 2)
      (Set.Ioo 0 Real.pi) volume :=
    (hcont_theta.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hae_zero : (fun θ => (g (Real.cos θ) - h (Real.cos θ)) ^ 2) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_theta).mp htheta_int
  have htheta_zero : ∀ θ ∈ Set.Ioo 0 Real.pi, (g (Real.cos θ) - h (Real.cos θ)) ^ 2 = 0 := by
    intro θ hθ
    by_contra hne
    have hopen_set : IsOpen {t ∈ Set.Ioo 0 Real.pi | (g (Real.cos t) - h (Real.cos t)) ^ 2 ≠ 0} := by
      have hcont_open : ContinuousOn (fun t => (g (Real.cos t) - h (Real.cos t)) ^ 2) (Set.Ioo 0 Real.pi) :=
        hcont_theta.mono Set.Ioo_subset_Icc_self
      exact hcont_open.isOpen_inter_preimage isOpen_Ioo isOpen_ne
    have hpos : 0 < volume {t ∈ Set.Ioo 0 Real.pi | (g (Real.cos t) - h (Real.cos t)) ^ 2 ≠ 0} :=
      hopen_set.measure_pos volume ⟨θ, hθ, hne⟩
    have hzero_meas : volume {t ∈ Set.Ioo 0 Real.pi | (g (Real.cos t) - h (Real.cos t)) ^ 2 ≠ 0} = 0 := by
      have h1 : (volume.restrict (Set.Ioo 0 Real.pi)) {t | (g (Real.cos t) - h (Real.cos t)) ^ 2 ≠ 0} = 0 :=
        ae_iff.mp hae_zero
      rw [Measure.restrict_apply' measurableSet_Ioo] at h1
      convert h1 using 2
      ext t
      simp [and_comm]
    exact hpos.ne' hzero_meas
  intro x hx
  rw [← cos_image_Ioo_zero_pi] at hx
  rcases hx with ⟨θ, hθ, rfl⟩
  have hsq0 := htheta_zero θ hθ
  linarith [sq_eq_zero_iff.mp hsq0]

lemma no_exponential_decay_expNegInvGlue :
    ∀ C r : ℝ, 1 < r → ¬ ∀ p : ℕ,
      ∫ x, (expNegInvGlue x - ∑ i ∈ Finset.range p,
        (∫ y, expNegInvGlue y * (chebPhi i).eval y ∂arcsineMeasure) *
          (chebPhi i).eval x) ^ 2 ∂arcsineMeasure ≤ C * (1 / r) ^ p := by
  intro C r hr hbound
  have hg_cont : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := (0 : ℕ))).continuous
  let c : ℕ → ℝ := fun i => ∫ y, expNegInvGlue y * (chebPhi i).eval y ∂arcsineMeasure
  have hC : 0 ≤ C := by
    have h0 := hbound 0
    simp only [pow_zero, mul_one] at h0
    exact le_trans (integral_nonneg fun _ => sq_nonneg _) h0
  let ρ : ℝ := Real.sqrt r
  have hρ : 1 < ρ := by
    dsimp only [ρ]
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hr
  have hρ_pos : 0 < ρ := by linarith
  have hc_bound : ∀ p : ℕ, |c p| ≤ Real.sqrt C * (1 / ρ) ^ p := by
    intro p
    have h1 : (c p) ^ 2 ≤ C * (1 / r) ^ p := (bessel_sq_le expNegInvGlue hg_cont p).trans (hbound p)
    have h2 : (Real.sqrt C * (1 / ρ) ^ p) ^ 2 = C * (1 / r) ^ p := by
      dsimp only [ρ]
      rw [mul_pow, Real.sq_sqrt hC, one_div, one_div, inv_pow, inv_pow, ← pow_mul, mul_comm p 2,
        pow_mul, Real.sq_sqrt (by linarith : 0 ≤ r)]
      rw [inv_pow]
    rw [← h2] at h1
    have h3 : |c p| ≤ |Real.sqrt C * (1 / ρ) ^ p| := sq_le_sq.mp h1
    rwa [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg C) (pow_nonneg (div_nonneg zero_le_one hρ_pos.le) p))] at h3
  let R : ℝ := (1 + ρ) / 2
  have hR1 : 1 < R := by dsimp only [R]; linarith
  have hRρ : R < ρ := by dsimp only [R]; linarith
  let δ : ℝ := min 1 ((R ^ 2 - 1) / (2 * R))
  have hδ_pos : 0 < δ := by
    apply lt_min zero_lt_one
    have : 0 < R ^ 2 - 1 := by nlinarith
    positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδR : δ ≤ (R ^ 2 - 1) / (2 * R) := min_le_right _ _
  let F : ℂ → ℂ := fun z => ∑' n, (c n : ℂ) * Polynomial.aeval z (chebPhi n)
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) δ) :=
    cheb_series_analyticOnNhd c (Real.sqrt_nonneg C) hρ_pos hR1 hRρ hδR hc_bound
  have hS_tendsto_g : Tendsto
      (fun p => ∫ x, (expNegInvGlue x - ∑ i ∈ Finset.range p, c i * (chebPhi i).eval x) ^ 2 ∂arcsineMeasure)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun p => integral_nonneg fun _ => sq_nonneg _) hbound ?_
    have h1 : Tendsto (fun p : ℕ => (1 / r) ^ p) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one (by linarith)).mpr hr)
    simpa using h1.const_mul C
  have hgh_eq : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, expNegInvGlue x = ∑' n, c n * (chebPhi n).eval x :=
    eq_tsum_on_Ioo_of_l2_tendsto expNegInvGlue hg_cont c (Real.sqrt_nonneg C) hρ hc_bound hS_tendsto_g
  have hF_real : ∀ x ∈ Set.Ioo (-δ) δ, F (x : ℂ) = (expNegInvGlue x : ℂ) := by
    intro x hx
    have hx1 : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hgh_eq x hx1]
    dsimp only [F]
    rw [Complex.ofReal_tsum]
    congr 1
    ext n
    rw [Complex.ofReal_mul]
    congr 1
    exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval x (chebPhi n)
  have hF_zero : Set.EqOn F 0 (Metric.ball (0 : ℂ) δ) := by
    refine hF_an.eqOn_zero_of_preconnected_of_mem_closure
      (convex_ball (0 : ℂ) δ).isPreconnected (Metric.mem_ball_self hδ_pos) ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := -min (δ / 2) (ε / 2)
    have hm_pos : 0 < min (δ / 2) (ε / 2) := lt_min (half_pos hδ_pos) (half_pos hε)
    refine ⟨(t : ℂ), ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · have ht_mem : t ∈ Set.Ioo (-δ) δ := by
          constructor
          · dsimp only [t]
            linarith [min_le_left (δ / 2) (ε / 2)]
          · dsimp only [t]
            linarith
        have ht_le : t ≤ 0 := by
          dsimp only [t]
          linarith
        rw [Set.mem_setOf_eq, hF_real t ht_mem, expNegInvGlue.zero_of_nonpos ht_le,
          Complex.ofReal_zero]
      · simp only [Set.mem_singleton_iff, Complex.ofReal_eq_zero, t, neg_eq_zero]
        exact hm_pos.ne'
    · rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs]
      dsimp only [t]
      rw [abs_neg, abs_of_pos hm_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  have hmem : ((δ / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ_pos)]
    linarith
  have hval0 : F ((δ / 2 : ℝ) : ℂ) = 0 := hF_zero hmem
  rw [hF_real (δ / 2) ⟨by linarith, by linarith⟩, Complex.ofReal_eq_zero] at hval0
  exact (expNegInvGlue.pos_of_pos (half_pos hδ_pos)).ne' hval0

end OMA.P_mo_297770

theorem OMA.solution : type_of% @OMA.S_mo_297770.main := by
  refine ⟨OMA.P_mo_297770.arcsineMeasure, OMA.P_mo_297770.chebPhi,
    OMA.P_mo_297770.isProbabilityMeasure_arcsineMeasure,
    OMA.P_mo_297770.arcsineMeasure_ac,
    OMA.P_mo_297770.arcsineMeasure_compl_Icc,
    OMA.P_mo_297770.chebPhi_natDegree,
    OMA.P_mo_297770.chebPhi_orthonormal,
    expNegInvGlue,
    fun m => expNegInvGlue.contDiff,
    OMA.P_mo_297770.no_exponential_decay_expNegInvGlue⟩
