import OMAStatements.S_mo_457951

open MeasureTheory ProbabilityTheory
open scoped unitInterval Topology

namespace OMA.P_mo_457951

open OMA.S_mo_457951

/-- Rotate two independent copies and differentiate the resulting expectation at zero. -/
lemma rotation_ibp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] (hcenter : (∫ x, x ∂μ) = 0)
    (L : E →L[ℝ] ℝ) (g : E → ℝ) (hg : ContDiff ℝ 1 g)
    (B : ℝ) (hB : 0 ≤ B) (hgB : ∀ x, ‖g x‖ ≤ B)
    (hDB : ∀ x, ‖fderiv ℝ g x‖ ≤ B) :
    (∫ x, L x * g x ∂μ) = ∫ x, fderiv ℝ g x (∫ y, L y • y ∂μ) ∂μ := by
  let ν := μ.prod μ
  let R (θ : ℝ) (p : E × E) : E := Real.cos θ • p.1 + Real.sin θ • p.2
  let V (θ : ℝ) (p : E × E) : E := -Real.sin θ • p.1 + Real.cos θ • p.2
  let F (θ : ℝ) (p : E × E) : ℝ := g (R θ p) * L p.2
  let D (θ : ℝ) (p : E × E) : ℝ := fderiv ℝ g (R θ p) (V θ p) * L p.2
  have hL : MemLp L 2 μ := IsGaussian.memLp_dual μ L 2 (by norm_num)
  have hX : MemLp (fun p : E × E ↦ p.1) 2 ν :=
    (IsGaussian.memLp_two_id (μ := μ)).comp_measurePreserving measurePreserving_fst
  have hY : MemLp (fun p : E × E ↦ p.2) 2 ν :=
    (IsGaussian.memLp_two_id (μ := μ)).comp_measurePreserving measurePreserving_snd
  have hL1 : MemLp (fun p : E × E ↦ L p.1) 2 ν :=
    hL.comp_measurePreserving measurePreserving_fst
  have hL2 : MemLp (fun p : E × E ↦ L p.2) 2 ν :=
    hL.comp_measurePreserving measurePreserving_snd
  have hFc (θ : ℝ) : Continuous (F θ) := by
    dsimp [F, R]
    fun_prop
  have hDc (θ : ℝ) : Continuous (D θ) := by
    have hgc : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
    dsimp [D, R, V]
    fun_prop
  have hFint (θ : ℝ) : Integrable (F θ) ν := by
    refine ((hL2.integrable (by norm_num)).norm.const_mul B).mono'
      (hFc θ).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    dsimp [F]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hgB _) (abs_nonneg _)
  have hdom : Integrable
      (fun p : E × E ↦ B * (‖p.1‖ + ‖p.2‖) * ‖L p.2‖) ν := by
    have hm : MemLp (fun p : E × E ↦ (‖p.1‖ + ‖p.2‖) * ‖L p.2‖) 1 ν :=
      hL2.norm.mul' (hX.norm.add hY.norm)
    simpa only [mul_assoc] using (memLp_one_iff_integrable.mp hm).const_mul B
  have hbound (θ : ℝ) (p : E × E) :
      ‖D θ p‖ ≤ B * (‖p.1‖ + ‖p.2‖) * ‖L p.2‖ := by
    have hv : ‖V θ p‖ ≤ ‖p.1‖ + ‖p.2‖ := by
      dsimp [V]
      calc
        _ ≤ ‖(-Real.sin θ) • p.1‖ + ‖Real.cos θ • p.2‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
          exact add_le_add
            (by simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (norm_nonneg p.1))
            (by simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (norm_nonneg p.2))
    dsimp [D]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      (((fderiv ℝ g (R θ p)).le_opNorm (V θ p)).trans
        (mul_le_mul (hDB _) hv (norm_nonneg _) hB)) (abs_nonneg _)
  have hdiff (θ : ℝ) (p : E × E) : HasDerivAt (fun a ↦ F a p) (D θ p) θ := by
    have hr : HasDerivAt (fun a ↦ R a p) (V θ p) θ :=
      ((Real.hasDerivAt_cos θ).smul_const p.1).add
        ((Real.hasDerivAt_sin θ).smul_const p.2)
    have hg' := (hg.differentiable (by norm_num) (R θ p)).hasFDerivAt
    exact (hg'.comp_hasDerivAt θ hr).mul_const (L p.2)
  obtain ⟨hDint, hθ⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.univ) (x₀ := 0) (F := F) (F' := D) (μ := ν) (by simp)
      (Filter.Eventually.of_forall fun θ ↦ (hFc θ).aestronglyMeasurable)
      (hFint 0) (hDc 0).aestronglyMeasurable
      (ae_of_all _ fun p θ _ ↦ hbound θ p) hdom
      (ae_of_all _ fun p θ _ ↦ hdiff θ p)
  let A (p : E × E) := g p.1 * L p.1
  let C (p : E × E) := g p.1 * L p.2
  have hA : Integrable A ν := by
    refine ((hL1.integrable (by norm_num)).norm.const_mul B).mono'
      (by dsimp [A]; fun_prop) (ae_of_all _ fun p ↦ ?_)
    dsimp [A]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hgB _) (abs_nonneg _)
  have hC : Integrable C ν := by
    simpa [C, F, R] using hFint 0
  have hrot (θ : ℝ) :
      (∫ p, F θ p ∂ν) =
        Real.sin θ * (∫ p, A p ∂ν) + Real.cos θ * (∫ p, C p ∂ν) := by
    let T (p : E × E) := Real.sin θ * A p + Real.cos θ * C p
    let rot : (E × E) →L[ℝ] E × E := ContinuousLinearMap.rotation θ
    have hT : Integrable T ν := (hA.const_mul _).add (hC.const_mul _)
    have hmap : ν.map rot = ν := IsGaussian.map_rotation_eq_self hcenter θ
    calc
      _ = ∫ p, T (rot p) ∂ν := by
        apply integral_congr_ae
        filter_upwards with p
        dsimp [T, rot, A, C, F, R]
        rw [ContinuousLinearMap.rotation_apply]
        dsimp
        simp only [map_add, map_smul, smul_eq_mul]
        linear_combination -(g (Real.cos θ • p.1 + Real.sin θ • p.2) * L p.2) *
          Real.cos_sq_add_sin_sq θ
      _ = ∫ p, T p ∂ν := by
        rw [← integral_map rot.continuous.measurable.aemeasurable, hmap]
        simpa [hmap] using hT.aestronglyMeasurable
      _ = _ := by
        dsimp [T]
        rw [integral_add (hA.const_mul _) (hC.const_mul _)]
        simp only [integral_const_mul]
  have hθ' : HasDerivAt (fun θ ↦ ∫ p, F θ p ∂ν) (∫ p, A p ∂ν) 0 := by
    simp_rw [hrot]
    simpa using ((Real.hasDerivAt_sin 0).mul_const (∫ p, A p ∂ν)).fun_add
      ((Real.hasDerivAt_cos 0).mul_const (∫ p, C p ∂ν))
  have hderiv := hθ'.unique hθ
  have hAeq : (∫ p, A p ∂ν) = ∫ x, L x * g x ∂μ := by
    rw [integral_prod A hA]
    simp [A, mul_comm]
  have hmoment : Integrable (fun y : E ↦ L y • y) μ :=
    memLp_one_iff_integrable.mp ((IsGaussian.memLp_two_id (μ := μ)).smul hL)
  rw [← hAeq, hderiv, integral_prod (D 0) hDint]
  apply integral_congr_ae
  filter_upwards with x
  have hcomm := (fderiv ℝ g x).integral_comp_comm hmoment
  simpa [D, R, V, map_smul, smul_eq_mul, mul_comm] using hcomm

lemma kernel_ibp (μ : Measure Path) [IsGaussian μ]
    (hcenter : (∫ x, x ∂μ) = 0)
    (g : Path → ℝ) (hg : ContDiff ℝ 1 g)
    (k : Path × I → ℝ) (hk : Continuous k)
    (B : ℝ) (hB : 0 ≤ B) (hgB : ∀ x, ‖g x‖ ≤ B)
    (hDB : ∀ x, ‖fderiv ℝ g x‖ ≤ B) (hkB : ∀ p, ‖k p‖ ≤ B)
    (hdensity : ∀ x h, fderiv ℝ g x h = ∫ s : I, k (x, s) * h s)
    (t : I) :
    (∫ x, x t * g x ∂μ) =
      ∫ s : I, covariance (fun x : Path ↦ x t) (fun x : Path ↦ x s) μ *
        (∫ x, k (x, s) ∂μ) := by
  let ev (s : I) : Path →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ s
  let v : Path := ∫ y : Path, ev t y • y ∂μ
  have hev (s : I) : ∫ y, ev s y ∂μ = 0 := by
    rw [IsGaussian.integral_dual, hcenter, map_zero]
  have hLp (s : I) : MemLp (ev s) 2 μ := IsGaussian.memLp_dual μ (ev s) 2 (by norm_num)
  have hmoment : Integrable (fun y : Path ↦ ev t y • y) μ :=
    memLp_one_iff_integrable.mp ((IsGaussian.memLp_two_id (μ := μ)).smul (hLp t))
  -- The covariance section is a continuous path given by a Bochner integral.
  have hcov (s : I) :
      v s = covariance (fun x : Path ↦ x t) (fun x : Path ↦ x s) μ := by
    change ev s v = covariance (ev t) (ev s) μ
    rw [covariance_eq_sub (hLp t) (hLp s), hev t, zero_mul, sub_zero]
    have hcomm := (ev s).integral_comp_comm hmoment
    simpa [v, map_smul, smul_eq_mul, Pi.mul_def] using hcomm.symm
  have hmain := rotation_ibp μ hcenter (ev t) g hg B hB hgB hDB
  change (∫ x, x t * g x ∂μ) = (∫ x, fderiv ℝ g x v ∂μ) at hmain
  simp_rw [hmain, hdensity, ← hcov]
  let K (p : Path × I) : ℝ := k p * v p.2
  have hK : Integrable K (μ.prod volume) := by
    refine (integrable_const (B * ‖v‖)).mono' (by dsimp [K]; fun_prop)
      (ae_of_all _ fun p ↦ ?_)
    dsimp [K]
    rw [abs_mul]
    exact mul_le_mul (hkB _) (v.norm_coe_le_norm p.2) (abs_nonneg _) hB
  rw [integral_integral_swap hK]
  apply integral_congr_ae
  filter_upwards with s
  rw [integral_mul_const, mul_comm]

end OMA.P_mo_457951

theorem OMA.solution : type_of% @OMA.S_mo_457951.main :=
  @OMA.P_mo_457951.kernel_ibp
