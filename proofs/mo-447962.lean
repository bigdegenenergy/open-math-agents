import OMAStatements.S_mo_447962
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Fin.Tuple.Sort

open OMA.S_mo_447962
open MeasureTheory Set Polynomial
open scoped BigOperators ENNReal

namespace OMA.P_mo_447962

/-! ### Section 1: Standard Gaussian density and spherical projection -/

noncomputable def gaussDensity (d : ℕ) (x : Space d) : ℝ :=
  Real.exp (-(‖x‖ ^ 2) / 2) / (2 * Real.pi) ^ (((d + 1 : ℕ) : ℝ) / 2)

noncomputable def gauss1D (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / 2) / Real.sqrt (2 * Real.pi)

lemma gauss1D_nonneg (x : ℝ) : 0 ≤ gauss1D x := by
  unfold gauss1D
  positivity

lemma gaussDensity_nonneg (d : ℕ) (x : Space d) : 0 ≤ gaussDensity d x := by
  unfold gaussDensity
  positivity

lemma integrable_gauss1D : Integrable gauss1D volume := by
  have h : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have h2 : gauss1D = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    ext x
    unfold gauss1D
    ring_nf
  rw [h2]
  exact h.const_mul _

lemma integral_gauss1D : ∫ x : ℝ, gauss1D x = 1 := by
  have h2 : gauss1D = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    ext x
    unfold gauss1D
    ring_nf
  rw [h2, integral_const_mul, integral_gaussian]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : Real.sqrt (Real.pi / (1 / 2 : ℝ)) = Real.sqrt (2 * Real.pi) := by
    congr 1
    ring
  rw [hsqrt, inv_mul_cancel₀]
  exact Real.sqrt_ne_zero'.mpr (by positivity)

lemma gaussDensity_eq_prod (d : ℕ) (x : Space d) :
    gaussDensity d x = ∏ i : Fin (d + 1), gauss1D (x i) := by
  unfold gaussDensity gauss1D
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_sum]
  have hnorm : ‖x‖ ^ 2 = ∑ i : Fin (d + 1), (x i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    congr 1
    ext i
    rw [Real.norm_eq_abs, sq_abs]
  have hexp : ∑ i : Fin (d + 1), -((x i) ^ 2) / 2 = -(‖x‖ ^ 2) / 2 := by
    rw [hnorm, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  have hden : Real.sqrt (2 * Real.pi) ^ (d + 1) = (2 * Real.pi) ^ (((d + 1 : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [hexp, hden]

lemma integrable_gaussDensity (d : ℕ) : Integrable (gaussDensity d) (volume : Measure (Space d)) := by
  have hmp := PiLp.volume_preserving_ofLp (Fin (d + 1))
  have hprod : Integrable (fun y : Fin (d + 1) → ℝ => ∏ i : Fin (d + 1), gauss1D (y i)) volume :=
    Integrable.fintype_prod (fun _ => integrable_gauss1D)
  have hcomp := hmp.integrable_comp_of_integrable hprod
  refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_)
  exact (gaussDensity_eq_prod d x).symm

lemma integral_gaussDensity (d : ℕ) : ∫ x : Space d, gaussDensity d x = 1 := by
  have hmp := PiLp.volume_preserving_ofLp (Fin (d + 1))
  have h1 := hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm.measurableEmbedding
    (fun y : Fin (d + 1) → ℝ => ∏ i : Fin (d + 1), gauss1D (y i))
  simp_rw [gaussDensity_eq_prod]
  exact h1.trans (by rw [integral_fintype_prod_volume_eq_pow, integral_gauss1D, one_pow])

noncomputable def cone (d : ℕ) (A : Set (UnitSphere d)) : Set (Space d) :=
  {x : Space d | ∃ hx : x ≠ 0,
    (⟨‖x‖⁻¹ • x, by simp [Metric.mem_sphere, norm_smul, hx]⟩ : UnitSphere d) ∈ A}

lemma cone_eq_image_homeomorph (d : ℕ) (A : Set (UnitSphere d)) :
    cone d A = Subtype.val '' ((homeomorphUnitSphereProd (Space d)).symm '' (A ×ˢ Set.univ)) := by
  ext x
  constructor
  · rintro ⟨hx, hmem⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    refine ⟨(⟨‖x‖⁻¹ • x, by simp [Metric.mem_sphere, norm_smul, hx]⟩, ⟨‖x‖, norm_pos_iff.mpr hx⟩),
      ⟨hmem, trivial⟩, ?_⟩
    ext
    simp [homeomorphUnitSphereProd_symm_apply_coe, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
  · rintro ⟨⟨y, hy⟩, ⟨⟨⟨u, hu⟩, ⟨r, hr⟩⟩, ⟨hmem, _⟩, hyeq⟩, rfl⟩
    have hval : y = r • u := by
      have := congrArg Subtype.val hyeq
      simpa [homeomorphUnitSphereProd_symm_apply_coe] using this.symm
    have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
    have hr0 : 0 < r := hr
    have hnorm : ‖y‖ = r := by
      rw [hval, norm_smul, hu1, mul_one, Real.norm_of_nonneg hr0.le]
    refine ⟨hy, ?_⟩
    convert hmem using 1
    apply Subtype.ext
    change ‖y‖⁻¹ • y = u
    rw [hnorm, hval, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]

lemma integral_gaussDensity_cone (d : ℕ) {A : Set (UnitSphere d)} (hA : MeasurableSet A) :
    ∫ x in cone d A, gaussDensity d x = (uniformSphere d A).toReal := by
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (Space d))
  have hsub_emb : MeasurableEmbedding (Subtype.val : {x : Space d // x ≠ 0} → Space d) :=
    MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : Space d)).compl
  let radial : Ioi (0 : ℝ) → ℝ≥0∞ := fun r =>
    ENNReal.ofReal (Real.exp (-(r.1 ^ 2) / 2) / (2 * Real.pi) ^ (((d + 1 : ℕ) : ℝ) / 2))
  have hradial_meas : Measurable radial := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact ((Real.continuous_exp.comp (((continuous_subtype_val.pow 2).neg).div_const 2)).div_const _).measurable
  have hmeas_g : Measurable (fun x : Space d => ENNReal.ofReal (gaussDensity d x)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact ((Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const 2)).div_const _).measurable
  have hlin_cone : ∀ S : Set (UnitSphere d), MeasurableSet S →
      ∫⁻ x in cone d S, ENNReal.ofReal (gaussDensity d x) =
        surface d S * ∫⁻ r, radial r ∂(Measure.volumeIoiPow (Module.finrank ℝ (Space d) - 1)) := by
    intro S hS
    rw [cone_eq_image_homeomorph]
    set T : Set {x : Space d // x ≠ 0} := (homeomorphUnitSphereProd (Space d)).symm '' (S ×ˢ Set.univ)
    have hT : MeasurableSet T :=
      (homeomorphUnitSphereProd (Space d)).symm.measurableEmbedding.measurableSet_image.mpr
        (hS.prod MeasurableSet.univ)
    have h1 : ∫⁻ y in T, ENNReal.ofReal (gaussDensity d y.val) ∂(volume.comap Subtype.val) =
        ∫⁻ p in S ×ˢ Set.univ, radial p.2 ∂((surface d).prod (Measure.volumeIoiPow (Module.finrank ℝ (Space d) - 1))) := by
      have hmp_symm : MeasurePreserving (homeomorphUnitSphereProd (Space d)).symm
          ((surface d).prod (Measure.volumeIoiPow (Module.finrank ℝ (Space d) - 1)))
          (volume.comap Subtype.val) :=
        hmp.symm (homeomorphUnitSphereProd (Space d)).toMeasurableEquiv
      rw [← lintegral_indicator hT, ← lintegral_indicator (hS.prod MeasurableSet.univ)]
      refine (hmp_symm.lintegral_comp
        ((hmeas_g.comp continuous_subtype_val.measurable).indicator hT)).symm.trans ?_
      congr 1
      ext ⟨⟨u, hu⟩, ⟨r, hr⟩⟩
      have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
      have hnorm : ‖((homeomorphUnitSphereProd (Space d)).symm (⟨u, hu⟩, ⟨r, hr⟩)).val‖ = r := by
        simp [homeomorphUnitSphereProd_symm_apply_coe, norm_smul, hu1, Real.norm_of_nonneg (le_of_lt hr)]
      by_cases hp : (⟨u, hu⟩ : UnitSphere d) ∈ S
      · have hmemT : (homeomorphUnitSphereProd (Space d)).symm (⟨u, hu⟩, ⟨r, hr⟩) ∈ T :=
          ⟨(⟨u, hu⟩, ⟨r, hr⟩), ⟨hp, trivial⟩, rfl⟩
        simp [hp, Set.indicator_of_mem hmemT, gaussDensity, radial, norm_smul, hu1,
          Real.norm_of_nonneg (le_of_lt hr)]
      · have hnotT : (homeomorphUnitSphereProd (Space d)).symm (⟨u, hu⟩, ⟨r, hr⟩) ∉ T := by
          rintro ⟨q, ⟨hqS, _⟩, hqeq⟩
          have hfst : q.1 = ⟨u, hu⟩ := congrArg Prod.fst ((homeomorphUnitSphereProd (Space d)).symm.injective hqeq)
          exact hp (hfst ▸ hqS)
        simp [hp, Set.indicator_of_notMem hnotT]
    have h2 : ∫⁻ x in Subtype.val '' T, ENNReal.ofReal (gaussDensity d x) =
        ∫⁻ y in T, ENNReal.ofReal (gaussDensity d y.val) ∂(volume.comap Subtype.val) := by
      rw [← lintegral_indicator (hsub_emb.measurableSet_image.mpr hT)]
      have hrestrict : ∫⁻ x, (Subtype.val '' T).indicator (fun x => ENNReal.ofReal (gaussDensity d x)) x =
          ∫⁻ x in ({0} : Set (Space d))ᶜ, (Subtype.val '' T).indicator (fun x => ENNReal.ofReal (gaussDensity d x)) x := by
        rw [← lintegral_indicator (measurableSet_singleton (0 : Space d)).compl]
        congr 1; ext x
        by_cases hx : x ∈ Subtype.val '' T
        · have hx0 : x ∈ ({0} : Set (Space d))ᶜ := by rcases hx with ⟨⟨y, hy⟩, _, rfl⟩; exact hy
          simp [hx, hx0]
        · by_cases hx0 : x ∈ ({0} : Set (Space d))ᶜ <;> simp [hx, hx0]
      rw [hrestrict, ← map_comap_subtype_coe (measurableSet_singleton (0 : Space d)).compl,
        lintegral_map (hmeas_g.indicator (hsub_emb.measurableSet_image.mpr hT))
          continuous_subtype_val.measurable,
        ← lintegral_indicator hT]
      congr 1; ext ⟨y, hy0⟩
      by_cases hy : (⟨y, hy0⟩ : {x : Space d // x ≠ 0}) ∈ T
      · have hmem : y ∈ Subtype.val '' T := ⟨⟨y, hy0⟩, hy, rfl⟩
        exact (Set.indicator_of_mem hmem (fun x => ENNReal.ofReal (gaussDensity d x))).trans
          (Set.indicator_of_mem hy (fun z : {x : Space d // x ≠ 0} => ENNReal.ofReal (gaussDensity d z.val))).symm
      · have hnot : y ∉ Subtype.val '' T := fun ⟨⟨z, hz0⟩, hz, hzy⟩ => hy (by subst hzy; exact hz)
        exact (Set.indicator_of_notMem hnot (fun x => ENNReal.ofReal (gaussDensity d x))).trans
          (Set.indicator_of_notMem hy (fun z : {x : Space d // x ≠ 0} => ENNReal.ofReal (gaussDensity d z.val))).symm
    haveI : IsFiniteMeasure (surface d) :=
      inferInstanceAs (IsFiniteMeasure (volume : Measure (Space d)).toSphere)
    change ∫⁻ x in Subtype.val '' T, ENNReal.ofReal (gaussDensity d x) = _
    rw [h2, h1, ← Measure.restrict_prod_eq_prod_univ,
      lintegral_prod (fun p : UnitSphere d × Ioi (0 : ℝ) => radial p.2)
        (hradial_meas.comp measurable_snd).aemeasurable]
    dsimp only
    rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
  have huniv_cone : cone d Set.univ = ({0} : Set (Space d))ᶜ := by
    ext x
    simp [cone]
  have huniv_lin : ∫⁻ x in cone d Set.univ, ENNReal.ofReal (gaussDensity d x) = 1 := by
    have hcompl_ae : (({0} : Set (Space d))ᶜ : Set (Space d)) =ᵐ[volume] Set.univ := by
      rw [ae_eq_univ, compl_compl]
      exact measure_singleton (0 : Space d)
    rw [huniv_cone, setLIntegral_congr hcompl_ae, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussDensity d)
      (Filter.Eventually.of_forall (gaussDensity_nonneg d)), integral_gaussDensity, ENNReal.ofReal_one]
  have hprod_univ := hlin_cone Set.univ MeasurableSet.univ
  rw [huniv_lin] at hprod_univ
  have hsurf_ne_zero : surface d Set.univ ≠ 0 := by
    haveI : Nontrivial (Space d) := by
      refine ⟨⟨EuclideanSpace.single 0 1, 0, ?_⟩⟩
      intro h
      have := congrFun (congrArg WithLp.ofLp h) 0
      simp at this
    exact mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero (μ := (volume : Measure (Space d))))
  have hsurf_ne_top : surface d Set.univ ≠ ⊤ :=
    measure_ne_top ((volume : Measure (Space d)).toSphere) Set.univ
  have hC : ∫⁻ r, radial r ∂(Measure.volumeIoiPow (Module.finrank ℝ (Space d) - 1)) =
      (surface d Set.univ)⁻¹ := by
    have hmul : surface d Set.univ *
        ∫⁻ r, radial r ∂(Measure.volumeIoiPow (Module.finrank ℝ (Space d) - 1)) = 1 :=
      hprod_univ.symm
    calc ∫⁻ r, radial r ∂(Measure.volumeIoiPow (Module.finrank ℝ (Space d) - 1))
        = (surface d Set.univ)⁻¹ * (surface d Set.univ *
            ∫⁻ r, radial r ∂(Measure.volumeIoiPow (Module.finrank ℝ (Space d) - 1))) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hsurf_ne_zero hsurf_ne_top, one_mul]
      _ = (surface d Set.univ)⁻¹ := by rw [hmul, mul_one]
  have hlinA := hlin_cone A hA
  rw [hC, mul_comm] at hlinA
  have hunif : uniformSphere d A = (surface d Set.univ)⁻¹ * surface d A := by
    simp [uniformSphere, Measure.smul_apply, smul_eq_mul]
  rw [← hunif] at hlinA
  have hintA : IntegrableOn (gaussDensity d) (cone d A) volume :=
    (integrable_gaussDensity d).integrableOn
  rw [← ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall (gaussDensity_nonneg d))),
    ofReal_integral_eq_lintegral_ofReal hintA (Filter.Eventually.of_forall (gaussDensity_nonneg d)), hlinA]

/-! ### Section 2: Polynomial factorization, rootCount, and measurability -/

noncomputable def polyOfVec (d : ℕ) (x : Space d) : Polynomial ℝ :=
  ∑ i : Fin (d + 1), Polynomial.monomial (i : ℕ) (x i)

lemma polyOfVec_coeff (d : ℕ) (x : Space d) (n : ℕ) :
    (polyOfVec d x).coeff n = if h : n < d + 1 then x ⟨n, h⟩ else 0 := by
  unfold polyOfVec
  rw [finset_sum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp [coeff_monomial]
    · intro b _ hb
      have hne : (b : ℕ) ≠ n := fun heq => hb (Fin.ext heq)
      simp [coeff_monomial, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hne : (b : ℕ) ≠ n := fun heq => h (heq ▸ b.isLt)
    simp [coeff_monomial, hne]

lemma polyOfVec_eq_zero_iff (d : ℕ) (x : Space d) : polyOfVec d x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have := congrArg (fun p => p.coeff (i : ℕ)) h
    simpa [polyOfVec_coeff, i.isLt] using this
  · rintro rfl
    simp [polyOfVec]

lemma polyOfVec_smul (d : ℕ) (r : ℝ) (x : Space d) :
    polyOfVec d (r • x) = C r * polyOfVec d x := by
  ext n
  rw [polyOfVec_coeff, coeff_C_mul, polyOfVec_coeff]
  split_ifs <;> simp

lemma polyOfVec_natDegree_le (d : ℕ) (x : Space d) : (polyOfVec d x).natDegree ≤ d := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [polyOfVec_coeff, dif_neg (by omega)]

lemma polyOfVec_natDegree_eq_of_last_ne_zero (d : ℕ) (x : Space d) (hx : x (Fin.last d) ≠ 0) :
    (polyOfVec d x).natDegree = d := by
  refine le_antisymm (polyOfVec_natDegree_le d x) ?_
  refine le_natDegree_of_ne_zero ?_
  rw [polyOfVec_coeff, dif_pos (Nat.lt_succ_self d)]
  exact hx

lemma cone_rootCount_eq (d n : ℕ) :
    cone d {x : UnitSphere d | rootCount d x = n} =
      {x : Space d | x ≠ 0 ∧ (polyOfVec d x).roots.card = n} := by
  ext x
  constructor
  · rintro ⟨hx, hrc⟩
    refine ⟨hx, ?_⟩
    have hpos : ‖x‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hx)
    have h1 : coefficientPolynomial d ⟨‖x‖⁻¹ • x, by simp [Metric.mem_sphere, norm_smul, hx]⟩ =
        C (‖x‖⁻¹) * polyOfVec d x := by
      change polyOfVec d (‖x‖⁻¹ • x) = C (‖x‖⁻¹) * polyOfVec d x
      exact polyOfVec_smul d ‖x‖⁻¹ x
    have h2 : (C (‖x‖⁻¹) * polyOfVec d x).roots = (polyOfVec d x).roots :=
      roots_C_mul (polyOfVec d x) hpos
    simpa [rootCount, h1, h2] using hrc
  · rintro ⟨hx, hcard⟩
    refine ⟨hx, ?_⟩
    have hpos : ‖x‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hx)
    have h1 : coefficientPolynomial d ⟨‖x‖⁻¹ • x, by simp [Metric.mem_sphere, norm_smul, hx]⟩ =
        C (‖x‖⁻¹) * polyOfVec d x := by
      change polyOfVec d (‖x‖⁻¹ • x) = C (‖x‖⁻¹) * polyOfVec d x
      exact polyOfVec_smul d ‖x‖⁻¹ x
    simp [rootCount, h1, roots_C_mul (polyOfVec d x) hpos, hcard]

noncomputable def quadPoly (u v : ℝ) : Polynomial ℝ :=
  X ^ 2 - C (2 * u) * X + C (u ^ 2 + v ^ 2)

lemma quadPoly_monic (u v : ℝ) : (quadPoly u v).Monic := by
  unfold quadPoly
  have hdeg : (C (2 * u) * X - C (u ^ 2 + v ^ 2)).degree < (X ^ 2 : Polynomial ℝ).degree := by
    calc (C (2 * u) * X - C (u ^ 2 + v ^ 2)).degree
        ≤ max (C (2 * u) * X).degree (C (u ^ 2 + v ^ 2)).degree := degree_sub_le _ _
      _ ≤ max 1 0 := max_le_max (degree_C_mul_X_le _) (degree_C_le)
      _ < (X ^ 2 : Polynomial ℝ).degree := by simp
  have heq : X ^ 2 - C (2 * u) * X + C (u ^ 2 + v ^ 2) =
      X ^ 2 - (C (2 * u) * X - C (u ^ 2 + v ^ 2)) := by ring
  rw [heq]
  exact (monic_X_pow 2).sub_of_left hdeg

lemma quadPoly_natDegree (u v : ℝ) : (quadPoly u v).natDegree = 2 := by
  unfold quadPoly
  have hdeg : (C (2 * u) * X - C (u ^ 2 + v ^ 2)).degree < (X ^ 2 : Polynomial ℝ).degree := by
    calc (C (2 * u) * X - C (u ^ 2 + v ^ 2)).degree
        ≤ max (C (2 * u) * X).degree (C (u ^ 2 + v ^ 2)).degree := degree_sub_le _ _
      _ ≤ max 1 0 := max_le_max (degree_C_mul_X_le _) (degree_C_le)
      _ < (X ^ 2 : Polynomial ℝ).degree := by simp
  have heq : X ^ 2 - C (2 * u) * X + C (u ^ 2 + v ^ 2) =
      X ^ 2 - (C (2 * u) * X - C (u ^ 2 + v ^ 2)) := by ring
  have hdeg_eq : (quadPoly u v).degree = (2 : ℕ) := by
    unfold quadPoly
    rw [heq, degree_sub_eq_left_of_degree_lt hdeg, degree_X_pow]
  exact natDegree_eq_of_degree_eq_some hdeg_eq

lemma quadPoly_eval (u v x : ℝ) : (quadPoly u v).eval x = (x - u) ^ 2 + v ^ 2 := by
  simp [quadPoly]
  ring

lemma quadPoly_roots_of_pos (u v : ℝ) (hv : 0 < v) : (quadPoly u v).roots = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  have h0 : (quadPoly u v).eval x = 0 := (mem_roots (quadPoly_monic u v).ne_zero).mp hx
  rw [quadPoly_eval] at h0
  nlinarith [sq_nonneg (x - u), sq_pos_of_pos hv]

lemma quadPoly_map_complex (u v : ℝ) :
    (quadPoly u v).map (algebraMap ℝ ℂ) =
      (X - C ((u : ℂ) + Complex.I * (v : ℂ))) * (X - C ((u : ℂ) - Complex.I * (v : ℂ))) := by
  unfold quadPoly
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, map_X, map_C, Complex.coe_algebraMap]
  have h1 : (C ((2 * u : ℝ) : ℂ) : Polynomial ℂ) =
      C ((u : ℂ) + Complex.I * (v : ℂ)) + C ((u : ℂ) - Complex.I * (v : ℂ)) := by
    rw [← map_add]; congr 1; push_cast; ring
  have h2 : (C ((u ^ 2 + v ^ 2 : ℝ) : ℂ) : Polynomial ℂ) =
      C ((u : ℂ) + Complex.I * (v : ℂ)) * C ((u : ℂ) - Complex.I * (v : ℂ)) := by
    rw [← map_mul]; congr 1
    calc ((u ^ 2 + v ^ 2 : ℝ) : ℂ) = (u : ℂ) ^ 2 + (v : ℂ) ^ 2 := by push_cast; rfl
      _ = (u : ℂ) ^ 2 - Complex.I ^ 2 * (v : ℂ) ^ 2 := by simp [Complex.I_sq]
      _ = ((u : ℂ) + Complex.I * (v : ℂ)) * ((u : ℂ) - Complex.I * (v : ℂ)) := by ring
  rw [h1, h2]
  ring

lemma monicPolynomial_monic (k m : ℕ) (q : RootCoords k m) :
    (monicPolynomial k m q).Monic := by
  unfold monicPolynomial
  exact (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _).mul
    (monic_prod_of_monic _ _ fun j _ => quadPoly_monic _ _)

lemma monicPolynomial_natDegree (k m : ℕ) (q : RootCoords k m) :
    (monicPolynomial k m q).natDegree = k + 2 * m := by
  unfold monicPolynomial
  change ((∏ i : Fin k, (X - C (q.1 i))) * ∏ j : Fin m, quadPoly (q.2.1 j) (q.2.2 j)).natDegree = k + 2 * m
  rw [natDegree_mul
      (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _).ne_zero
      (monic_prod_of_monic _ _ fun j _ => quadPoly_monic _ _).ne_zero,
    natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _),
    natDegree_prod_of_monic _ _ (fun j _ => quadPoly_monic _ _)]
  simp [quadPoly_natDegree, mul_comm]

lemma monicPolynomial_roots (k m : ℕ) (q : RootCoords k m) (hv : ∀ j, 0 < q.2.2 j) :
    (monicPolynomial k m q).roots = Finset.univ.val.map q.1 := by
  unfold monicPolynomial
  have h1 : (∏ i : Fin k, (X - C (q.1 i))) ≠ 0 :=
    (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _).ne_zero
  have h2 : (∏ j : Fin m, quadPoly (q.2.1 j) (q.2.2 j)) ≠ 0 :=
    (monic_prod_of_monic _ _ fun j _ => quadPoly_monic _ _).ne_zero
  change ((∏ i : Fin k, (X - C (q.1 i))) * (∏ j : Fin m, quadPoly (q.2.1 j) (q.2.2 j))).roots = _
  rw [roots_mul (mul_ne_zero h1 h2), roots_prod _ _ h1, roots_prod _ _ h2]
  have hq0 : (Finset.univ.val.bind fun j : Fin m => (quadPoly (q.2.1 j) (q.2.2 j)).roots) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    rw [Multiset.mem_bind] at hx
    rcases hx with ⟨j, _, hj⟩
    rw [quadPoly_roots_of_pos _ _ (hv j)] at hj
    exact Multiset.notMem_zero x hj
  rw [hq0, add_zero]
  simp [roots_X_sub_C]

lemma monicPolynomial_map_complex (k m : ℕ) (q : RootCoords k m) :
    (monicPolynomial k m q).map (algebraMap ℝ ℂ) =
      ((rootList k m q).map (fun z : ℂ => X - C z)).prod := by
  unfold monicPolynomial rootList
  rw [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C, Complex.coe_algebraMap]
  simp only [List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn]
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact quadPoly_map_complex (q.2.1 j) (q.2.2 j)

lemma monicPolynomial_map_complex_roots (k m : ℕ) (q : RootCoords k m) :
    ((monicPolynomial k m q).map (algebraMap ℝ ℂ)).roots = (rootList k m q : Multiset ℂ) := by
  rw [monicPolynomial_map_complex]
  induction (rootList k m q) with
  | nil => simp
  | cons z zs ih =>
    have hne : (X - C z) * (zs.map (fun w : ℂ => X - C w)).prod ≠ 0 := by
      refine mul_ne_zero (X_sub_C_ne_zero z) ?_
      exact List.prod_ne_zero (by simp [X_sub_C_ne_zero])
    rw [List.map_cons, List.prod_cons, roots_mul hne, roots_X_sub_C, ih]
    rfl

lemma exists_monic_factorization :
    ∀ n : ℕ, ∀ P : Polynomial ℝ, P.Monic → P.natDegree = n →
      ∃ k m : ℕ, k = P.roots.card ∧ k + 2 * m = n ∧
        ∃ q : RootCoords k m, (∀ j, 0 < q.2.2 j) ∧ P = monicPolynomial k m q := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P hP hdeg
    by_cases h0 : n = 0
    · subst h0
      have hP1 : P = 1 := eq_one_of_monic_natDegree_zero hP hdeg
      refine ⟨0, 0, by simp [hP1], rfl, (Fin.elim0, Fin.elim0, Fin.elim0), fun j => j.elim0, ?_⟩
      simp [hP1, monicPolynomial]
    · by_cases hroots : P.roots = 0
      · have hdeg_pos : 0 < (P.map (algebraMap ℝ ℂ)).degree := by
          rw [degree_map_eq_of_injective (algebraMap ℝ ℂ).injective, degree_eq_natDegree hP.ne_zero, hdeg]
          exact_mod_cast Nat.pos_of_ne_zero h0
        obtain ⟨z, hz⟩ := Complex.exists_root hdeg_pos
        have him_ne : z.im ≠ 0 := by
          intro him
          have hz_re : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
          have hreal : P.IsRoot z.re := by
            have := hz
            rw [IsRoot.def, hz_re, ← Complex.coe_algebraMap, eval_map,
              ← aeval_def, aeval_algebraMap_apply, map_eq_zero] at this
            exact this
          have hmem : z.re ∈ P.roots := (mem_roots hP.ne_zero).mpr hreal
          rw [hroots] at hmem
          exact Multiset.notMem_zero _ hmem
        have hconj_eval : ∀ w : ℂ, (P.map (algebraMap ℝ ℂ)).IsRoot w →
            (P.map (algebraMap ℝ ℂ)).IsRoot (starRingEnd ℂ w) := by
          intro w hw
          rw [IsRoot.def, eval_map] at hw ⊢
          have h1 := congrArg (starRingEnd ℂ) hw
          rw [map_zero, Polynomial.hom_eval₂] at h1
          have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
            ext r; simp
          rwa [hcomp] at h1
        -- Choose w in upper half-plane (either z or conj z)
        obtain ⟨w, hw_root, hw_im⟩ : ∃ w : ℂ, (P.map (algebraMap ℝ ℂ)).IsRoot w ∧ 0 < w.im := by
          rcases lt_or_gt_of_ne him_ne with hlt | hgt
          · exact ⟨starRingEnd ℂ z, hconj_eval z hz, by simp [hlt]⟩
          · exact ⟨z, hz, hgt⟩
        have hw_conj_root : (P.map (algebraMap ℝ ℂ)).IsRoot (starRingEnd ℂ w) :=
          hconj_eval w hw_root
        have hne_conj : w ≠ starRingEnd ℂ w := by
          intro heq
          have := congrArg Complex.im heq
          simp at this
          linarith
        have hdvd_c : (quadPoly w.re w.im).map (algebraMap ℝ ℂ) ∣ P.map (algebraMap ℝ ℂ) := by
          rw [quadPoly_map_complex]
          have hw_eq : (w.re : ℂ) + Complex.I * (w.im : ℂ) = w := by
            apply Complex.ext <;> simp
          have hw_conj_eq : (w.re : ℂ) - Complex.I * (w.im : ℂ) = starRingEnd ℂ w := by
            apply Complex.ext <;> simp
          rw [hw_eq, hw_conj_eq]
          have hd1 : X - C w ∣ P.map (algebraMap ℝ ℂ) := dvd_iff_isRoot.mpr hw_root
          have hd2 : X - C (starRingEnd ℂ w) ∣ P.map (algebraMap ℝ ℂ) := dvd_iff_isRoot.mpr hw_conj_root
          have hcop' : IsCoprime (X - C w) (X - C (starRingEnd ℂ w)) := by
            refine ⟨-C (w - starRingEnd ℂ w)⁻¹, C (w - starRingEnd ℂ w)⁻¹, ?_⟩
            have hsub : w - starRingEnd ℂ w ≠ 0 := sub_ne_zero.mpr hne_conj
            calc -C (w - starRingEnd ℂ w)⁻¹ * (X - C w) + C (w - starRingEnd ℂ w)⁻¹ * (X - C (starRingEnd ℂ w))
                = C (w - starRingEnd ℂ w)⁻¹ * C (w - starRingEnd ℂ w) := by rw [map_sub]; ring
              _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hsub, map_one]
          exact hcop'.mul_dvd hd1 hd2
        have hdvd_r : quadPoly w.re w.im ∣ P :=
          (Polynomial.map_dvd_map' (algebraMap ℝ ℂ)).mp hdvd_c
        rcases hdvd_r with ⟨Q, hPQ⟩
        have hQ_monic : Q.Monic := by
          have := hP
          rw [hPQ] at this
          exact (quadPoly_monic w.re w.im).of_mul_monic_left this
        have hQ_deg : Q.natDegree + 2 = n := by
          rw [← hdeg, hPQ, natDegree_mul (quadPoly_monic w.re w.im).ne_zero hQ_monic.ne_zero,
            quadPoly_natDegree, add_comm]
        have hQ_lt : Q.natDegree < n := by omega
        obtain ⟨k', m', hk', hkm', q', hv', hQeq⟩ := ih Q.natDegree hQ_lt Q hQ_monic rfl
        have hQ_roots : Q.roots = 0 := by
          have := hroots
          rw [hPQ, roots_mul (hPQ ▸ hP.ne_zero), quadPoly_roots_of_pos _ _ hw_im, zero_add] at this
          exact this
        have hk'0 : k' = 0 := by rw [hk', hQ_roots, Multiset.card_zero]
        subst hk'0
        refine ⟨0, m' + 1, by simp [hroots], by omega,
          (Fin.elim0, Fin.cons w.re q'.2.1, Fin.cons w.im q'.2.2), ?_, ?_⟩
        · intro j
          refine Fin.cases hw_im hv' j
        · rw [hPQ, hQeq]
          unfold monicPolynomial
          simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
          rw [Fin.prod_univ_succ]
          rfl
      · obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hroots
        have hr_root : P.IsRoot r := (mem_roots hP.ne_zero).mp hr
        rcases dvd_iff_isRoot.mpr hr_root with ⟨Q, hPQ⟩
        have hQ_monic : Q.Monic := by
          have := hP
          rw [hPQ] at this
          exact (monic_X_sub_C r).of_mul_monic_left this
        have hQ_deg : Q.natDegree + 1 = n := by
          rw [← hdeg, hPQ, natDegree_mul (monic_X_sub_C r).ne_zero hQ_monic.ne_zero,
            natDegree_X_sub_C, add_comm]
        have hQ_lt : Q.natDegree < n := by omega
        obtain ⟨k', m', hk', hkm', q', hv', hQeq⟩ := ih Q.natDegree hQ_lt Q hQ_monic rfl
        have hP_roots : P.roots.card = k' + 1 := by
          rw [hPQ, roots_mul (hPQ ▸ hP.ne_zero), roots_X_sub_C, Multiset.card_add,
            Multiset.card_singleton, ← hk', add_comm]
        refine ⟨k' + 1, m', hP_roots.symm, by omega,
          (Fin.cons r q'.1, q'.2.1, q'.2.2), hv', ?_⟩
        rw [hPQ, hQeq]
        unfold monicPolynomial
        rw [Fin.prod_univ_succ, mul_assoc]
        rfl

noncomputable def coeffMap (k m : ℕ) (q : FullCoords k m) : Space (k + 2 * m) :=
  WithLp.toLp 2 (fun i : Fin (k + 2 * m + 1) => q.2 * (monicPolynomial k m q.1).coeff (i : ℕ))

lemma polyOfVec_coeffMap (k m : ℕ) (q : FullCoords k m) :
    polyOfVec (k + 2 * m) (coeffMap k m q) = C q.2 * monicPolynomial k m q.1 := by
  ext n
  rw [polyOfVec_coeff, coeff_C_mul]
  split_ifs with h
  · simp [coeffMap]
  · symm
    refine mul_eq_zero_of_right _ ?_
    refine coeff_eq_zero_of_natDegree_lt ?_
    rw [monicPolynomial_natDegree]
    omega

lemma norm_sq_coeffMap (k m : ℕ) (q : FullCoords k m) :
    ‖coeffMap k m q‖ ^ 2 = q.2 ^ 2 * coefficientSqSum k m q.1 := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold coefficientSqSum coeffMap
  rw [Fin.sum_univ_eq_sum_range (fun i => ‖q.2 * (monicPolynomial k m q.1).coeff i‖ ^ 2)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, mul_pow]

lemma continuous_monicPolynomial_coeff (k m i : ℕ) :
    Continuous (fun q : RootCoords k m => (monicPolynomial k m q).coeff i) := by
  have hprod_cont : ∀ {ι : Type} (s : Finset ι) (f : ι → RootCoords k m → Polynomial ℝ),
      (∀ a ∈ s, ∀ j : ℕ, Continuous (fun q => (f a q).coeff j)) →
      ∀ j : ℕ, Continuous (fun q => (∏ a ∈ s, f a q).coeff j) := by
    intro ι s
    classical
    refine Finset.induction_on s ?_ ?_
    · intro f _ j
      simp only [Finset.prod_empty, coeff_one]
      exact continuous_const
    · intro a s ha ih f hf j
      simp only [Finset.prod_insert ha, coeff_mul]
      refine continuous_finset_sum _ fun p _ => ?_
      exact (hf a (Finset.mem_insert_self a s) p.1).mul
        (ih f (fun b hb => hf b (Finset.mem_insert_of_mem hb)) p.2)
  have hlin : ∀ a : Fin k, ∀ j : ℕ, Continuous (fun q : RootCoords k m => (X - C (q.1 a)).coeff j) := by
    intro a j
    simp only [coeff_sub, coeff_X, coeff_C]
    exact continuous_const.sub (by split_ifs <;> fun_prop)
  have hquad : ∀ a : Fin m, ∀ j : ℕ,
      Continuous (fun q : RootCoords k m => (quadPoly (q.2.1 a) (q.2.2 a)).coeff j) := by
    intro a j
    simp only [quadPoly, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]
    refine (continuous_const.sub ?_).add ?_
    · split_ifs <;> fun_prop
    · split_ifs <;> fun_prop
  unfold monicPolynomial
  change Continuous (fun q : RootCoords k m =>
      ((∏ a : Fin k, (X - C (q.1 a))) * ∏ b : Fin m, quadPoly (q.2.1 b) (q.2.2 b)).coeff i)
  rw [show (fun q : RootCoords k m =>
      ((∏ a : Fin k, (X - C (q.1 a))) * ∏ b : Fin m, quadPoly (q.2.1 b) (q.2.2 b)).coeff i) =
      fun q => ∑ p ∈ Finset.antidiagonal i,
        (∏ a : Fin k, (X - C (q.1 a))).coeff p.1 * (∏ b : Fin m, quadPoly (q.2.1 b) (q.2.2 b)).coeff p.2
    by ext q; exact coeff_mul _ _ _]
  refine continuous_finset_sum _ fun p _ => ?_
  exact (hprod_cont Finset.univ (fun a q => X - C (q.1 a)) (fun a _ => hlin a) p.1).mul
    (hprod_cont Finset.univ (fun b q => quadPoly (q.2.1 b) (q.2.2 b)) (fun b _ => hquad b) p.2)

lemma continuous_coeffMap (k m : ℕ) : Continuous (coeffMap k m) := by
  refine Continuous.comp (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin (k + 2 * m + 1) => ℝ))
    (continuous_pi fun i => ?_)
  exact continuous_snd.mul ((continuous_monicPolynomial_coeff k m i).comp continuous_fst)

lemma measurableSet_rootCount (d n : ℕ) :
    MeasurableSet {x : UnitSphere d | rootCount d x = n} := by
  -- Stratify nonzero vectors in Space d by exact degree e ≤ d
  have hcone_meas : MeasurableSet {x : Space d | x ≠ 0 ∧ (polyOfVec d x).roots.card = n} := by
    have hunion : {x : Space d | x ≠ 0 ∧ (polyOfVec d x).roots.card = n} =
        ⋃ e ∈ Finset.range (d + 1),
          {x : Space d | x ≠ 0 ∧ (polyOfVec d x).natDegree = e ∧ (polyOfVec d x).roots.card = n} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨hx, hcard⟩
        exact ⟨(polyOfVec d x).natDegree, Nat.lt_succ_of_le (polyOfVec_natDegree_le d x), hx, rfl, hcard⟩
      · rintro ⟨e, _, hx, _, hcard⟩
        exact ⟨hx, hcard⟩
    rw [hunion]
    refine Finset.measurableSet_biUnion _ fun e he => ?_
    have hed : e ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
    by_cases hcond : n ≤ e ∧ (e - n) % 2 = 0
    · set m := (e - n) / 2
      have hnm : n + 2 * m = e := by omega
      let embed : Space (n + 2 * m) → Space d := fun y =>
        WithLp.toLp 2 (fun i : Fin (d + 1) =>
          if h : (i : ℕ) < n + 2 * m + 1 then y ⟨i, h⟩ else 0)
      have hembed_cont : Continuous embed := by
        refine Continuous.comp (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin (d + 1) => ℝ))
          (continuous_pi fun i => ?_)
        split_ifs with h
        · exact (PiLp.continuous_apply 2 (fun _ : Fin (n + 2 * m + 1) => ℝ) ⟨i, h⟩)
        · exact continuous_const
      let F : FullCoords n m → Space d := embed ∘ coeffMap n m
      have hF_cont : Continuous F := hembed_cont.comp (continuous_coeffMap n m)
      have hdom : {x : Space d | x ≠ 0 ∧ (polyOfVec d x).natDegree = e ∧ (polyOfVec d x).roots.card = n} =
          F '' {q : FullCoords n m | q.2 ≠ 0 ∧ ∀ j, 0 < q.1.2.2 j} := by
        ext x
        constructor
        · rintro ⟨hx, hdeg, hcard⟩
          have hPne : polyOfVec d x ≠ 0 := by rwa [ne_eq, polyOfVec_eq_zero_iff]
          set a := (polyOfVec d x).leadingCoeff
          have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hPne
          set P := C a⁻¹ * polyOfVec d x
          have hP_monic : P.Monic := by
            rw [Monic, leadingCoeff_mul, leadingCoeff_C, mul_comm]
            exact mul_inv_cancel₀ ha
          have hP_deg : P.natDegree = e := by
            rw [natDegree_C_mul (inv_ne_zero ha), hdeg]
          have hP_roots : P.roots.card = n := by
            rw [roots_C_mul _ (inv_ne_zero ha), hcard]
          obtain ⟨k', m', hk', hkm', q', hv', hPeq⟩ := exists_monic_factorization e P hP_monic hP_deg
          have hk_eq : k' = n := hk'.trans hP_roots
          clear hk'
          subst k'
          have hm_eq : m' = m := by omega
          subst m'
          refine ⟨(q', a), ⟨ha, hv'⟩, ?_⟩
          have hpoly : polyOfVec d x = C a * monicPolynomial n m q' := by
            rw [← hPeq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, map_one, one_mul]
          ext i
          have hci := congrArg (fun p => p.coeff (i : ℕ)) hpoly
          rw [polyOfVec_coeff, dif_pos i.isLt, coeff_C_mul] at hci
          simp only [F, Function.comp_apply, embed, coeffMap, WithLp.ofLp_toLp]
          split_ifs with hi
          · exact hci.symm
          · rw [hci]
            symm
            refine mul_eq_zero_of_right _ (coeff_eq_zero_of_natDegree_lt ?_)
            rw [monicPolynomial_natDegree]
            omega
        · rintro ⟨q, ⟨ha, hv⟩, rfl⟩
          have hpoly : polyOfVec d (F q) = C q.2 * monicPolynomial n m q.1 := by
            ext i
            rw [polyOfVec_coeff, coeff_C_mul]
            split_ifs with hi
            · simp only [F, Function.comp_apply, embed, coeffMap, WithLp.ofLp_toLp]
              split_ifs with hi2
              · rfl
              · symm
                refine mul_eq_zero_of_right _ (coeff_eq_zero_of_natDegree_lt ?_)
                rw [monicPolynomial_natDegree]
                omega
            · symm
              refine mul_eq_zero_of_right _ (coeff_eq_zero_of_natDegree_lt ?_)
              rw [monicPolynomial_natDegree]
              omega
          have hne_p : C q.2 * monicPolynomial n m q.1 ≠ 0 :=
            mul_ne_zero (C_ne_zero.mpr ha) (monicPolynomial_monic n m q.1).ne_zero
          refine ⟨?_, ?_, ?_⟩
          · intro h0
            rw [h0, (polyOfVec_eq_zero_iff d 0).mpr rfl] at hpoly
            exact hne_p hpoly.symm
          · rw [hpoly, natDegree_C_mul ha, monicPolynomial_natDegree, hnm]
          · rw [hpoly, roots_C_mul _ ha, monicPolynomial_roots n m q.1 hv]
            simp
      rw [hdom]
      -- The domain is a countable union of compact sets
      let K : ℕ → Set (FullCoords n m) := fun N =>
        ((Set.univ.pi (fun _ : Fin n => Set.Icc (-(N : ℝ) - 1) ((N : ℝ) + 1)) ×ˢ
          (Set.univ.pi (fun _ : Fin m => Set.Icc (-(N : ℝ) - 1) ((N : ℝ) + 1)) ×ˢ
            Set.univ.pi (fun _ : Fin m => Set.Icc (1 / ((N : ℝ) + 1)) ((N : ℝ) + 1)))) ×ˢ
          (Set.Icc (-(N : ℝ) - 1) (-(1 / ((N : ℝ) + 1))) ∪ Set.Icc (1 / ((N : ℝ) + 1)) ((N : ℝ) + 1)))
      have hK_compact : ∀ N : ℕ, IsCompact (K N) := fun N =>
        ((isCompact_univ_pi fun _ => isCompact_Icc).prod
          ((isCompact_univ_pi fun _ => isCompact_Icc).prod
            (isCompact_univ_pi fun _ => isCompact_Icc))).prod
          (isCompact_Icc.union isCompact_Icc)
      have hdom_union : {q : FullCoords n m | q.2 ≠ 0 ∧ ∀ j, 0 < q.1.2.2 j} = ⋃ N : ℕ, K N := by
        ext ⟨⟨r, u, v⟩, a⟩
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, K, Set.mem_prod, Set.mem_union, Set.mem_Icc,
          Set.mem_univ_pi]
        constructor
        · rintro ⟨ha, hv⟩
          have hN_exists : ∃ N : ℕ,
              (∀ i, |r i| ≤ (N : ℝ) + 1) ∧
              (∀ j, |u j| ≤ (N : ℝ) + 1) ∧
              (∀ j, 1 / ((N : ℝ) + 1) ≤ v j ∧ v j ≤ (N : ℝ) + 1) ∧
              (1 / ((N : ℝ) + 1) ≤ |a| ∧ |a| ≤ (N : ℝ) + 1) := by
            set B : ℝ := (∑ i, |r i|) + (∑ j, |u j|) + (∑ j, |v j|) + (∑ j, (v j)⁻¹) + |a| + |a|⁻¹ + 1
            obtain ⟨N, hN⟩ := exists_nat_gt B
            refine ⟨N, ?_, ?_, ?_, ?_⟩
            · intro i
              have hle : |r i| ≤ ∑ i', |r i'| :=
                Finset.single_le_sum (fun i' _ => abs_nonneg (r i')) (Finset.mem_univ i)
              have hpos_sum : 0 ≤ (∑ j, |u j|) + (∑ j, |v j|) + (∑ j, (v j)⁻¹) + |a| + |a|⁻¹ + 1 := by
                have := Finset.sum_nonneg (s := Finset.univ) (f := fun j => |u j|) (fun _ _ => abs_nonneg _)
                have := Finset.sum_nonneg (s := Finset.univ) (f := fun j => |v j|) (fun _ _ => abs_nonneg _)
                have := Finset.sum_nonneg (s := Finset.univ) (f := fun j => (v j)⁻¹) (fun j _ => inv_nonneg.mpr (hv j).le)
                positivity
              linarith
            · intro j
              have hle : |u j| ≤ ∑ j', |u j'| :=
                Finset.single_le_sum (fun j' _ => abs_nonneg (u j')) (Finset.mem_univ j)
              have hpos_sum : 0 ≤ (∑ i, |r i|) + (∑ j', |v j'|) + (∑ j', (v j')⁻¹) + |a| + |a|⁻¹ + 1 := by
                have := Finset.sum_nonneg (s := Finset.univ) (f := fun i => |r i|) (fun _ _ => abs_nonneg _)
                have := Finset.sum_nonneg (s := Finset.univ) (f := fun j' => |v j'|) (fun _ _ => abs_nonneg _)
                have := Finset.sum_nonneg (s := Finset.univ) (f := fun j' => (v j')⁻¹) (fun j' _ => inv_nonneg.mpr (hv j').le)
                positivity
              linarith
            · intro j
              have hle1 : (v j)⁻¹ ≤ ∑ j', (v j')⁻¹ :=
                Finset.single_le_sum (fun j' _ => inv_nonneg.mpr (hv j').le) (Finset.mem_univ j)
              have hle2 : |v j| ≤ ∑ j', |v j'| :=
                Finset.single_le_sum (fun j' _ => abs_nonneg (v j')) (Finset.mem_univ j)
              have hpos1 : 0 ≤ (∑ i, |r i|) + (∑ j', |u j'|) + (∑ j', |v j'|) + |a| + |a|⁻¹ + 1 := by
                have := Finset.sum_nonneg (s := Finset.univ) (f := fun i => |r i|) (fun _ _ => abs_nonneg _)
                have := Finset.sum_nonneg (s := Finset.univ) (f := fun j' => |u j'|) (fun _ _ => abs_nonneg _)
                have := Finset.sum_nonneg (s := Finset.univ) (f := fun j' => |v j'|) (fun _ _ => abs_nonneg _)
                positivity
              have hpos2 : 0 ≤ (∑ i, |r i|) + (∑ j', |u j'|) + (∑ j', (v j')⁻¹) + |a| + |a|⁻¹ + 1 := by
                have := Finset.sum_nonneg (s := Finset.univ) (f := fun i => |r i|) (fun _ _ => abs_nonneg _)
                have := Finset.sum_nonneg (s := Finset.univ) (f := fun j' => |u j'|) (fun _ _ => abs_nonneg _)
                have := Finset.sum_nonneg (s := Finset.univ) (f := fun j' => (v j')⁻¹) (fun j' _ => inv_nonneg.mpr (hv j').le)
                positivity
              refine ⟨?_, ?_⟩
              · rw [one_div, inv_le_comm₀ (by positivity) (hv j)]
                linarith
              · rw [abs_of_pos (hv j)] at hle2
                linarith
            · have hpos1 : 0 ≤ (∑ i, |r i|) + (∑ j', |u j'|) + (∑ j', |v j'|) + (∑ j', (v j')⁻¹) + |a| + 1 := by
                have := Finset.sum_nonneg (s := Finset.univ) (f := fun i => |r i|) (fun _ _ => abs_nonneg _)
                have := Finset.sum_nonneg (s := Finset.univ) (f := fun j' => |u j'|) (fun _ _ => abs_nonneg _)
                have := Finset.sum_nonneg (s := Finset.univ) (f := fun j' => |v j'|) (fun _ _ => abs_nonneg _)
                have := Finset.sum_nonneg (s := Finset.univ) (f := fun j' => (v j')⁻¹) (fun j' _ => inv_nonneg.mpr (hv j').le)
                positivity
              have hpos2 : 0 ≤ (∑ i, |r i|) + (∑ j', |u j'|) + (∑ j', |v j'|) + (∑ j', (v j')⁻¹) + |a|⁻¹ + 1 := by
                have := Finset.sum_nonneg (s := Finset.univ) (f := fun i => |r i|) (fun _ _ => abs_nonneg _)
                have := Finset.sum_nonneg (s := Finset.univ) (f := fun j' => |u j'|) (fun _ _ => abs_nonneg _)
                have := Finset.sum_nonneg (s := Finset.univ) (f := fun j' => |v j'|) (fun _ _ => abs_nonneg _)
                have := Finset.sum_nonneg (s := Finset.univ) (f := fun j' => (v j')⁻¹) (fun j' _ => inv_nonneg.mpr (hv j').le)
                positivity
              refine ⟨?_, ?_⟩
              · rw [one_div, inv_le_comm₀ (by positivity) (abs_pos.mpr ha)]
                linarith
              · linarith
          obtain ⟨N, hrN, huN, hvN, haN1, haN2⟩ := hN_exists
          refine ⟨N, ⟨fun i => ⟨by linarith [(abs_le.mp (hrN i)).1], (abs_le.mp (hrN i)).2⟩,
            fun j => ⟨by linarith [(abs_le.mp (huN j)).1], (abs_le.mp (huN j)).2⟩,
            fun j => hvN j⟩, ?_⟩
          rcases lt_or_gt_of_ne ha with hlt | hgt
          · left
            rw [abs_of_neg hlt] at haN1 haN2
            exact ⟨by linarith, by linarith⟩
          · right
            rw [abs_of_pos hgt] at haN1 haN2
            exact ⟨haN1, haN2⟩
        · rintro ⟨N, ⟨_, _, hvN⟩, haN⟩
          refine ⟨?_, fun j => lt_of_lt_of_le (by positivity) (hvN j).1⟩
          rcases haN with ⟨_, hle⟩ | ⟨hle, _⟩
          · intro h0; subst h0
            have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
            linarith
          · intro h0; subst h0
            have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
            linarith
      rw [hdom_union, Set.image_iUnion]
      exact MeasurableSet.iUnion fun N => ((hK_compact N).image hF_cont).isClosed.measurableSet
    · have hempty : {x : Space d | x ≠ 0 ∧ (polyOfVec d x).natDegree = e ∧ (polyOfVec d x).roots.card = n} = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx hdeg hcard
        have hPne : polyOfVec d x ≠ 0 := by rwa [ne_eq, polyOfVec_eq_zero_iff]
        set a := (polyOfVec d x).leadingCoeff
        have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hPne
        set P := C a⁻¹ * polyOfVec d x
        have hP_monic : P.Monic := by
          rw [Monic, leadingCoeff_mul, leadingCoeff_C, mul_comm]
          exact mul_inv_cancel₀ ha
        have hP_deg : P.natDegree = e := by rw [natDegree_C_mul (inv_ne_zero ha), hdeg]
        have hP_roots : P.roots.card = n := by rw [roots_C_mul _ (inv_ne_zero ha), hcard]
        obtain ⟨k', m', hk', hkm', _, _, _⟩ := exists_monic_factorization e P hP_monic hP_deg
        have : k' = n := hk'.trans hP_roots
        omega
      rw [hempty]
      exact MeasurableSet.empty
  have hpre : {x : UnitSphere d | rootCount d x = n} =
      Subtype.val ⁻¹' {x : Space d | x ≠ 0 ∧ (polyOfVec d x).roots.card = n} := by
    ext ⟨x, hx⟩
    have hx0 : x ≠ 0 := by
      intro h0
      have : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
      simp [h0] at this
    simp [rootCount, coefficientPolynomial, polyOfVec, hx0]
  rw [hpre]
  exact hcone_meas.preimage continuous_subtype_val.measurable

/-! ### Section 3: Coordinate flattening and MeasurePreserving -/

def eUV (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  finSumFinEquiv.trans (finCongr (two_mul m).symm)

def eRoots (k m : ℕ) : Fin k ⊕ (Fin m ⊕ Fin m) ≃ Fin (k + 2 * m) :=
  (Equiv.sumCongr (Equiv.refl _) (eUV m)).trans finSumFinEquiv

def eAll (k m : ℕ) : (Fin k ⊕ (Fin m ⊕ Fin m)) ⊕ Fin 1 ≃ Fin (k + 2 * m + 1) :=
  (Equiv.sumCongr (eRoots k m) (Equiv.refl _)).trans finSumFinEquiv

def flatEquiv (k m : ℕ) : FullCoords k m ≃ᵐ Space (k + 2 * m) :=
  ((((MeasurableEquiv.refl (Fin k → ℝ)).prodCongr
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin m => ℝ)).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ (Fin m ⊕ Fin m) => ℝ)).symm).prodCongr
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm).trans
  ((MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin k ⊕ (Fin m ⊕ Fin m)) ⊕ Fin 1 => ℝ)).symm.trans
  ((MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 2 * m + 1) => ℝ) (eAll k m)).trans
    (MeasurableEquiv.toLp 2 (Fin (k + 2 * m + 1) → ℝ))))

lemma measurePreserving_flatEquiv (k m : ℕ) :
    MeasurePreserving (flatEquiv k m) (integrationMeasure k m) (volume : Measure (Space (k + 2 * m))) := by
  unfold flatEquiv integrationMeasure
  have h1 : MeasurePreserving
      ((MeasurableEquiv.refl (Fin k → ℝ)).prodCongr
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin m => ℝ)).symm)
      ((Measure.pi fun _ : Fin k => (volume : Measure ℝ)).prod
        ((Measure.pi fun _ : Fin m => (volume : Measure ℝ)).prod
          (Measure.pi fun _ : Fin m => (volume : Measure ℝ))))
      ((Measure.pi fun _ : Fin k => (volume : Measure ℝ)).prod
        (Measure.pi fun _ : Fin m ⊕ Fin m => (volume : Measure ℝ))) :=
    (MeasurePreserving.id _).prod (measurePreserving_sumPiEquivProdPi_symm (fun _ => volume))
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ (Fin m ⊕ Fin m) => ℝ)).symm
      ((Measure.pi fun _ : Fin k => (volume : Measure ℝ)).prod
        (Measure.pi fun _ : Fin m ⊕ Fin m => (volume : Measure ℝ)))
      (Measure.pi fun _ : Fin k ⊕ (Fin m ⊕ Fin m) => (volume : Measure ℝ)) :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ => volume)
  have h3 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
      (volume : Measure ℝ) (Measure.pi fun _ : Fin 1 => (volume : Measure ℝ)) :=
    (measurePreserving_funUnique (volume : Measure ℝ) (Fin 1)).symm
  have h4 := (h2.comp h1).prod h3
  have h5 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin k ⊕ (Fin m ⊕ Fin m)) ⊕ Fin 1 => ℝ)).symm
      ((Measure.pi fun _ : Fin k ⊕ (Fin m ⊕ Fin m) => (volume : Measure ℝ)).prod
        (Measure.pi fun _ : Fin 1 => (volume : Measure ℝ)))
      (Measure.pi fun _ : (Fin k ⊕ (Fin m ⊕ Fin m)) ⊕ Fin 1 => (volume : Measure ℝ)) :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ => volume)
  have h6 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 2 * m + 1) => ℝ) (eAll k m))
      (Measure.pi fun _ : (Fin k ⊕ (Fin m ⊕ Fin m)) ⊕ Fin 1 => (volume : Measure ℝ))
      (Measure.pi fun _ : Fin (k + 2 * m + 1) => (volume : Measure ℝ)) :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) (eAll k m)
  have h7 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (k + 2 * m + 1) → ℝ))
      (Measure.pi fun _ : Fin (k + 2 * m + 1) => (volume : Measure ℝ))
      (volume : Measure (Space (k + 2 * m))) :=
    PiLp.volume_preserving_toLp (Fin (k + 2 * m + 1))
  exact h7.comp (h6.comp (h5.comp h4))

lemma flatEquiv_symm_r (k m : ℕ) (x : Space (k + 2 * m)) (i : Fin k) :
    ((flatEquiv k m).symm x).1.1 i = x (eAll k m (Sum.inl (Sum.inl i))) := by
  change (Equiv.piCongrLeft (fun _ : Fin (k + 2 * m + 1) => ℝ) (eAll k m)).symm x.ofLp
    (Sum.inl (Sum.inl i)) = _
  simp [Equiv.piCongrLeft]

lemma flatEquiv_symm_u (k m : ℕ) (x : Space (k + 2 * m)) (j : Fin m) :
    ((flatEquiv k m).symm x).1.2.1 j = x (eAll k m (Sum.inl (Sum.inr (Sum.inl j)))) := by
  change (Equiv.piCongrLeft (fun _ : Fin (k + 2 * m + 1) => ℝ) (eAll k m)).symm x.ofLp
    (Sum.inl (Sum.inr (Sum.inl j))) = _
  simp [Equiv.piCongrLeft]

lemma flatEquiv_symm_v (k m : ℕ) (x : Space (k + 2 * m)) (j : Fin m) :
    ((flatEquiv k m).symm x).1.2.2 j = x (eAll k m (Sum.inl (Sum.inr (Sum.inr j)))) := by
  change (Equiv.piCongrLeft (fun _ : Fin (k + 2 * m + 1) => ℝ) (eAll k m)).symm x.ofLp
    (Sum.inl (Sum.inr (Sum.inr j))) = _
  simp [Equiv.piCongrLeft]

lemma flatEquiv_symm_a (k m : ℕ) (x : Space (k + 2 * m)) :
    ((flatEquiv k m).symm x).2 = x (Fin.last (k + 2 * m)) := by
  have hlast : eAll k m (Sum.inr 0) = Fin.last (k + 2 * m) := by
    ext
    simp [eAll, finSumFinEquiv]
  rw [← hlast]
  change (Equiv.piCongrLeft (fun _ : Fin (k + 2 * m + 1) => ℝ) (eAll k m)).symm x.ofLp
    (Sum.inr 0) = _
  simp [Equiv.piCongrLeft]

/-! ### Section 4: Differentiability and Jacobian determinant of Φ -/

noncomputable def Phi (k m : ℕ) (x : Space (k + 2 * m)) : Space (k + 2 * m) :=
  coeffMap k m ((flatEquiv k m).symm x)

lemma differentiable_monicCoeff_space (k m i : ℕ) :
    Differentiable ℝ (fun x : Space (k + 2 * m) => (monicPolynomial k m ((flatEquiv k m).symm x).1).coeff i) := by
  have hcoord : ∀ idx : Fin (k + 2 * m + 1), Differentiable ℝ (fun x : Space (k + 2 * m) => x idx) :=
    fun idx => ((ContinuousLinearMap.proj (R := ℝ) idx).comp
      (WithLp.linearEquiv 2 ℝ (Fin (k + 2 * m + 1) → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap).differentiable
  have hr : ∀ a : Fin k, Differentiable ℝ (fun x : Space (k + 2 * m) => ((flatEquiv k m).symm x).1.1 a) := by
    intro a; simp_rw [flatEquiv_symm_r]; exact hcoord _
  have hu : ∀ a : Fin m, Differentiable ℝ (fun x : Space (k + 2 * m) => ((flatEquiv k m).symm x).1.2.1 a) := by
    intro a; simp_rw [flatEquiv_symm_u]; exact hcoord _
  have hv : ∀ a : Fin m, Differentiable ℝ (fun x : Space (k + 2 * m) => ((flatEquiv k m).symm x).1.2.2 a) := by
    intro a; simp_rw [flatEquiv_symm_v]; exact hcoord _
  have hprod_diff : ∀ {ι : Type} (s : Finset ι) (f : ι → Space (k + 2 * m) → Polynomial ℝ),
      (∀ a ∈ s, ∀ j : ℕ, Differentiable ℝ (fun x => (f a x).coeff j)) →
      ∀ j : ℕ, Differentiable ℝ (fun x => (∏ a ∈ s, f a x).coeff j) := by
    intro ι s
    classical
    refine Finset.induction_on s ?_ ?_
    · intro f _ j
      simp only [Finset.prod_empty, coeff_one]
      exact differentiable_const _
    · intro a s ha ih f hf j
      simp only [Finset.prod_insert ha, coeff_mul]
      refine Differentiable.fun_sum fun p _ => ?_
      exact (hf a (Finset.mem_insert_self a s) p.1).mul
        (ih f (fun b hb => hf b (Finset.mem_insert_of_mem hb)) p.2)
  have hlin : ∀ a : Fin k, ∀ j : ℕ,
      Differentiable ℝ (fun x : Space (k + 2 * m) => (X - C (((flatEquiv k m).symm x).1.1 a)).coeff j) := by
    intro a j
    simp only [coeff_sub, coeff_X, coeff_C]
    refine (differentiable_const _).sub ?_
    split_ifs
    · exact hr a
    · exact differentiable_const _
  have hquad : ∀ a : Fin m, ∀ j : ℕ,
      Differentiable ℝ (fun x : Space (k + 2 * m) =>
        (quadPoly (((flatEquiv k m).symm x).1.2.1 a) (((flatEquiv k m).symm x).1.2.2 a)).coeff j) := by
    intro a j
    simp only [quadPoly, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]
    refine ((differentiable_const _).sub ?_).add ?_
    · split_ifs
      · exact (differentiable_const _).mul (hu a)
      · exact differentiable_const _
    · split_ifs
      · exact ((hu a).pow 2).add ((hv a).pow 2)
      · exact differentiable_const _
  unfold monicPolynomial
  have heq : (fun x : Space (k + 2 * m) =>
      ((∏ a : Fin k, (X - C (((flatEquiv k m).symm x).1.1 a))) *
        ∏ b : Fin m, quadPoly (((flatEquiv k m).symm x).1.2.1 b) (((flatEquiv k m).symm x).1.2.2 b)).coeff i) =
      fun x => ∑ p ∈ Finset.antidiagonal i,
        (∏ a : Fin k, (X - C (((flatEquiv k m).symm x).1.1 a))).coeff p.1 *
          (∏ b : Fin m, quadPoly (((flatEquiv k m).symm x).1.2.1 b) (((flatEquiv k m).symm x).1.2.2 b)).coeff p.2 := by
    ext x; exact coeff_mul _ _ _
  change Differentiable ℝ (fun x : Space (k + 2 * m) =>
      ((∏ a : Fin k, (X - C (((flatEquiv k m).symm x).1.1 a))) *
        ∏ b : Fin m, quadPoly (((flatEquiv k m).symm x).1.2.1 b) (((flatEquiv k m).symm x).1.2.2 b)).coeff i)
  rw [heq]
  refine Differentiable.fun_sum fun p _ => ?_
  exact (hprod_diff Finset.univ (fun a x => X - C (((flatEquiv k m).symm x).1.1 a)) (fun a _ => hlin a) p.1).mul
    (hprod_diff Finset.univ (fun b x => quadPoly (((flatEquiv k m).symm x).1.2.1 b) (((flatEquiv k m).symm x).1.2.2 b)) (fun b _ => hquad b) p.2)

lemma differentiable_Phi (k m : ℕ) : Differentiable ℝ (Phi k m) := by
  have h1 : Differentiable ℝ (fun x : Space (k + 2 * m) =>
      fun i : Fin (k + 2 * m + 1) =>
        ((flatEquiv k m).symm x).2 * (monicPolynomial k m ((flatEquiv k m).symm x).1).coeff (i : ℕ)) := by
    refine differentiable_pi.mpr fun i => ?_
    have ha : Differentiable ℝ (fun x : Space (k + 2 * m) => ((flatEquiv k m).symm x).2) := by
      simp_rw [flatEquiv_symm_a]
      exact ((ContinuousLinearMap.proj (R := ℝ) (Fin.last (k + 2 * m))).comp
        (WithLp.linearEquiv 2 ℝ (Fin (k + 2 * m + 1) → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap).differentiable
    exact ha.mul (differentiable_monicCoeff_space k m i)
  exact ((WithLp.linearEquiv 2 ℝ (Fin (k + 2 * m + 1) → ℝ)).symm.toContinuousLinearEquiv.differentiable).comp h1

noncomputable def rootVec (k m : ℕ) (q : RootCoords k m) : Fin (k + 2 * m) → ℂ :=
  fun α => match (eRoots k m).symm α with
    | Sum.inl i => (q.1 i : ℂ)
    | Sum.inr (Sum.inl j) => (q.2.1 j : ℂ) + Complex.I * (q.2.2 j : ℂ)
    | Sum.inr (Sum.inr j) => (q.2.1 j : ℂ) - Complex.I * (q.2.2 j : ℂ)

lemma list_ofFn_rootVec (k m : ℕ) (q : RootCoords k m) :
    List.ofFn (rootVec k m q) = rootList k m q := by
  unfold rootList rootVec
  apply List.ext_getElem
  · simp; omega
  · intro idx h1 h2
    simp only [List.getElem_ofFn]
    have hidx : idx < k + 2 * m := by simpa using h1
    by_cases hk : idx < k
    · have hsymm : (eRoots k m).symm ⟨idx, hidx⟩ = Sum.inl ⟨idx, hk⟩ := by
        apply (eRoots k m).injective
        rw [Equiv.apply_symm_apply]
        ext
        simp [eRoots, finSumFinEquiv]
      rw [hsymm]
      simp [List.getElem_append_left, hk]
    · by_cases hm : idx < k + m
      · have hsymm : (eRoots k m).symm ⟨idx, hidx⟩ = Sum.inr (Sum.inl ⟨idx - k, by omega⟩) := by
          apply (eRoots k m).injective
          rw [Equiv.apply_symm_apply]
          ext
          simp [eRoots, eUV, finSumFinEquiv]
          omega
        rw [hsymm]
        have hlen1 : (List.ofFn (fun i : Fin k => (q.1 i : ℂ))).length = k := by simp
        have hlen2 : (List.ofFn (fun i : Fin k => (q.1 i : ℂ)) ++
            List.ofFn (fun j : Fin m => (q.2.1 j : ℂ) + Complex.I * (q.2.2 j : ℂ))).length = k + m := by simp
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp
      · have hsymm : (eRoots k m).symm ⟨idx, hidx⟩ = Sum.inr (Sum.inr ⟨idx - k - m, by omega⟩) := by
          apply (eRoots k m).injective
          rw [Equiv.apply_symm_apply]
          ext
          simp [eRoots, eUV, finSumFinEquiv]
          omega
        rw [hsymm]
        rw [List.getElem_append_right (by simp; omega)]
        simp [Nat.sub_sub]

lemma absoluteVandermonde_ofFn {n : ℕ} (v : Fin n → ℂ) :
    absoluteVandermonde (List.ofFn v) = ‖(Matrix.vandermonde v).det‖ := by
  rw [Matrix.det_vandermonde, norm_prod]
  induction n with
  | zero => simp [absoluteVandermonde]
  | succ n ih =>
    rw [List.ofFn_succ, absoluteVandermonde, Fin.prod_univ_succ]
    congr 1
    · rw [List.map_ofFn, List.prod_ofFn, norm_prod]
      have hIoi : (Finset.Ioi (0 : Fin (n + 1))) = Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
        exact ⟨fun hj => ⟨j.pred (Fin.pos_iff_ne_zero.mp hj), Fin.succ_pred _ _⟩,
          fun ⟨i, hi⟩ => hi ▸ Fin.succ_pos i⟩
      rw [hIoi, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [norm_sub_rev]
    · rw [ih (fun i => v i.succ)]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hIoi : Finset.Ioi i.succ = (Finset.Ioi i).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro hj
          refine ⟨j.pred (Fin.ne_of_gt (lt_trans (Fin.succ_pos i) hj)), ?_, Fin.succ_pred _ _⟩
          exact Fin.succ_lt_succ_iff.mp (by rwa [Fin.succ_pred])
        · rintro ⟨a, ha, rfl⟩
          exact Fin.succ_lt_succ_iff.mpr ha
      rw [hIoi, Finset.prod_map]
      rfl

lemma absoluteVandermonde_rootList (k m : ℕ) (q : RootCoords k m) :
    absoluteVandermonde (rootList k m q) = ‖(Matrix.vandermonde (rootVec k m q)).det‖ := by
  rw [← list_ofFn_rootVec, absoluteVandermonde_ofFn]

set_option maxHeartbeats 800000 in
lemma abs_det_fderiv_Phi (k m : ℕ) (x : Space (k + 2 * m))
    (hinj : Function.Injective (rootVec k m ((flatEquiv k m).symm x).1)) :
    |(fderiv ℝ (Phi k m) x).det| =
      (2 : ℝ) ^ m * |((flatEquiv k m).symm x).2| ^ (k + 2 * m) *
        absoluteVandermonde (rootList k m ((flatEquiv k m).symm x).1) := by
  let d := k + 2 * m
  let q := (flatEquiv k m).symm x
  let r := q.1.1
  let u := q.1.2.1
  let v := q.1.2.2
  let a := q.2
  let b := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis
  have hdet_eq : (fderiv ℝ (Phi k m) x).det =
      (LinearMap.toMatrix b b (fderiv ℝ (Phi k m) x).toLinearMap).det :=
    (LinearMap.det_toMatrix b _).symm
  rw [hdet_eq]
  set J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    LinearMap.toMatrix b b (fderiv ℝ (Phi k m) x).toLinearMap
  -- Entry (i, j) of J is the directional derivative along e_j of (Phi k m)_i
  have hJ_entry : ∀ (i j : Fin (d + 1)),
      HasDerivAt (fun t : ℝ => Phi k m (x + t • EuclideanSpace.single j 1) i) (J i j) 0 := by
    intro i j
    have hγ : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single j 1)
        (EuclideanSpace.single j 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ)) |>.const_add x
    have hΦ : HasFDerivAt (Phi k m) (fderiv ℝ (Phi k m) x) (x + (0 : ℝ) • EuclideanSpace.single j 1) := by
      simpa using (differentiable_Phi k m x).hasFDerivAt
    have hcomp := hΦ.comp_hasDerivAt (0 : ℝ) hγ
    let proj_i : Space d →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) i).comp
      (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
    have hproj := proj_i.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
    have hval : proj_i (fderiv ℝ (Phi k m) x (EuclideanSpace.single j 1)) = J i j := by
      simp [proj_i, J, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    rw [← hval]
    exact hproj
  -- Last row of J is [0, ..., 0, 1]
  have hJ_last : ∀ j : Fin (d + 1), J (Fin.last d) j = if j = Fin.last d then 1 else 0 := by
    intro j
    have hfun : (fun t : ℝ => Phi k m (x + t • EuclideanSpace.single j 1) (Fin.last d)) =
        fun t : ℝ => a + if j = Fin.last d then t else 0 := by
      ext t
      have hmonic : (monicPolynomial k m ((flatEquiv k m).symm (x + t • EuclideanSpace.single j 1)).1).coeff d = 1 := by
        have hm := monicPolynomial_monic k m ((flatEquiv k m).symm (x + t • EuclideanSpace.single j 1)).1
        have hd := monicPolynomial_natDegree k m ((flatEquiv k m).symm (x + t • EuclideanSpace.single j 1)).1
        simpa [Monic, leadingCoeff, hd] using hm
      simp only [Phi, coeffMap, WithLp.ofLp_toLp, Fin.val_last, hmonic, mul_one, flatEquiv_symm_a]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      by_cases hj : j = Fin.last d
      · subst hj; simp [a, q, flatEquiv_symm_a, d]
      · have hj' : Fin.last (k + 2 * m) ≠ j := Ne.symm hj
        simp [a, q, flatEquiv_symm_a, hj, hj']
    have hd1 := hJ_entry (Fin.last d) j
    rw [hfun] at hd1
    have hd2 : HasDerivAt (fun t : ℝ => a + if j = Fin.last d then t else 0)
        (if j = Fin.last d then 1 else 0) 0 := by
      split_ifs
      · simpa using (hasDerivAt_id (0 : ℝ)).const_add a
      · simpa using hasDerivAt_const (0 : ℝ) a
    exact hd1.unique hd2
  -- Expand det J along last row
  have hJ_det : J.det = (J.submatrix Fin.castSucc Fin.castSucc).det := by
    rw [Matrix.det_succ_row J (Fin.last d)]
    rw [Finset.sum_eq_single (Fin.last d)]
    · rw [hJ_last, if_pos rfl, mul_one]
      have hpow : (-1 : ℝ) ^ ((Fin.last d : ℕ) + (Fin.last d : ℕ)) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hpow, one_mul]
      congr 1
      ext i j
      simp [Matrix.submatrix, Fin.succAbove_last]
    · intro j _ hj
      rw [hJ_last, if_neg hj, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Factor out a from top-left d x d submatrix
  set M : Matrix (Fin d) (Fin d) ℝ := fun l β =>
    deriv (fun t : ℝ => (monicPolynomial k m
      ((flatEquiv k m).symm (x + t • EuclideanSpace.single β.castSucc 1)).1).coeff (l : ℕ)) 0
  have hsub_eq : J.submatrix Fin.castSucc Fin.castSucc = a • M := by
    ext l β
    have hd_m : DifferentiableAt ℝ (fun t : ℝ => (monicPolynomial k m
        ((flatEquiv k m).symm (x + t • EuclideanSpace.single β.castSucc 1)).1).coeff (l : ℕ)) 0 := by
      have hγ : DifferentiableAt ℝ (fun t : ℝ => x + t • EuclideanSpace.single β.castSucc 1) 0 :=
        (differentiableAt_id.smul_const _).const_add x
      exact (differentiable_monicCoeff_space k m l (x + (0 : ℝ) • _)).comp 0 hγ
    have hfun : (fun t : ℝ => Phi k m (x + t • EuclideanSpace.single β.castSucc 1) l.castSucc) =
        fun t : ℝ => a * (monicPolynomial k m
          ((flatEquiv k m).symm (x + t • EuclideanSpace.single β.castSucc 1)).1).coeff (l : ℕ) := by
      ext t
      have ha_const : ((flatEquiv k m).symm (x + t • EuclideanSpace.single β.castSucc 1)).2 = a := by
        rw [flatEquiv_symm_a]
        have hne : β.castSucc ≠ Fin.last d := Fin.castSucc_ne_last β
        have hne' : Fin.last (k + 2 * m) ≠ β.castSucc := Ne.symm hne
        simp [a, q, flatEquiv_symm_a, hne']
      simp [Phi, coeffMap, ha_const]
    have hd1 := hJ_entry l.castSucc β.castSucc
    rw [hfun] at hd1
    have hd2 := hd_m.hasDerivAt.const_mul a
    change J l.castSucc β.castSucc = a * M l β
    exact hd1.unique hd2
  rw [hJ_det, hsub_eq, Matrix.det_smul, Fintype.card_fin]
  -- Now prove |M.det| = 2^m * absoluteVandermonde (rootList k m q.1)
  have hM_det : |M.det| = (2 : ℝ) ^ m * absoluteVandermonde (rootList k m q.1) := by
    rw [absoluteVandermonde_rootList]
    set z := rootVec k m q.1
    set V : Matrix (Fin d) (Fin d) ℂ := Matrix.vandermonde z
    set MC : Matrix (Fin d) (Fin d) ℂ := M.map (algebraMap ℝ ℂ)
    have hV_ne : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hinj
    -- Compute (V * MC) (α, β) = deriv at t=0 of (monicPolynomial (q_β(t))).eval₂ (algebraMap ℝ ℂ) (z α)
    have hVMC_entry : ∀ (α β : Fin d),
        HasDerivAt (fun t : ℝ => (monicPolynomial k m
          ((flatEquiv k m).symm (x + t • EuclideanSpace.single β.castSucc 1)).1).eval₂ (algebraMap ℝ ℂ) (z α))
          ((V * MC) α β) 0 := by
      intro α β
      have heval : ∀ t : ℝ, (monicPolynomial k m
          ((flatEquiv k m).symm (x + t • EuclideanSpace.single β.castSucc 1)).1).eval₂ (algebraMap ℝ ℂ) (z α) =
          (z α) ^ d + ∑ l : Fin d, ((monicPolynomial k m
            ((flatEquiv k m).symm (x + t • EuclideanSpace.single β.castSucc 1)).1).coeff (l : ℕ) : ℂ) * (z α) ^ (l : ℕ) := by
        intro t
        set P := monicPolynomial k m ((flatEquiv k m).symm (x + t • EuclideanSpace.single β.castSucc 1)).1
        have hdegP : P.natDegree = d := monicPolynomial_natDegree k m _
        have hmonicP : P.coeff d = 1 := by
          rw [← hdegP]
          exact (monicPolynomial_monic k m _).leadingCoeff
        rw [eval₂_eq_sum_range' (algebraMap ℝ ℂ) (Nat.lt_succ_of_le hdegP.le), Finset.sum_range_succ, hmonicP,
          map_one, one_mul, add_comm, ← Fin.sum_univ_eq_sum_range]
        rfl
      simp_rw [heval]
      have hterm : ∀ l : Fin d, HasDerivAt (fun t : ℝ =>
          ((monicPolynomial k m
            ((flatEquiv k m).symm (x + t • EuclideanSpace.single β.castSucc 1)).1).coeff (l : ℕ) : ℂ) * (z α) ^ (l : ℕ))
          ((M l β : ℂ) * (z α) ^ (l : ℕ)) 0 := by
        intro l
        have hd_m : DifferentiableAt ℝ (fun t : ℝ => (monicPolynomial k m
            ((flatEquiv k m).symm (x + t • EuclideanSpace.single β.castSucc 1)).1).coeff (l : ℕ)) 0 := by
          have hγ : DifferentiableAt ℝ (fun t : ℝ => x + t • EuclideanSpace.single β.castSucc 1) 0 :=
            (differentiableAt_id.smul_const _).const_add x
          exact (differentiable_monicCoeff_space k m l (x + (0 : ℝ) • _)).comp 0 hγ
        exact (hd_m.hasDerivAt.ofReal_comp).mul_const ((z α) ^ (l : ℕ))
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => hterm l)
      have htot := hsum.const_add ((z α) ^ d)
      have hVMC_eq : (V * MC) α β = ∑ l : Fin d, (M l β : ℂ) * (z α) ^ (l : ℕ) := by
        simp only [Matrix.mul_apply, V, MC, Matrix.vandermonde_apply, Matrix.map_apply,
          Complex.coe_algebraMap]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      rw [hVMC_eq]
      exact htot
    -- Define P'(w) = ∏_{γ ≠ α} (z α - z γ)
    let Pderiv : Fin d → ℂ := fun α => ∏ γ ∈ Finset.univ.erase α, (z α - z γ)
    -- Helper: evaluation of monicPolynomial at w is ∏ γ, (w - z γ)
    have heval_prod : ∀ (q' : RootCoords k m) (w : ℂ),
        (monicPolynomial k m q').eval₂ (algebraMap ℝ ℂ) w =
          ∏ γ : Fin d, (w - rootVec k m q' γ) := by
      intro q' w
      rw [← eval_map, monicPolynomial_map_complex, ← list_ofFn_rootVec]
      simp [List.map_ofFn, List.prod_ofFn, eval_prod]; rfl
    -- Reindex V * MC by eRoots k m
    set B : Matrix (Fin k ⊕ (Fin m ⊕ Fin m)) (Fin k ⊕ (Fin m ⊕ Fin m)) ℂ :=
      (V * MC).submatrix (eRoots k m) (eRoots k m)
    have hB_det : B.det = (V * MC).det := Matrix.det_submatrix_equiv_self (eRoots k m) (V * MC)
    -- Compute entries of B explicitly!
    have hB_eq : B = Matrix.fromBlocks
        (Matrix.diagonal (fun s : Fin k => -Pderiv (eRoots k m (Sum.inl s))))
        0
        0
        (Matrix.fromBlocks
          (Matrix.diagonal (fun s : Fin m => -Pderiv (eRoots k m (Sum.inr (Sum.inl s)))))
          (Matrix.diagonal (fun s : Fin m => -Complex.I * Pderiv (eRoots k m (Sum.inr (Sum.inl s)))))
          (Matrix.diagonal (fun s : Fin m => -Pderiv (eRoots k m (Sum.inr (Sum.inr s)))))
          (Matrix.diagonal (fun s : Fin m => Complex.I * Pderiv (eRoots k m (Sum.inr (Sum.inr s)))))) := by
      -- Prove entrywise using hVMC_entry and heval_prod!
      ext α' β'
      set α := eRoots k m α'
      set β := eRoots k m β'
      have hderiv := hVMC_entry α β
      simp_rw [heval_prod] at hderiv
      -- Helper for how perturbing β.castSucc affects rootVec
      have heAll_eq : ∀ γ' : Fin k ⊕ (Fin m ⊕ Fin m),
          eAll k m (Sum.inl γ') = (eRoots k m γ').castSucc := by
        intro γ'
        ext
        simp [eAll, finSumFinEquiv]
      rcases β' with s | (s | s)
      · -- β' = inl s (real root r_s)
        have hfun : (fun t : ℝ => ∏ γ : Fin d, (z α - rootVec k m
            ((flatEquiv k m).symm (x + t • EuclideanSpace.single β.castSucc 1)).1 γ)) =
            fun t : ℝ => (z α - (r s + t : ℂ)) * ∏ γ ∈ Finset.univ.erase β, (z α - z γ) := by
          ext t
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ β)]
          congr 1
          · simp [rootVec, β, flatEquiv_symm_r, heAll_eq, r, q]
          · refine Finset.prod_congr rfl fun γ hγ => ?_
            have hne : γ ≠ β := Finset.ne_of_mem_erase hγ
            have hne_c : γ.castSucc ≠ β.castSucc := fun h => hne (Fin.castSucc_injective _ h)
            congr 1
            unfold rootVec
            rcases hγ' : (eRoots k m).symm γ with i | (j | j)
            · have hγeq : γ = eRoots k m (Sum.inl i) := by rw [← hγ', Equiv.apply_symm_apply]
              simp [flatEquiv_symm_r, heAll_eq, ← hγeq, hne_c, z, rootVec, hγ', q]
            · have hγeq : γ = eRoots k m (Sum.inr (Sum.inl j)) := by rw [← hγ', Equiv.apply_symm_apply]
              have hne2 : (eRoots k m (Sum.inr (Sum.inr j))).castSucc ≠ β.castSucc := by
                intro h
                have := (eRoots k m).injective (Fin.castSucc_injective _ h)
                cases this
              simp [flatEquiv_symm_u, flatEquiv_symm_v, heAll_eq, ← hγeq,
                hne_c, hne2, z, rootVec, hγ', q]
            · have hγeq : γ = eRoots k m (Sum.inr (Sum.inr j)) := by rw [← hγ', Equiv.apply_symm_apply]
              have hne1 : (eRoots k m (Sum.inr (Sum.inl j))).castSucc ≠ β.castSucc := by
                intro h
                have := (eRoots k m).injective (Fin.castSucc_injective _ h)
                cases this
              simp [flatEquiv_symm_u, flatEquiv_symm_v, heAll_eq, ← hγeq,
                hne_c, hne1, z, rootVec, hγ', q]
        rw [hfun] at hderiv
        have hd2 : HasDerivAt (fun t : ℝ => (z α - ((r s : ℂ) + (t : ℂ))) *
            ∏ γ ∈ Finset.univ.erase β, (z α - z γ))
            (-(∏ γ ∈ Finset.univ.erase β, (z α - z γ))) 0 := by
          have h1 : HasDerivAt (fun t : ℝ => z α - ((r s : ℂ) + (t : ℂ))) (-1) 0 := by
            have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (r s : ℂ)).const_sub (z α)
            simpa using this
          simpa using h1.mul_const (∏ γ ∈ Finset.univ.erase β, (z α - z γ))
        have hBval : B α' (Sum.inl s) = -(∏ γ ∈ Finset.univ.erase β, (z α - z γ)) := by
          change (V * MC) α β = _
          exact hderiv.unique hd2
        rw [hBval]
        rcases α' with a' | (a' | a')
        · by_cases h : a' = s
          · subst h; simp [Matrix.fromBlocks, Matrix.diagonal, Pderiv, α, β]; rfl
          · have hα_mem : α ∈ Finset.univ.erase β :=
              Finset.mem_erase.mpr ⟨fun heq => h (by simpa [α, β] using (eRoots k m).injective heq), Finset.mem_univ _⟩
            have h0 : ∏ γ ∈ Finset.univ.erase β, (z α - z γ) = 0 :=
              Finset.prod_eq_zero hα_mem (sub_self _)
            simp [Matrix.fromBlocks, Matrix.diagonal, h, h0]
        · have hα_mem : α ∈ Finset.univ.erase β :=
            Finset.mem_erase.mpr ⟨fun heq => (by cases ((eRoots k m).injective heq)), Finset.mem_univ _⟩
          have h0 : ∏ γ ∈ Finset.univ.erase β, (z α - z γ) = 0 :=
            Finset.prod_eq_zero (f := fun γ => z α - z γ) hα_mem (sub_self (z α))
          simp [Matrix.fromBlocks, h0]
        · have hα_mem : α ∈ Finset.univ.erase β :=
            Finset.mem_erase.mpr ⟨fun heq => (by cases ((eRoots k m).injective heq)), Finset.mem_univ _⟩
          have h0 : ∏ γ ∈ Finset.univ.erase β, (z α - z γ) = 0 :=
            Finset.prod_eq_zero (f := fun γ => z α - z γ) hα_mem (sub_self (z α))
          simp [Matrix.fromBlocks, h0]
      · -- β' = inr (inl s) (u_s)
        set β1 := eRoots k m (Sum.inr (Sum.inl s))
        set β2 := eRoots k m (Sum.inr (Sum.inr s))
        have hβ12 : β2 ≠ β1 := fun h => by cases ((eRoots k m).injective h)
        have hfun : (fun t : ℝ => ∏ γ : Fin d, (z α - rootVec k m
            ((flatEquiv k m).symm (x + t • EuclideanSpace.single β1.castSucc 1)).1 γ)) =
            fun t : ℝ => (z α - (z β1 + (t : ℂ))) * (z α - (z β2 + (t : ℂ))) *
              ∏ γ ∈ (Finset.univ.erase β1).erase β2, (z α - z γ) := by
          ext t
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ β1),
            ← Finset.mul_prod_erase (Finset.univ.erase β1) _ (Finset.mem_erase.mpr ⟨hβ12, Finset.mem_univ _⟩),
            ← mul_assoc]
          congr 1
          · congr 1
            · have hne21 : β2.castSucc ≠ β1.castSucc := fun h => hβ12 (Fin.castSucc_injective _ h)
              simp [rootVec, β1, β2, flatEquiv_symm_u, flatEquiv_symm_v, heAll_eq, hne21, z, q]
              ring
            · have hne21 : β2.castSucc ≠ β1.castSucc := fun h => hβ12 (Fin.castSucc_injective _ h)
              simp [rootVec, β1, β2, flatEquiv_symm_u, flatEquiv_symm_v, heAll_eq, hne21, z, q]
              ring
          · refine Finset.prod_congr rfl fun γ hγ => ?_
            have hne2 : γ ≠ β2 := Finset.ne_of_mem_erase hγ
            have hne1 : γ ≠ β1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hγ)
            congr 1
            unfold rootVec
            rcases hγ' : (eRoots k m).symm γ with i | (j | j)
            · have hne_c : (eRoots k m (Sum.inl i)).castSucc ≠ β1.castSucc := fun h => by
                cases ((eRoots k m).injective (Fin.castSucc_injective _ h))
              simp [flatEquiv_symm_r, heAll_eq, hne_c, z, rootVec, hγ', q]
            · have hjs : j ≠ s := fun h => hne1 (by rw [← (eRoots k m).apply_symm_apply γ, hγ', h])
              have hne_u : (eRoots k m (Sum.inr (Sum.inl j))).castSucc ≠ β1.castSucc := fun h =>
                hjs (by simpa [β1] using (eRoots k m).injective (Fin.castSucc_injective _ h))
              have hne_v : (eRoots k m (Sum.inr (Sum.inr j))).castSucc ≠ β1.castSucc := fun h => by
                cases ((eRoots k m).injective (Fin.castSucc_injective _ h))
              simp [flatEquiv_symm_u, flatEquiv_symm_v, heAll_eq,
                hne_u, hne_v, z, rootVec, hγ', q]
            · have hjs : j ≠ s := fun h => hne2 (by rw [← (eRoots k m).apply_symm_apply γ, hγ', h])
              have hne_u : (eRoots k m (Sum.inr (Sum.inl j))).castSucc ≠ β1.castSucc := fun h =>
                hjs (by simpa [β1] using (eRoots k m).injective (Fin.castSucc_injective _ h))
              have hne_v : (eRoots k m (Sum.inr (Sum.inr j))).castSucc ≠ β1.castSucc := fun h => by
                cases ((eRoots k m).injective (Fin.castSucc_injective _ h))
              simp [flatEquiv_symm_u, flatEquiv_symm_v, heAll_eq,
                hne_u, hne_v, z, rootVec, hγ', q]
        rw [hfun] at hderiv
        have hd1 : HasDerivAt (fun t : ℝ => z α - (z β1 + (t : ℂ))) (-1) 0 := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (z β1)).const_sub (z α)
        have hd2 : HasDerivAt (fun t : ℝ => z α - (z β2 + (t : ℂ))) (-1) 0 := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (z β2)).const_sub (z α)
        have hdmul := (hd1.mul hd2).mul_const (∏ γ ∈ (Finset.univ.erase β1).erase β2, (z α - z γ))
        have hBval : B α' (Sum.inr (Sum.inl s)) =
            (-1 * (z α - z β2) + (z α - z β1) * -1) *
              ∏ γ ∈ (Finset.univ.erase β1).erase β2, (z α - z γ) := by
          change (V * MC) α β = _
          simpa using hderiv.unique hdmul
        rw [hBval]
        rcases α' with a' | (a' | a')
        · have hα_mem : α ∈ (Finset.univ.erase β1).erase β2 :=
            Finset.mem_erase.mpr ⟨fun h => (by cases ((eRoots k m).injective h)),
              Finset.mem_erase.mpr ⟨fun h => (by cases ((eRoots k m).injective h)), Finset.mem_univ _⟩⟩
          have h0 : ∏ γ ∈ (Finset.univ.erase β1).erase β2, (z α - z γ) = 0 :=
            Finset.prod_eq_zero (f := fun γ => z α - z γ) hα_mem (sub_self (z α))
          simp [Matrix.fromBlocks, h0]
        · by_cases h : a' = s
          · subst h
            simp only [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq, Pderiv]
            have hprod : (z β1 - z β2) * ∏ γ ∈ (Finset.univ.erase β1).erase β2, (z β1 - z γ) =
                ∏ γ ∈ Finset.univ.erase β1, (z β1 - z γ) :=
              Finset.mul_prod_erase (Finset.univ.erase β1) (fun γ => z β1 - z γ)
                (Finset.mem_erase.mpr ⟨hβ12, Finset.mem_univ _⟩)
            change (-1 * (z β1 - z β2) + (z β1 - z β1) * -1) *
                ∏ γ ∈ (Finset.univ.erase β1).erase β2, (z β1 - z γ) =
              -(∏ γ ∈ Finset.univ.erase β1, (z β1 - z γ))
            rw [sub_self, zero_mul, add_zero, neg_one_mul, neg_mul, hprod]
          · have hα_mem : α ∈ (Finset.univ.erase β1).erase β2 :=
              Finset.mem_erase.mpr ⟨fun heq => (by cases ((eRoots k m).injective heq)),
                Finset.mem_erase.mpr ⟨fun heq => h (by simpa [α, β1] using (eRoots k m).injective heq),
                  Finset.mem_univ _⟩⟩
            have h0 : ∏ γ ∈ (Finset.univ.erase β1).erase β2, (z α - z γ) = 0 :=
              Finset.prod_eq_zero (f := fun γ => z α - z γ) hα_mem (sub_self (z α))
            simp [Matrix.fromBlocks, Matrix.diagonal, h, h0]
        · by_cases h : a' = s
          · subst h
            simp only [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁, Matrix.diagonal_apply_eq, Pderiv]
            have hsw : (Finset.univ.erase β1).erase β2 = (Finset.univ.erase β2).erase β1 :=
              Finset.erase_right_comm
            have hprod : (z β2 - z β1) * ∏ γ ∈ (Finset.univ.erase β1).erase β2, (z β2 - z γ) =
                ∏ γ ∈ Finset.univ.erase β2, (z β2 - z γ) := by
              rw [hsw]
              exact Finset.mul_prod_erase (Finset.univ.erase β2) (fun γ => z β2 - z γ)
                (Finset.mem_erase.mpr ⟨hβ12.symm, Finset.mem_univ _⟩)
            change (-1 * (z β2 - z β2) + (z β2 - z β1) * -1) *
                ∏ γ ∈ (Finset.univ.erase β1).erase β2, (z β2 - z γ) =
              -(∏ γ ∈ Finset.univ.erase β2, (z β2 - z γ))
            rw [sub_self, mul_zero, zero_add, mul_neg_one, neg_mul, hprod]
          · have hα_mem : α ∈ (Finset.univ.erase β1).erase β2 :=
              Finset.mem_erase.mpr ⟨fun heq => h (by simpa [α, β2] using (eRoots k m).injective heq),
                Finset.mem_erase.mpr ⟨fun heq => (by cases ((eRoots k m).injective heq)),
                  Finset.mem_univ _⟩⟩
            have h0 : ∏ γ ∈ (Finset.univ.erase β1).erase β2, (z α - z γ) = 0 :=
              Finset.prod_eq_zero (f := fun γ => z α - z γ) hα_mem (sub_self (z α))
            simp [Matrix.fromBlocks, Matrix.diagonal, h, h0]
      · -- β' = inr (inr s) (v_s)
        set β1 := eRoots k m (Sum.inr (Sum.inl s))
        set β2 := eRoots k m (Sum.inr (Sum.inr s))
        have hβ12 : β2 ≠ β1 := fun h => by cases ((eRoots k m).injective h)
        have hfun : (fun t : ℝ => ∏ γ : Fin d, (z α - rootVec k m
            ((flatEquiv k m).symm (x + t • EuclideanSpace.single β2.castSucc 1)).1 γ)) =
            fun t : ℝ => (z α - (z β1 + Complex.I * (t : ℂ))) * (z α - (z β2 - Complex.I * (t : ℂ))) *
              ∏ γ ∈ (Finset.univ.erase β1).erase β2, (z α - z γ) := by
          ext t
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ β1),
            ← Finset.mul_prod_erase (Finset.univ.erase β1) _ (Finset.mem_erase.mpr ⟨hβ12, Finset.mem_univ _⟩),
            ← mul_assoc]
          congr 1
          · congr 1
            · have hne12 : β1.castSucc ≠ β2.castSucc := fun h => hβ12.symm (Fin.castSucc_injective _ h)
              simp [rootVec, β1, β2, flatEquiv_symm_u, flatEquiv_symm_v, heAll_eq, hne12, z, q]
              ring
            · have hne12 : β1.castSucc ≠ β2.castSucc := fun h => hβ12.symm (Fin.castSucc_injective _ h)
              simp [rootVec, β1, β2, flatEquiv_symm_u, flatEquiv_symm_v, heAll_eq, hne12, z, q]
              ring
          · refine Finset.prod_congr rfl fun γ hγ => ?_
            have hne2 : γ ≠ β2 := Finset.ne_of_mem_erase hγ
            have hne1 : γ ≠ β1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hγ)
            congr 1
            unfold rootVec
            rcases hγ' : (eRoots k m).symm γ with i | (j | j)
            · have hne_c : (eRoots k m (Sum.inl i)).castSucc ≠ β2.castSucc := fun h => by
                cases ((eRoots k m).injective (Fin.castSucc_injective _ h))
              simp [flatEquiv_symm_r, heAll_eq, hne_c, z, rootVec, hγ', q]
            · have hjs : j ≠ s := fun h => hne1 (by rw [← (eRoots k m).apply_symm_apply γ, hγ', h])
              have hne_u : (eRoots k m (Sum.inr (Sum.inl j))).castSucc ≠ β2.castSucc := fun h => by
                cases ((eRoots k m).injective (Fin.castSucc_injective _ h))
              have hne_v : (eRoots k m (Sum.inr (Sum.inr j))).castSucc ≠ β2.castSucc := fun h =>
                hjs (by simpa [β2] using (eRoots k m).injective (Fin.castSucc_injective _ h))
              simp [flatEquiv_symm_u, flatEquiv_symm_v, heAll_eq,
                hne_u, hne_v, z, rootVec, hγ', q]
            · have hjs : j ≠ s := fun h => hne2 (by rw [← (eRoots k m).apply_symm_apply γ, hγ', h])
              have hne_u : (eRoots k m (Sum.inr (Sum.inl j))).castSucc ≠ β2.castSucc := fun h => by
                cases ((eRoots k m).injective (Fin.castSucc_injective _ h))
              have hne_v : (eRoots k m (Sum.inr (Sum.inr j))).castSucc ≠ β2.castSucc := fun h =>
                hjs (by simpa [β2] using (eRoots k m).injective (Fin.castSucc_injective _ h))
              simp [flatEquiv_symm_u, flatEquiv_symm_v, heAll_eq,
                hne_u, hne_v, z, rootVec, hγ', q]
        rw [hfun] at hderiv
        have hd1 : HasDerivAt (fun t : ℝ => z α - (z β1 + Complex.I * (t : ℂ))) (-Complex.I) 0 := by
          simpa using (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add (z β1)).const_sub (z α)
        have hd2 : HasDerivAt (fun t : ℝ => z α - (z β2 - Complex.I * (t : ℂ))) Complex.I 0 := by
          have := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_sub (z β2)).const_sub (z α)
          simpa using this
        have hdmul := (hd1.mul hd2).mul_const (∏ γ ∈ (Finset.univ.erase β1).erase β2, (z α - z γ))
        have hBval : B α' (Sum.inr (Sum.inr s)) =
            (-Complex.I * (z α - z β2) + (z α - z β1) * Complex.I) *
              ∏ γ ∈ (Finset.univ.erase β1).erase β2, (z α - z γ) := by
          change (V * MC) α β = _
          simpa using hderiv.unique hdmul
        rw [hBval]
        rcases α' with a' | (a' | a')
        · have hα_mem : α ∈ (Finset.univ.erase β1).erase β2 :=
            Finset.mem_erase.mpr ⟨fun h => (by cases ((eRoots k m).injective h)),
              Finset.mem_erase.mpr ⟨fun h => (by cases ((eRoots k m).injective h)), Finset.mem_univ _⟩⟩
          have h0 : ∏ γ ∈ (Finset.univ.erase β1).erase β2, (z α - z γ) = 0 :=
            Finset.prod_eq_zero (f := fun γ => z α - z γ) hα_mem (sub_self (z α))
          simp [Matrix.fromBlocks, h0]
        · by_cases h : a' = s
          · subst h
            simp only [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂, Matrix.diagonal_apply_eq, Pderiv]
            have hprod : (z β1 - z β2) * ∏ γ ∈ (Finset.univ.erase β1).erase β2, (z β1 - z γ) =
                ∏ γ ∈ Finset.univ.erase β1, (z β1 - z γ) :=
              Finset.mul_prod_erase (Finset.univ.erase β1) (fun γ => z β1 - z γ)
                (Finset.mem_erase.mpr ⟨hβ12, Finset.mem_univ _⟩)
            change (-Complex.I * (z β1 - z β2) + (z β1 - z β1) * Complex.I) *
                ∏ γ ∈ (Finset.univ.erase β1).erase β2, (z β1 - z γ) =
              -Complex.I * ∏ γ ∈ Finset.univ.erase β1, (z β1 - z γ)
            rw [sub_self, zero_mul, add_zero, mul_assoc, hprod]
          · have hα_mem : α ∈ (Finset.univ.erase β1).erase β2 :=
              Finset.mem_erase.mpr ⟨fun heq => (by cases ((eRoots k m).injective heq)),
                Finset.mem_erase.mpr ⟨fun heq => h (by simpa [α, β1] using (eRoots k m).injective heq),
                  Finset.mem_univ _⟩⟩
            have h0 : ∏ γ ∈ (Finset.univ.erase β1).erase β2, (z α - z γ) = 0 :=
              Finset.prod_eq_zero (f := fun γ => z α - z γ) hα_mem (sub_self (z α))
            simp [Matrix.fromBlocks, Matrix.diagonal, h, h0]
        · by_cases h : a' = s
          · subst h
            simp only [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq, Pderiv]
            have hsw : (Finset.univ.erase β1).erase β2 = (Finset.univ.erase β2).erase β1 :=
              Finset.erase_right_comm
            have hprod : (z β2 - z β1) * ∏ γ ∈ (Finset.univ.erase β1).erase β2, (z β2 - z γ) =
                ∏ γ ∈ Finset.univ.erase β2, (z β2 - z γ) := by
              rw [hsw]
              exact Finset.mul_prod_erase (Finset.univ.erase β2) (fun γ => z β2 - z γ)
                (Finset.mem_erase.mpr ⟨hβ12.symm, Finset.mem_univ _⟩)
            change (-Complex.I * (z β2 - z β2) + (z β2 - z β1) * Complex.I) *
                ∏ γ ∈ (Finset.univ.erase β1).erase β2, (z β2 - z γ) =
              Complex.I * ∏ γ ∈ Finset.univ.erase β2, (z β2 - z γ)
            rw [sub_self, mul_zero, zero_add, mul_comm (z β2 - z β1) Complex.I, mul_assoc, hprod]
          · have hα_mem : α ∈ (Finset.univ.erase β1).erase β2 :=
              Finset.mem_erase.mpr ⟨fun heq => h (by simpa [α, β2] using (eRoots k m).injective heq),
                Finset.mem_erase.mpr ⟨fun heq => (by cases ((eRoots k m).injective heq)),
                  Finset.mem_univ _⟩⟩
            have h0 : ∏ γ ∈ (Finset.univ.erase β1).erase β2, (z α - z γ) = 0 :=
              Finset.prod_eq_zero (f := fun γ => z α - z γ) hα_mem (sub_self (z α))
            simp [Matrix.fromBlocks, Matrix.diagonal, h, h0]
    -- Now compute B.det!
    have hB_det_val : ‖B.det‖ = (2 : ℝ) ^ m * ∏ α : Fin d, ‖Pderiv α‖ := by
      rw [hB_eq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal]
      set D1 := Matrix.diagonal (fun s : Fin m => Pderiv (eRoots k m (Sum.inr (Sum.inl s))))
      set D2 := Matrix.diagonal (fun s : Fin m => Pderiv (eRoots k m (Sum.inr (Sum.inr s))))
      have hblock_fac : Matrix.fromBlocks
            (Matrix.diagonal (fun s : Fin m => -Pderiv (eRoots k m (Sum.inr (Sum.inl s)))))
            (Matrix.diagonal (fun s : Fin m => -Complex.I * Pderiv (eRoots k m (Sum.inr (Sum.inl s)))))
            (Matrix.diagonal (fun s : Fin m => -Pderiv (eRoots k m (Sum.inr (Sum.inr s)))))
            (Matrix.diagonal (fun s : Fin m => Complex.I * Pderiv (eRoots k m (Sum.inr (Sum.inr s))))) =
          Matrix.fromBlocks D1 0 0 D2 *
            (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 1 1 *
              Matrix.fromBlocks (-1 : Matrix (Fin m) (Fin m) ℂ) (-Complex.I • 1) 0 ((2 * Complex.I) • 1)) := by
        rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        simp only [one_mul, mul_zero, zero_mul, add_zero, zero_add, mul_neg, mul_one, mul_add,
          Algebra.mul_smul_comm, neg_smul]
        congr 1 <;> ext i j <;> simp [D1, D2, Matrix.diagonal] <;> split_ifs <;> ring
      rw [hblock_fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂,
        Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
        Matrix.det_one, mul_one, one_mul, Matrix.det_neg, Matrix.det_one, Matrix.det_smul,
        Matrix.det_one, Fintype.card_fin, Matrix.det_diagonal, Matrix.det_diagonal]
      simp only [norm_mul, norm_prod, norm_neg, norm_pow, Complex.norm_I, norm_one,
        Complex.norm_ofNat, mul_one, one_pow]
      -- Combine the three products over Fin k, Fin m, Fin m into Fin d via eRoots k m
      have hprod_d : ∏ α : Fin d, ‖Pderiv α‖ =
          (∏ s : Fin k, ‖Pderiv (eRoots k m (Sum.inl s))‖) *
            ((∏ s : Fin m, ‖Pderiv (eRoots k m (Sum.inr (Sum.inl s)))‖) *
              (∏ s : Fin m, ‖Pderiv (eRoots k m (Sum.inr (Sum.inr s)))‖)) := by
        rw [← Equiv.prod_comp (eRoots k m) (fun α => ‖Pderiv α‖),
          Fintype.prod_sum_type, Fintype.prod_sum_type]
      rw [hprod_d]
      ring
    -- Finally, relate ∏ α, ‖Pderiv α‖ to ‖V.det‖^2
    have hPderiv_sq : ∏ α : Fin d, ‖Pderiv α‖ = ‖V.det‖ ^ 2 := by
      rw [Matrix.det_vandermonde, norm_prod, sq]
      simp_rw [norm_prod]
      have hsplit : ∀ α : Fin d, ∏ γ ∈ Finset.univ.erase α, ‖z α - z γ‖ =
          (∏ γ ∈ Finset.Ioi α, ‖z γ - z α‖) * (∏ γ ∈ Finset.Iio α, ‖z α - z γ‖) := by
        intro α
        have hu : Finset.univ.erase α = Finset.Ioi α ∪ Finset.Iio α := by
          ext γ
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_Ioi, Finset.mem_Iio]
          exact ne_iff_lt_or_gt.trans or_comm
        have hdisj : Disjoint (Finset.Ioi α) (Finset.Iio α) :=
          Finset.disjoint_left.mpr fun γ h1 h2 => lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2)
        rw [hu, Finset.prod_union hdisj]
        congr 1
        refine Finset.prod_congr rfl fun γ _ => norm_sub_rev _ _
      simp_rw [Pderiv, norm_prod, hsplit, Finset.prod_mul_distrib]
      congr 1
      -- Swap order of product: ∏ α, ∏ γ < α, ‖z α - z γ‖ = ∏ γ, ∏ α > γ, ‖z α - z γ‖
      rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and] at hp ⊢
        exact hp
      · intro p1 _ p2 _ h
        cases p1; cases p2; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Sigma.ext h.2 (heq_of_eq h.1)
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
        exact ⟨⟨p.2, p.1⟩, by simp [hp], rfl⟩
      · intro p _; rfl
    have hnorm_eq : ‖V.det‖ * |M.det| = (2 : ℝ) ^ m * ‖V.det‖ ^ 2 := by
      have h1 : ‖(V * MC).det‖ = ‖V.det‖ * |M.det| := by
        rw [Matrix.det_mul, norm_mul,
          show MC.det = algebraMap ℝ ℂ M.det from (RingHom.map_det (algebraMap ℝ ℂ) M).symm,
          Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs]
      rw [← h1, ← hB_det, hB_det_val, hPderiv_sq]
    have hVnorm_pos : 0 < ‖V.det‖ := norm_pos_iff.mpr hV_ne
    nlinarith
  rw [abs_mul, abs_pow, hM_det]
  ring

/-! ### Section 5: Ordered domain W, permutation symmetry, and main theorem -/

def orderedDomain (k m : ℕ) : Set (FullCoords k m) :=
  {q : FullCoords k m | q.2 ≠ 0 ∧ (∀ j : Fin m, 0 < q.1.2.2 j) ∧
    StrictMono q.1.1 ∧ StrictMono q.1.2.1}

lemma isOpen_orderedDomain (k m : ℕ) : IsOpen (orderedDomain k m) := by
  have h1 : IsOpen {q : FullCoords k m | q.2 ≠ 0} := isOpen_ne.preimage continuous_snd
  have h2 : IsOpen {q : FullCoords k m | ∀ j : Fin m, 0 < q.1.2.2 j} := by
    have : {q : FullCoords k m | ∀ j : Fin m, 0 < q.1.2.2 j} =
        ⋂ j : Fin m, {q : FullCoords k m | 0 < q.1.2.2 j} := by ext q; simp
    rw [this]
    refine isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const ((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
  have h3 : IsOpen {q : FullCoords k m | StrictMono q.1.1} := by
    have : {q : FullCoords k m | StrictMono q.1.1} =
        ⋂ (i : Fin k), ⋂ (j : Fin k), ⋂ (_ : i < j), {q : FullCoords k m | q.1.1 i < q.1.1 j} := by
      ext q; simp [StrictMono]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
        ((continuous_apply j).comp (continuous_fst.comp continuous_fst))
  have h4 : IsOpen {q : FullCoords k m | StrictMono q.1.2.1} := by
    have : {q : FullCoords k m | StrictMono q.1.2.1} =
        ⋂ (i : Fin m), ⋂ (j : Fin m), ⋂ (_ : i < j), {q : FullCoords k m | q.1.2.1 i < q.1.2.1 j} := by
      ext q; simp [StrictMono]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_fst)))
        ((continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_fst)))
  exact h1.inter (h2.inter (h3.inter h4))

lemma rootVec_injective_of_mem_orderedDomain (k m : ℕ) {q : FullCoords k m}
    (hq : q ∈ orderedDomain k m) : Function.Injective (rootVec k m q.1) := by
  rcases hq with ⟨_, hv, hr, hu⟩
  intro α β h
  apply (eRoots k m).symm.injective
  unfold rootVec at h
  rcases hα : (eRoots k m).symm α with i1 | (j1 | j1) <;>
  rcases hβ : (eRoots k m).symm β with i2 | (j2 | j2) <;>
  simp only [hα, hβ] at h
  · congr 1; exact hr.injective (Complex.ofReal_injective h)
  · have := congrArg Complex.im h; simp at this; linarith [hv j2]
  · have := congrArg Complex.im h; simp at this; linarith [hv j2]
  · have := congrArg Complex.im h; simp at this; linarith [hv j1]
  · congr 2; exact hu.injective (by simpa using congrArg Complex.re h)
  · have := congrArg Complex.im h; simp at this; linarith [hv j1, hv j2]
  · have := congrArg Complex.im h; simp at this; linarith [hv j1]
  · have := congrArg Complex.im h; simp at this; linarith [hv j1, hv j2]
  · congr 2; exact hu.injective (by simpa using congrArg Complex.re h)

lemma injOn_coeffMap_orderedDomain (k m : ℕ) : InjOn (coeffMap k m) (orderedDomain k m) := by
  intro q1 hq1 q2 hq2 heq
  have hpoly : C q1.2 * monicPolynomial k m q1.1 = C q2.2 * monicPolynomial k m q2.1 := by
    rw [← polyOfVec_coeffMap, ← polyOfVec_coeffMap, heq]
  have ha : q1.2 = q2.2 := by
    have h1 := congrArg Polynomial.leadingCoeff hpoly
    rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C,
      (monicPolynomial_monic k m q1.1).leadingCoeff,
      (monicPolynomial_monic k m q2.1).leadingCoeff, mul_one, mul_one] at h1
    exact h1
  have hmonic : monicPolynomial k m q1.1 = monicPolynomial k m q2.1 := by
    have hCne : C q1.2 ≠ 0 := C_ne_zero.mpr hq1.1
    exact mul_left_cancel₀ hCne (ha ▸ hpoly)
  -- Real roots multiset equality gives q1.1.1 = q2.1.1
  have hr_ms : Finset.univ.val.map q1.1.1 = Finset.univ.val.map q2.1.1 := by
    rw [← monicPolynomial_roots k m q1.1 hq1.2.1, ← monicPolynomial_roots k m q2.1 hq2.2.1, hmonic]
  have hr_eq : q1.1.1 = q2.1.1 := by
    have hof : ∀ f : Fin k → ℝ, (List.ofFn f : Multiset ℝ) = Finset.univ.val.map f := fun f => by
      have hl : List.ofFn f = (List.finRange k).map f := by
        apply List.ext_getElem <;> simp
      rw [hl, ← Multiset.map_coe]
      rfl
    have hlist : (List.ofFn q1.1.1 : Multiset ℝ) = (List.ofFn q2.1.1 : Multiset ℝ) := by
      rw [hof, hof, hr_ms]
    have hperm : (List.ofFn q1.1.1).Perm (List.ofFn q2.1.1) := Multiset.coe_eq_coe.mp hlist
    have hs1 : (List.ofFn q1.1.1).Pairwise (· < ·) := List.pairwise_ofFn.mpr hq1.2.2.1
    have hs2 : (List.ofFn q2.1.1).Pairwise (· < ·) := List.pairwise_ofFn.mpr hq2.2.2.1
    have hleq : List.ofFn q1.1.1 = List.ofFn q2.1.1 :=
      hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd h1 (not_lt.mpr h2.le)) hs1 hs2
    ext i
    have := congrArg (fun l => l[i.1]?) hleq
    simpa using this
  -- Upper half-plane complex roots multiset equality gives (u1, v1) = (u2, v2)
  have hc_ms : (rootList k m q1.1 : Multiset ℂ) = (rootList k m q2.1 : Multiset ℂ) := by
    rw [← monicPolynomial_map_complex_roots, ← monicPolynomial_map_complex_roots, hmonic]
  have hupper_ms : (List.ofFn (fun j : Fin m => (q1.1.2.1 j : ℂ) + Complex.I * (q1.1.2.2 j : ℂ)) : Multiset ℂ) =
      (List.ofFn (fun j : Fin m => (q2.1.2.1 j : ℂ) + Complex.I * (q2.1.2.2 j : ℂ)) : Multiset ℂ) := by
    have hf := congrArg (Multiset.filter (fun z : ℂ => 0 < z.im)) hc_ms
    have hfilt : ∀ q : FullCoords k m, (∀ j, 0 < q.1.2.2 j) →
        Multiset.filter (fun z : ℂ => 0 < z.im) (rootList k m q.1 : Multiset ℂ) =
          (List.ofFn (fun j : Fin m => (q.1.2.1 j : ℂ) + Complex.I * (q.1.2.2 j : ℂ)) : Multiset ℂ) := by
      intro q hv
      rw [Multiset.filter_coe]
      congr 1
      unfold rootList
      rw [List.filter_append, List.filter_append]
      have h1 : (List.ofFn (fun i : Fin k => (q.1.1 i : ℂ))).filter (fun z : ℂ => decide (0 < z.im)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro z hz
        rw [List.mem_ofFn] at hz
        rcases hz with ⟨i, rfl⟩
        simp
      have h2 : (List.ofFn (fun j : Fin m => (q.1.2.1 j : ℂ) + Complex.I * (q.1.2.2 j : ℂ))).filter
          (fun z : ℂ => decide (0 < z.im)) =
          List.ofFn (fun j : Fin m => (q.1.2.1 j : ℂ) + Complex.I * (q.1.2.2 j : ℂ)) := by
        rw [List.filter_eq_self]
        intro z hz
        rw [List.mem_ofFn] at hz
        rcases hz with ⟨j, rfl⟩
        simp [hv j]
      have h3 : (List.ofFn (fun j : Fin m => (q.1.2.1 j : ℂ) - Complex.I * (q.1.2.2 j : ℂ))).filter
          (fun z : ℂ => decide (0 < z.im)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro z hz
        rw [List.mem_ofFn] at hz
        rcases hz with ⟨j, rfl⟩
        simp [not_lt.mpr (le_of_lt (neg_lt_zero.mpr (hv j)))]
      simp [h1, h2, h3]
    rw [hfilt q1 hq1.2.1, hfilt q2 hq2.2.1] at hf
    exact hf
  have hperm_c : (List.ofFn (fun j : Fin m => (q1.1.2.1 j : ℂ) + Complex.I * (q1.1.2.2 j : ℂ))).Perm
      (List.ofFn (fun j : Fin m => (q2.1.2.1 j : ℂ) + Complex.I * (q2.1.2.2 j : ℂ))) :=
    Multiset.coe_eq_coe.mp hupper_ms
  -- Since real parts are strictly increasing, the two lists are equal
  have hleq_c : List.ofFn (fun j : Fin m => (q1.1.2.1 j : ℂ) + Complex.I * (q1.1.2.2 j : ℂ)) =
      List.ofFn (fun j : Fin m => (q2.1.2.1 j : ℂ) + Complex.I * (q2.1.2.2 j : ℂ)) := by
    have hs1 : (List.ofFn (fun j : Fin m => (q1.1.2.1 j : ℂ) + Complex.I * (q1.1.2.2 j : ℂ))).Pairwise
        (fun z w => z.re < w.re) := by
      rw [List.pairwise_ofFn]
      intro i j hij
      simpa using hq1.2.2.2 hij
    have hs2 : (List.ofFn (fun j : Fin m => (q2.1.2.1 j : ℂ) + Complex.I * (q2.1.2.2 j : ℂ))).Pairwise
        (fun z w => z.re < w.re) := by
      rw [List.pairwise_ofFn]
      intro i j hij
      simpa using hq2.2.2.2 hij
    exact hperm_c.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd h1 (not_lt.mpr h2.le)) hs1 hs2
  have huv : q1.1.2 = q2.1.2 := by
    ext j
    · have := congrArg (fun l => l[j.1]?) hleq_c
      simp only [List.getElem?_ofFn, j.isLt, dite_true, Option.some.injEq] at this
      simpa using congrArg Complex.re this
    · have := congrArg (fun l => l[j.1]?) hleq_c
      simp only [List.getElem?_ofFn, j.isLt, dite_true, Option.some.injEq] at this
      simpa using congrArg Complex.im this
  exact Prod.ext (Prod.ext hr_eq huv) ha

def permAct (k m : ℕ) (σ : Equiv.Perm (Fin k) × Equiv.Perm (Fin m)) :
    FullCoords k m ≃ᵐ FullCoords k m :=
  (((MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) σ.1.symm).prodCongr
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ.2.symm).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ.2.symm))).prodCongr
    (MeasurableEquiv.refl ℝ))

@[simp] lemma permAct_r (k m : ℕ) (σ : Equiv.Perm (Fin k) × Equiv.Perm (Fin m))
    (q : FullCoords k m) (i : Fin k) :
    (permAct k m σ q).1.1 i = q.1.1 (σ.1 i) := by
  change (Equiv.piCongrLeft (fun _ : Fin k => ℝ) σ.1.symm q.1.1) i = q.1.1 (σ.1 i)
  simpa using Equiv.piCongrLeft_apply (fun _ : Fin k => ℝ) σ.1.symm q.1.1 i

@[simp] lemma permAct_u (k m : ℕ) (σ : Equiv.Perm (Fin k) × Equiv.Perm (Fin m))
    (q : FullCoords k m) (j : Fin m) :
    (permAct k m σ q).1.2.1 j = q.1.2.1 (σ.2 j) := by
  change (Equiv.piCongrLeft (fun _ : Fin m => ℝ) σ.2.symm q.1.2.1) j = q.1.2.1 (σ.2 j)
  simpa using Equiv.piCongrLeft_apply (fun _ : Fin m => ℝ) σ.2.symm q.1.2.1 j

@[simp] lemma permAct_v (k m : ℕ) (σ : Equiv.Perm (Fin k) × Equiv.Perm (Fin m))
    (q : FullCoords k m) (j : Fin m) :
    (permAct k m σ q).1.2.2 j = q.1.2.2 (σ.2 j) := by
  change (Equiv.piCongrLeft (fun _ : Fin m => ℝ) σ.2.symm q.1.2.2) j = q.1.2.2 (σ.2 j)
  simpa using Equiv.piCongrLeft_apply (fun _ : Fin m => ℝ) σ.2.symm q.1.2.2 j

@[simp] lemma permAct_a (k m : ℕ) (σ : Equiv.Perm (Fin k) × Equiv.Perm (Fin m))
    (q : FullCoords k m) :
    (permAct k m σ q).2 = q.2 := rfl

lemma measurePreserving_permAct (k m : ℕ) (σ : Equiv.Perm (Fin k) × Equiv.Perm (Fin m)) :
    MeasurePreserving (permAct k m σ) (integrationMeasure k m) (integrationMeasure k m) := by
  unfold permAct integrationMeasure
  exact ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.1.symm).prod
    ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.2.symm).prod
      (volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.2.symm))).prod (MeasurePreserving.id _)

lemma absoluteVandermonde_perm {l1 l2 : List ℂ} (h : l1.Perm l2) :
    absoluteVandermonde l1 = absoluteVandermonde l2 := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    simp only [absoluteVandermonde, ih]
    congr 1
    exact (h.map (fun w => ‖x - w‖)).prod_eq
  | swap x y l =>
    simp only [absoluteVandermonde, List.map_cons, List.prod_cons]
    rw [norm_sub_rev y x]
    ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma density_permAct (k m : ℕ) (σ : Equiv.Perm (Fin k) × Equiv.Perm (Fin m)) (q : FullCoords k m) :
    density k m (permAct k m σ q) = density k m q := by
  unfold density
  have ha : (permAct k m σ q).2 = q.2 := rfl
  have hpoly : monicPolynomial k m (permAct k m σ q).1 = monicPolynomial k m q.1 := by
    unfold monicPolynomial
    congr 1
    · simp_rw [permAct_r]
      exact Equiv.prod_comp σ.1 (fun i => X - C (q.1.1 i))
    · simp_rw [permAct_u, permAct_v]
      exact Equiv.prod_comp σ.2 (fun j => X ^ 2 - C (2 * q.1.2.1 j) * X + C (q.1.2.1 j ^ 2 + q.1.2.2 j ^ 2))
  have hsq : coefficientSqSum k m (permAct k m σ q).1 = coefficientSqSum k m q.1 := by
    simp [coefficientSqSum, hpoly]
  have hperm : (rootList k m (permAct k m σ q).1).Perm (rootList k m q.1) := by
    rw [← Multiset.coe_eq_coe, ← monicPolynomial_map_complex_roots, ← monicPolynomial_map_complex_roots, hpoly]
  rw [ha, hsq, absoluteVandermonde_perm hperm]

def badSet (k m : ℕ) : Set (FullCoords k m) :=
  {q : FullCoords k m | q.2 = 0 ∨ (∃ i j : Fin k, i ≠ j ∧ q.1.1 i = q.1.1 j) ∨
    (∃ i j : Fin m, i ≠ j ∧ q.1.2.1 i = q.1.2.1 j)}

lemma measure_badSet_eq_zero (k m : ℕ) : integrationMeasure k m (badSet k m) = 0 := by
  have hmp := measurePreserving_flatEquiv k m
  have hsub_zero : ∀ S : Set (Space (k + 2 * m)), volume S = 0 →
      integrationMeasure k m ((flatEquiv k m) ⁻¹' S) = 0 := by
    intro S hS
    exact (hmp.measure_preimage (NullMeasurableSet.of_null hS)).trans hS
  have hhyper : ∀ (v : Space (k + 2 * m) →L[ℝ] ℝ), v ≠ 0 →
      volume {x : Space (k + 2 * m) | v x = 0} = 0 := by
    intro v hv
    have hlt : LinearMap.ker v.toLinearMap ≠ ⊤ := by
      intro htop
      apply hv
      ext x
      have hx : x ∈ LinearMap.ker v.toLinearMap := htop.symm ▸ Submodule.mem_top
      exact hx
    exact Measure.addHaar_submodule volume (LinearMap.ker v.toLinearMap) hlt
  have hbad_sub : badSet k m ⊆
      ((flatEquiv k m) ⁻¹' {x | EuclideanSpace.proj (Fin.last (k + 2 * m)) x = 0}) ∪
      (⋃ i : Fin k, ⋃ j : Fin k, ⋃ (_ : i ≠ j),
        (flatEquiv k m) ⁻¹' {x : Space (k + 2 * m) |
          ((EuclideanSpace.proj (𝕜 := ℝ) (eAll k m (Sum.inl (Sum.inl i))) -
            EuclideanSpace.proj (𝕜 := ℝ) (eAll k m (Sum.inl (Sum.inl j)))) : Space (k + 2 * m) →L[ℝ] ℝ) x = 0}) ∪
      (⋃ i : Fin m, ⋃ j : Fin m, ⋃ (_ : i ≠ j),
        (flatEquiv k m) ⁻¹' {x : Space (k + 2 * m) |
          ((EuclideanSpace.proj (𝕜 := ℝ) (eAll k m (Sum.inl (Sum.inr (Sum.inl i)))) -
            EuclideanSpace.proj (𝕜 := ℝ) (eAll k m (Sum.inl (Sum.inr (Sum.inl j))))) : Space (k + 2 * m) →L[ℝ] ℝ) x = 0}) := by
    intro q hq
    rcases hq with ha | ⟨i, j, hij, hrij⟩ | ⟨i, j, hij, huij⟩
    · left; left
      change (flatEquiv k m q) (Fin.last (k + 2 * m)) = 0
      rw [← flatEquiv_symm_a, MeasurableEquiv.symm_apply_apply]
      exact ha
    · left; right
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij, ?_⟩⟩⟩
      change (flatEquiv k m q) (eAll k m (Sum.inl (Sum.inl i))) -
        (flatEquiv k m q) (eAll k m (Sum.inl (Sum.inl j))) = 0
      rw [← flatEquiv_symm_r, ← flatEquiv_symm_r, MeasurableEquiv.symm_apply_apply, hrij, sub_self]
    · right
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij, ?_⟩⟩⟩
      change (flatEquiv k m q) (eAll k m (Sum.inl (Sum.inr (Sum.inl i)))) -
        (flatEquiv k m q) (eAll k m (Sum.inl (Sum.inr (Sum.inl j)))) = 0
      rw [← flatEquiv_symm_u, ← flatEquiv_symm_u, MeasurableEquiv.symm_apply_apply, huij, sub_self]
  refine measure_mono_null hbad_sub (measure_union_null (measure_union_null ?_ ?_) ?_)
  · refine hsub_zero _ (hhyper _ ?_)
    intro h0
    have := congrArg (fun f => f (EuclideanSpace.single (Fin.last (k + 2 * m)) 1)) h0
    simp at this
  · refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_
    refine hsub_zero _ (hhyper _ ?_)
    intro h0
    have hne : eAll k m (Sum.inl (Sum.inl i)) ≠ eAll k m (Sum.inl (Sum.inl j)) := fun h =>
      hij (by simpa using (eAll k m).injective h)
    have := congrArg (fun f => f (EuclideanSpace.single (eAll k m (Sum.inl (Sum.inl i))) 1)) h0
    simp [hne.symm] at this
  · refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_
    refine hsub_zero _ (hhyper _ ?_)
    intro h0
    have hne : eAll k m (Sum.inl (Sum.inr (Sum.inl i))) ≠ eAll k m (Sum.inl (Sum.inr (Sum.inl j))) := fun h =>
      hij (by simpa using (eAll k m).injective h)
    have := congrArg (fun f => f (EuclideanSpace.single (eAll k m (Sum.inl (Sum.inr (Sum.inl i)))) 1)) h0
    simp [hne.symm] at this

lemma upperConfigurations_diff_badSet (k m : ℕ) :
    upperConfigurations k m \ badSet k m =
      ⋃ σ : Equiv.Perm (Fin k) × Equiv.Perm (Fin m), permAct k m σ '' orderedDomain k m := by
  ext q
  constructor
  · rintro ⟨hv, hnb⟩
    simp only [badSet, Set.mem_setOf_eq, not_or, not_exists, not_and] at hnb
    rcases hnb with ⟨ha, hr_inj, hu_inj⟩
    have hr_inj' : Function.Injective q.1.1 := fun i j h => by
      by_contra hne; exact hr_inj i j hne h
    have hu_inj' : Function.Injective q.1.2.1 := fun i j h => by
      by_contra hne; exact hu_inj i j hne h
    set σ1 : Equiv.Perm (Fin k) := (Tuple.sort q.1.1).symm
    set σ2 : Equiv.Perm (Fin m) := (Tuple.sort q.1.2.1).symm
    refine Set.mem_iUnion.mpr ⟨(σ1, σ2), (permAct k m (σ1, σ2)).symm q, ?_, by simp⟩
    refine ⟨ha, fun j => hv (σ2.symm j), ?_, ?_⟩
    · intro i j hij
      exact lt_of_le_of_ne (Tuple.monotone_sort q.1.1 hij.le)
        (fun h => hij.ne ((Tuple.sort q.1.1).injective (hr_inj' h)))
    · intro i j hij
      exact lt_of_le_of_ne (Tuple.monotone_sort q.1.2.1 hij.le)
        (fun h => hij.ne ((Tuple.sort q.1.2.1).injective (hu_inj' h)))
  · rintro ⟨_, ⟨σ, rfl⟩, q0, hq0, rfl⟩
    refine ⟨fun j => by simpa using hq0.2.1 (σ.2 j), ?_⟩
    simp only [badSet, Set.mem_setOf_eq, not_or, not_exists, not_and, permAct_r, permAct_u, permAct_a]
    refine ⟨hq0.1, fun i j hij h => hij (σ.1.injective (hq0.2.2.1.injective h)),
      fun i j hij h => hij (σ.2.injective (hq0.2.2.2.injective h))⟩

lemma pairwise_disjoint_permAct_orderedDomain (k m : ℕ) :
    Pairwise (fun σ1 σ2 : Equiv.Perm (Fin k) × Equiv.Perm (Fin m) =>
      Disjoint (permAct k m σ1 '' orderedDomain k m) (permAct k m σ2 '' orderedDomain k m)) := by
  intro σ1 σ2 hne
  rw [Set.disjoint_left]
  rintro q ⟨q1, hq1, rfl⟩ ⟨q2, hq2, h2⟩
  apply hne
  have heq1 : q1.1.1 ∘ σ1.1 = q2.1.1 ∘ σ2.1 := by
    ext i
    have := congrFun (congrArg (fun x : FullCoords k m => x.1.1) h2) i
    simpa [permAct_r] using this.symm
  have heq2 : q1.1.2.1 ∘ σ1.2 = q2.1.2.1 ∘ σ2.2 := by
    ext j
    have := congrFun (congrArg (fun x : FullCoords k m => x.1.2.1) h2) j
    simpa [permAct_u] using this.symm
  -- If f1 ∘ σ1 = f2 ∘ σ2 with f1, f2 StrictMono on Fin n, then σ1 = σ2
  have hsm_perm : ∀ {n : ℕ} {f1 f2 : Fin n → ℝ} {τ1 τ2 : Equiv.Perm (Fin n)},
      StrictMono f1 → StrictMono f2 → f1 ∘ τ1 = f2 ∘ τ2 → τ1 = τ2 := by
    intro n f1 f2 τ1 τ2 hf1 hf2 hcomp
    have hsm_le : ∀ (g : Fin n → Fin n), StrictMono g → ∀ i : Fin n, i ≤ g i := by
      intro g hg i
      rcases i with ⟨m, hm⟩
      induction m with
      | zero => exact Fin.mk_le_mk.mpr (Nat.zero_le _)
      | succ m ih =>
        have hm' : m < n := Nat.lt_of_succ_lt hm
        have h1 : m ≤ (g ⟨m, hm'⟩).val := ih hm'
        have h2 : (g ⟨m, hm'⟩).val < (g ⟨m + 1, hm⟩).val := hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
        exact Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2))
    have hsm : StrictMono (τ1 ∘ τ2.symm) := by
      intro i j hij
      have h1 : f2 i < f2 j := hf2 hij
      have h2 : f1 (τ1 (τ2.symm i)) = f2 i := by
        have := congrFun hcomp (τ2.symm i); simpa using this
      have h3 : f1 (τ1 (τ2.symm j)) = f2 j := by
        have := congrFun hcomp (τ2.symm j); simpa using this
      rw [← h2, ← h3] at h1
      exact hf1.lt_iff_lt.mp h1
    have hsm_inv : StrictMono (τ2 ∘ τ1.symm) := by
      intro i j hij
      have h1 : f1 i < f1 j := hf1 hij
      have h2 : f2 (τ2 (τ1.symm i)) = f1 i := by
        have := congrFun hcomp (τ1.symm i); simpa using this.symm
      have h3 : f2 (τ2 (τ1.symm j)) = f1 j := by
        have := congrFun hcomp (τ1.symm j); simpa using this.symm
      rw [← h2, ← h3] at h1
      exact hf2.lt_iff_lt.mp h1
    have hid : ∀ i : Fin n, τ1 (τ2.symm i) = i := fun i =>
      le_antisymm (by
        have hle := hsm_le (τ2 ∘ τ1.symm) hsm_inv (τ1 (τ2.symm i))
        simpa using hle) (hsm_le (τ1 ∘ τ2.symm) hsm i)
    exact Equiv.ext fun i => by simpa using hid (τ2 i)
  exact Prod.ext (hsm_perm hq1.2.2.1 hq2.2.2.1 heq1) (hsm_perm hq1.2.2.2 hq2.2.2.2 heq2)

lemma main_integrable_and_integral (k m : ℕ) :
    IntegrableOn (density k m) (upperConfigurations k m) (integrationMeasure k m) ∧
      integralProbability k m = ∫ x in coeffMap k m '' orderedDomain k m, gaussDensity (k + 2 * m) x := by
  set d := k + 2 * m
  set W := orderedDomain k m
  set W' : Set (Space d) := flatEquiv k m '' W
  have hW_meas : MeasurableSet W := (isOpen_orderedDomain k m).measurableSet
  have hW'_meas : MeasurableSet W' := (flatEquiv k m).measurableEmbedding.measurableSet_image.mpr hW_meas
  have hPhi_inj : InjOn (Phi k m) W' := by
    rintro x1 ⟨q1, hq1, rfl⟩ x2 ⟨q2, hq2, rfl⟩ heq
    simp only [Phi, MeasurableEquiv.symm_apply_apply] at heq
    rw [injOn_coeffMap_orderedDomain k m hq1 hq2 heq]
  have hPhi_fderiv : ∀ x ∈ W', HasFDerivWithinAt (Phi k m) (fderiv ℝ (Phi k m) x) W' x :=
    fun x _ => (differentiable_Phi k m x).hasFDerivAt.hasFDerivWithinAt
  have hPhi_img : Phi k m '' W' = coeffMap k m '' W := by
    ext y
    simp [W', Phi]
  have hjac_eq : ∀ x ∈ W',
      |(fderiv ℝ (Phi k m) x).det| • gaussDensity d (Phi k m x) =
        (2 : ℝ) ^ m * density k m ((flatEquiv k m).symm x) := by
    rintro x ⟨q, hq, rfl⟩
    have hinj := rootVec_injective_of_mem_orderedDomain k m hq
    rw [abs_det_fderiv_Phi k m (flatEquiv k m q) (by simpa using hinj)]
    simp only [MeasurableEquiv.symm_apply_apply, smul_eq_mul, Phi, gaussDensity, density,
      norm_sq_coeffMap]
    ring
  -- Integrability on W' via Jacobian formula
  have hint_img : IntegrableOn (gaussDensity d) (Phi k m '' W') volume :=
    (integrable_gaussDensity d).integrableOn
  have hint_W' : IntegrableOn (fun x => |(fderiv ℝ (Phi k m) x).det| • gaussDensity d (Phi k m x)) W' volume :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hW'_meas hPhi_fderiv hPhi_inj _).mp hint_img
  have hint_W'_dens : IntegrableOn (fun x => (2 : ℝ) ^ m * density k m ((flatEquiv k m).symm x)) W' volume :=
    hint_W'.congr_fun hjac_eq hW'_meas
  have hint_W_2m : IntegrableOn (fun q => (2 : ℝ) ^ m * density k m q) W (integrationMeasure k m) := by
    have hmp := measurePreserving_flatEquiv k m
    have h1 := (hmp.integrableOn_comp_preimage (flatEquiv k m).measurableEmbedding
      (f := fun x => (2 : ℝ) ^ m * density k m ((flatEquiv k m).symm x)) (s := W')).mpr hint_W'_dens
    rw [show (flatEquiv k m) ⁻¹' W' = W from MeasurableEquiv.preimage_image _ W] at h1
    refine h1.congr_fun (fun q _ => by simp) hW_meas
  have hint_W : IntegrableOn (density k m) W (integrationMeasure k m) := by
    have htmp : IntegrableOn (fun q => ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m * density k m q)) W (integrationMeasure k m) :=
      hint_W_2m.const_mul ((2 : ℝ) ^ m)⁻¹
    refine htmp.congr_fun (fun q _ => by field_simp) hW_meas
  -- Integral on W' via Jacobian formula
  have hint_eq : ∫ x in coeffMap k m '' W, gaussDensity d x =
      (2 : ℝ) ^ m * ∫ q in W, density k m q ∂(integrationMeasure k m) := by
    rw [← hPhi_img, integral_image_eq_integral_abs_det_fderiv_smul volume hW'_meas hPhi_fderiv hPhi_inj,
      setIntegral_congr_fun hW'_meas hjac_eq]
    have hmp := measurePreserving_flatEquiv k m
    have hcomp := hmp.setIntegral_preimage_emb (flatEquiv k m).measurableEmbedding
      (fun x => (2 : ℝ) ^ m * density k m ((flatEquiv k m).symm x)) W'
    rw [← hcomp]
    simp only [W', MeasurableEquiv.preimage_image, MeasurableEquiv.symm_apply_apply,
      integral_const_mul]
  -- Extend integrability and integral to all permutations
  have hint_perm : ∀ σ : Equiv.Perm (Fin k) × Equiv.Perm (Fin m),
      IntegrableOn (density k m) (permAct k m σ '' W) (integrationMeasure k m) := by
    intro σ
    have hmp := measurePreserving_permAct k m σ
    refine (hmp.integrableOn_comp_preimage (permAct k m σ).measurableEmbedding
      (f := density k m) (s := permAct k m σ '' W)).mp ?_
    rw [MeasurableEquiv.preimage_image]
    exact hint_W.congr_fun (fun q _ => (density_permAct k m σ q).symm) hW_meas
  have hval_perm : ∀ σ : Equiv.Perm (Fin k) × Equiv.Perm (Fin m),
      ∫ q in permAct k m σ '' W, density k m q ∂(integrationMeasure k m) =
        ∫ q in W, density k m q ∂(integrationMeasure k m) := by
    intro σ
    have hmp := measurePreserving_permAct k m σ
    rw [← hmp.setIntegral_preimage_emb (permAct k m σ).measurableEmbedding (density k m) (permAct k m σ '' W),
      MeasurableEquiv.preimage_image]
    exact setIntegral_congr_fun hW_meas fun q _ => density_permAct k m σ q
  have hunion_fin : (⋃ σ : Equiv.Perm (Fin k) × Equiv.Perm (Fin m), permAct k m σ '' W) =
      ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k) × Equiv.Perm (Fin m))), permAct k m σ '' W := by
    ext q; simp
  have hint_union : IntegrableOn (density k m)
      (⋃ σ : Equiv.Perm (Fin k) × Equiv.Perm (Fin m), permAct k m σ '' W) (integrationMeasure k m) := by
    rw [hunion_fin]
    exact integrableOn_finset_iUnion.mpr fun σ _ => hint_perm σ
  have hae_eq : (upperConfigurations k m : Set (FullCoords k m)) =ᵐ[integrationMeasure k m]
      ⋃ σ : Equiv.Perm (Fin k) × Equiv.Perm (Fin m), permAct k m σ '' W := by
    rw [← upperConfigurations_diff_badSet]
    exact (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (measure_badSet_eq_zero k m))).symm
  refine ⟨hint_union.congr_set_ae hae_eq, ?_⟩
  rw [integralProbability, setIntegral_congr_set hae_eq]
  rw [hunion_fin, integral_biUnion_finset Finset.univ
    (fun σ _ => (permAct k m σ).measurableEmbedding.measurableSet_image.mpr hW_meas)
    (fun σ1 _ σ2 _ hne => pairwise_disjoint_permAct_orderedDomain k m hne)
    (fun σ _ => hint_perm σ)]
  simp_rw [hval_perm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  rw [hint_eq]
  have hfac_ne : (Nat.factorial k : ℝ) * (Nat.factorial m : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  field_simp

lemma volume_last_eq_zero (d : ℕ) : volume {x : Space d | x (Fin.last d) = 0} = 0 := by
  have hlt : LinearMap.ker (EuclideanSpace.proj (Fin.last d) : Space d →L[ℝ] ℝ).toLinearMap ≠ ⊤ := by
    intro htop
    have hx : EuclideanSpace.single (Fin.last d) (1 : ℝ) ∈
        LinearMap.ker (EuclideanSpace.proj (Fin.last d) : Space d →L[ℝ] ℝ).toLinearMap :=
      htop.symm ▸ Submodule.mem_top
    simp at hx
  exact Measure.addHaar_submodule volume _ hlt

lemma probability_eq (d n : ℕ) :
    probability d n =
      if n ≤ d ∧ (d - n) % 2 = 0 then integralProbability n ((d - n) / 2) else 0 := by
  rw [probability, ← integral_gaussDensity_cone d (measurableSet_rootCount d n), cone_rootCount_eq]
  split_ifs with hcond
  · generalize hm_def : (d - n) / 2 = m
    have hnm : n + 2 * m = d := by omega
    clear hm_def hcond
    subst hnm
    have hlast_null := volume_last_eq_zero (n + 2 * m)
    rw [(main_integrable_and_integral n m).2]
    refine setIntegral_congr_set ?_
    -- Show {x | x ≠ 0 ∧ (polyOfVec x).roots.card = n} =ᵐ coeffMap n m '' orderedDomain n m
    have hsub1 : coeffMap n m '' orderedDomain n m ⊆
        {x : Space (n + 2 * m) | x ≠ 0 ∧ (polyOfVec (n + 2 * m) x).roots.card = n} := by
      rintro _ ⟨q, hq, rfl⟩
      have hne_p : polyOfVec (n + 2 * m) (coeffMap n m q) ≠ 0 := by
        rw [polyOfVec_coeffMap]
        exact mul_ne_zero (C_ne_zero.mpr hq.1) (monicPolynomial_monic n m q.1).ne_zero
      refine ⟨fun h0 => hne_p (by rw [h0, (polyOfVec_eq_zero_iff (n + 2 * m) 0).mpr rfl]), ?_⟩
      rw [polyOfVec_coeffMap, roots_C_mul _ hq.1, monicPolynomial_roots n m q.1 hq.2.1]
      simp
    have hdiff_sub : {x : Space (n + 2 * m) | x ≠ 0 ∧ (polyOfVec (n + 2 * m) x).roots.card = n} \
        (coeffMap n m '' orderedDomain n m) ⊆
        {x : Space (n + 2 * m) | x (Fin.last (n + 2 * m)) = 0} ∪
          (Phi n m '' (flatEquiv n m '' badSet n m)) := by
      rintro x ⟨⟨hx, hcard⟩, hnotmem⟩
      by_cases hlast : x (Fin.last (n + 2 * m)) = 0
      · exact Or.inl hlast
      · right
        have hPne : polyOfVec (n + 2 * m) x ≠ 0 := by rwa [ne_eq, polyOfVec_eq_zero_iff]
        have hdeg : (polyOfVec (n + 2 * m) x).natDegree = n + 2 * m :=
          polyOfVec_natDegree_eq_of_last_ne_zero (n + 2 * m) x hlast
        set a := (polyOfVec (n + 2 * m) x).leadingCoeff
        have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hPne
        set P := C a⁻¹ * polyOfVec (n + 2 * m) x
        have hP_monic : P.Monic := by
          rw [Monic, leadingCoeff_mul, leadingCoeff_C, mul_comm]
          exact mul_inv_cancel₀ ha
        have hP_deg : P.natDegree = n + 2 * m := by rw [natDegree_C_mul (inv_ne_zero ha), hdeg]
        have hP_roots : P.roots.card = n := by rw [roots_C_mul _ (inv_ne_zero ha), hcard]
        obtain ⟨k', m', hk', hkm', q', hv', hPeq⟩ := exists_monic_factorization (n + 2 * m) P hP_monic hP_deg
        have hk_eq : k' = n := hk'.trans hP_roots
        clear hk'
        subst k'
        have hm_eq : m' = m := by omega
        subst m'
        have hx_eq : coeffMap n m (q', a) = x := by
          have hpoly : polyOfVec (n + 2 * m) x = C a * monicPolynomial n m q' := by
            rw [← hPeq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, map_one, one_mul]
          ext i
          have := congrArg (fun p => p.coeff (i : ℕ)) hpoly
          simpa [coeffMap, polyOfVec_coeff, i.isLt, coeff_C_mul] using this.symm
        have hbad : (q', a) ∈ badSet n m := by
          by_contra hnb
          have hmem : (q', a) ∈ upperConfigurations n m \ badSet n m := ⟨hv', hnb⟩
          rw [upperConfigurations_diff_badSet] at hmem
          rcases Set.mem_iUnion.mp hmem with ⟨σ, q0, hq0, hqeq⟩
          apply hnotmem
          refine ⟨q0, hq0, ?_⟩
          have hpoly_perm : coeffMap n m (permAct n m σ q0) = coeffMap n m q0 := by
            ext i
            have hmp : monicPolynomial n m (permAct n m σ q0).1 = monicPolynomial n m q0.1 := by
              unfold monicPolynomial
              congr 1
              · simp_rw [permAct_r]
                exact Equiv.prod_comp σ.1 (fun i => X - C (q0.1.1 i))
              · simp_rw [permAct_u, permAct_v]
                exact Equiv.prod_comp σ.2 (fun j => X ^ 2 - C (2 * q0.1.2.1 j) * X + C (q0.1.2.1 j ^ 2 + q0.1.2.2 j ^ 2))
            simp [coeffMap, hmp, permAct_a]
          rw [← hpoly_perm, hqeq, hx_eq]
        exact ⟨flatEquiv n m (q', a), ⟨(q', a), hbad, rfl⟩, by simpa [Phi] using hx_eq⟩
    have hPhi_bad_null : volume (Phi n m '' (flatEquiv n m '' badSet n m)) = 0 := by
      have hnull : volume (flatEquiv n m '' badSet n m) = 0 := by
        have hmp := measurePreserving_flatEquiv n m
        have hbad_meas : MeasurableSet (badSet n m) := by
          have hbad_eq : badSet n m =
              {q : FullCoords n m | q.2 = 0} ∪
              ((⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j), {q : FullCoords n m | q.1.1 i = q.1.1 j}) ∪
               (⋃ i : Fin m, ⋃ j : Fin m, ⋃ (_ : i ≠ j), {q : FullCoords n m | q.1.2.1 i = q.1.2.1 j})) := by
            ext q; simp [badSet]
          rw [hbad_eq]
          refine (isClosed_eq continuous_snd continuous_const).measurableSet.union (MeasurableSet.union ?_ ?_)
          · exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
              (isClosed_eq ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
                ((continuous_apply j).comp (continuous_fst.comp continuous_fst))).measurableSet
          · exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
              (isClosed_eq ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_fst)))
                ((continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_fst)))).measurableSet
        have himg_meas : MeasurableSet (flatEquiv n m '' badSet n m) :=
          (flatEquiv n m).measurableEmbedding.measurableSet_image.mpr hbad_meas
        rw [← hmp.map_eq, Measure.map_apply hmp.measurable himg_meas, MeasurableEquiv.preimage_image]
        exact measure_badSet_eq_zero n m
      exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (differentiable_Phi n m).differentiableOn hnull
    have hdiff_null : volume ({x : Space (n + 2 * m) | x ≠ 0 ∧ (polyOfVec (n + 2 * m) x).roots.card = n} \
        (coeffMap n m '' orderedDomain n m)) = 0 :=
      measure_mono_null hdiff_sub (measure_union_null hlast_null hPhi_bad_null)
    have hdiff_empty : volume (coeffMap n m '' orderedDomain n m \
        {x : Space (n + 2 * m) | x ≠ 0 ∧ (polyOfVec (n + 2 * m) x).roots.card = n}) = 0 := by
      rw [Set.sdiff_eq_empty.mpr hsub1, measure_empty]
    exact Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨hdiff_empty, hdiff_null⟩)
  · have hsub : {x : Space d | x ≠ 0 ∧ (polyOfVec d x).roots.card = n} ⊆
        {x : Space d | x (Fin.last d) = 0} := by
      rintro x ⟨hx, hcard⟩
      by_contra hlast
      have hPne : polyOfVec d x ≠ 0 := by rwa [ne_eq, polyOfVec_eq_zero_iff]
      have hdeg : (polyOfVec d x).natDegree = d := polyOfVec_natDegree_eq_of_last_ne_zero d x hlast
      set a := (polyOfVec d x).leadingCoeff
      have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hPne
      set P := C a⁻¹ * polyOfVec d x
      have hP_monic : P.Monic := by
        rw [Monic, leadingCoeff_mul, leadingCoeff_C, mul_comm]
        exact mul_inv_cancel₀ ha
      have hP_deg : P.natDegree = d := by rw [natDegree_C_mul (inv_ne_zero ha), hdeg]
      have hP_roots : P.roots.card = n := by rw [roots_C_mul _ (inv_ne_zero ha), hcard]
      obtain ⟨k', m', hk', hkm', _, _, _⟩ := exists_monic_factorization d P hP_monic hP_deg
      have : k' = n := hk'.trans hP_roots
      exact hcond ⟨by omega, by omega⟩
    exact setIntegral_measure_zero (gaussDensity d) (measure_mono_null hsub (volume_last_eq_zero d))

end OMA.P_mo_447962

theorem OMA.solution : type_of% @OMA.S_mo_447962.main :=
  ⟨fun k m => (OMA.P_mo_447962.main_integrable_and_integral k m).1,
    fun d n => ⟨OMA.P_mo_447962.measurableSet_rootCount d n, OMA.P_mo_447962.probability_eq d n⟩⟩
