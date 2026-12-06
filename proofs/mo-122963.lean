import OMAStatements.S_mo_122963

open OMA.S_mo_122963
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ProbabilityTheory RealInnerProductSpace ENNReal NNReal

namespace OMA.P_mo_122963

open PCAScores PCAGeometry PCARate

/-! ### Part 1: Centered Gaussian invariance -/

lemma center_continuous {n : ℕ} (hn : 0 < n) : Continuous (PCAGeometry.center hn) := by
  unfold PCAGeometry.center
  refine Continuous.subtype_mk ?_ _
  fun_prop

lemma inner_center_right {n : ℕ} (hn : 0 < n) (x : E n) (t : H n) :
    ⟪PCAGeometry.center hn x, t⟫ = ⟪x, (t : E n)⟫ := by
  have ht : ⟪ones n, (t : E n)⟫ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp t.2)
  change ⟪(PCAGeometry.center hn x : E n), (t : E n)⟫ = ⟪x, (t : E n)⟫
  simp [PCAGeometry.center, inner_sub_left, real_inner_smul_left, ht]

lemma measurePreserving_center {n : ℕ} (hn : 0 < n) :
    MeasurePreserving (center hn) (stdGaussian (E n)) (stdGaussian (H n)) where
  measurable := (center_continuous hn).measurable
  map_eq := by
    apply Measure.ext_of_charFun
    ext t
    rw [charFun_apply, integral_map (center_continuous hn).measurable.aemeasurable
      (by fun_prop)]
    simp_rw [inner_center_right hn]
    rw [← charFun_apply, charFun_stdGaussian, charFun_stdGaussian]
    simp

lemma part1 (n q : ℕ) (hn : 0 < n) :
    MeasurePreserving
      (fun Z : Fin q → E n => fun b => center hn (Z b))
      (Measure.pi fun _ : Fin q => stdGaussian (E n))
      (Measure.pi fun _ : Fin q => stdGaussian (H n)) where
  measurable := measurable_pi_lambda _ fun b =>
    (center_continuous hn).measurable.comp (measurable_pi_apply b)
  map_eq := by
    have : ∀ _ : Fin q, IsProbabilityMeasure ((stdGaussian (E n)).map (center hn)) :=
      fun _ => Measure.isProbabilityMeasure_map (center_continuous hn).measurable.aemeasurable
    rw [Measure.pi_map_pi (fun _ => (center_continuous hn).measurable.aemeasurable)]
    simp_rw [(measurePreserving_center hn).map_eq]

/-! ### Part 2: Orthogonal equivariance of joint -/

lemma normalized_isometry {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (U : V ≃ₗᵢ[ℝ] V) (x : V) : normalized (U x) = U (normalized x) := by
  simp [normalized, U.norm_map, map_smul]

lemma mix_isometry {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p q : ℕ} (M : Fin p → Fin q → ℝ) (U : V ≃ₗᵢ[ℝ] V) (Z : Fin q → V) (a : Fin p) :
    mix M (fun b => U (Z b)) a = U (mix M Z a) := by
  simp [mix, map_sum, map_smul]

lemma gram_isometry {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p q : ℕ} (M : Fin p → Fin q → ℝ) (U : V ≃ₗᵢ[ℝ] V) (Z : Fin q → V) :
    gram (mix M (fun b => U (Z b))) = gram (mix M Z) := by
  ext a b
  simp [gram, mix_isometry, U.inner_map_map]

lemma score_isometry {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p q : ℕ} (M : Fin p → Fin q → ℝ) (U : V ≃ₗᵢ[ℝ] V) (Z : Fin q → V) (v : Fin p → ℝ) :
    score (mix M (fun b => U (Z b))) v = U (score (mix M Z) v) := by
  simp [score, mix_isometry, map_sum, map_smul]

lemma joint_isometry {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p q : ℕ} (M : Fin p → Fin q → ℝ) (load : (Fin p → Fin p → ℝ) → Fin p → ℝ)
    (U : V ≃ₗᵢ[ℝ] V) (Z : Fin q → V) :
    joint M load (fun b => U (Z b)) = ((joint M load Z).1, U (joint M load Z).2) := by
  simp only [joint, gram_isometry, score_isometry, normalized_isometry]

lemma measurable_mix {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {p q : ℕ} (M : Fin p → Fin q → ℝ) :
    Measurable (mix (V := V) M) := by
  refine measurable_pi_lambda _ fun a => ?_
  unfold mix
  exact Finset.measurable_sum _ fun b _ =>
    (measurable_pi_apply b).const_smul (M a b)

lemma measurable_gram {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {p : ℕ} :
    Measurable (gram (V := V) (p := p)) := by
  refine measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => ?_
  unfold gram
  exact ((measurable_pi_apply a).inner (measurable_pi_apply b))

lemma measurable_normalized {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] :
    Measurable (normalized (V := V)) := by
  unfold normalized
  exact (continuous_norm.measurable.inv).smul measurable_id

lemma measurable_joint {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {p q : ℕ} (M : Fin p → Fin q → ℝ)
    (load : (Fin p → Fin p → ℝ) → Fin p → ℝ) (hload : Measurable load) :
    Measurable (joint (V := V) M load) := by
  have hmix : Measurable (mix (V := V) M) := measurable_mix M
  have hgram : Measurable (fun Z : Fin q → V => gram (mix M Z)) := measurable_gram.comp hmix
  have hscore : Measurable (fun Z : Fin q → V => score (mix M Z) (load (gram (mix M Z)))) := by
    unfold score
    refine Finset.measurable_sum _ fun a _ => ?_
    exact ((measurable_pi_apply a).comp (hload.comp hgram)).smul
      ((measurable_pi_apply a).comp hmix)
  exact hgram.prodMk (measurable_normalized.comp hscore)

lemma measurePreserving_pi_isometry {n q : ℕ} (U : H n ≃ₗᵢ[ℝ] H n) :
    MeasurePreserving (fun Z : Fin q → H n => fun b => U (Z b))
      (Measure.pi fun _ : Fin q => stdGaussian (H n))
      (Measure.pi fun _ : Fin q => stdGaussian (H n)) where
  measurable := measurable_pi_lambda _ fun b =>
    U.continuous.measurable.comp (measurable_pi_apply b)
  map_eq := by
    have : ∀ _ : Fin q, IsProbabilityMeasure ((stdGaussian (H n)).map U) :=
      fun _ => Measure.isProbabilityMeasure_map U.continuous.measurable.aemeasurable
    rw [Measure.pi_map_pi (fun _ => U.continuous.measurable.aemeasurable)]
    simp_rw [stdGaussian_map U]

lemma part2 (n p q : ℕ) (M : Fin p → Fin q → ℝ)
    (load : (Fin p → Fin p → ℝ) → Fin p → ℝ) (hload : Measurable load)
    (U : H n ≃ₗᵢ[ℝ] H n) :
    (Measure.pi fun _ : Fin q => stdGaussian (H n)).map
      (fun Z => ((joint M load Z).1, U (joint M load Z).2)) =
    (Measure.pi fun _ : Fin q => stdGaussian (H n)).map (joint M load) := by
  have hfun : (fun Z : Fin q → H n => ((joint M load Z).1, U (joint M load Z).2)) =
      (joint M load) ∘ (fun Z b => U (Z b)) := by
    ext Z <;> simp [joint_isometry]
  rw [hfun, ← Measure.map_map (measurable_joint M load hload)
    (measurePreserving_pi_isometry U).measurable, (measurePreserving_pi_isometry U).map_eq]

/-! ### Part 3: Score standardization -/

lemma inner_contrast {n : ℕ} (hn : 0 < n) (i : Fin n) (y : H n) :
    ⟪contrast hn i, y⟫ = (y : E n) i := by
  rw [contrast, inner_center_right hn]
  simp [EuclideanSpace.inner_single_left]

lemma norm_contrast_sq {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ‖contrast hn i‖ ^ 2 = ((n : ℝ) - 1) / (n : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_contrast hn i (contrast hn i)]
  have h1 : ⟪ones n, EuclideanSpace.single i (1 : ℝ)⟫ = 1 := by
    simp [EuclideanSpace.inner_single_right, ones]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (EuclideanSpace.single i (1 : ℝ) -
      (⟪ones n, EuclideanSpace.single i (1 : ℝ)⟫ / (n : ℝ)) • ones n) i = ((n : ℝ) - 1) / (n : ℝ)
  rw [h1]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ones, PiLp.single_apply, if_true,
    mul_one]
  field_simp

lemma norm_contrast {n : ℕ} (hn : 1 < n) (i : Fin n) :
    ‖contrast (by omega) i‖ = Real.sqrt ((n : ℝ) - 1) / Real.sqrt (n : ℝ) := by
  have h1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsq : ‖contrast (by omega) i‖ ^ 2 = (Real.sqrt ((n : ℝ) - 1) / Real.sqrt (n : ℝ)) ^ 2 := by
    rw [norm_contrast_sq, div_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
  have hnn1 : 0 ≤ ‖contrast (by omega) i‖ := norm_nonneg _
  have hnn2 : 0 ≤ Real.sqrt ((n : ℝ) - 1) / Real.sqrt (n : ℝ) := by positivity
  nlinarith [sq_nonneg (‖contrast (by omega) i‖ - Real.sqrt ((n : ℝ) - 1) / Real.sqrt (n : ℝ))]

lemma sqrt_n_mul_coord_eq {n : ℕ} (hn : 1 < n) (i : Fin n) (y : H n) :
    Real.sqrt (n : ℝ) * (y : E n) i =
      Real.sqrt ((n : ℝ) - 1) * ⟪‖contrast (by omega) i‖⁻¹ • contrast (by omega) i, y⟫ := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hn0 : (0 : ℝ) < n := by positivity
  rw [real_inner_smul_left, inner_contrast, norm_contrast hn i]
  have hs1 : Real.sqrt ((n : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hn1).ne'
  have hs2 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  field_simp

lemma part3 (n p : ℕ) (hn : 1 < n) (X : Fin p → H n) (v : Fin p → ℝ)
    (lambda : ℝ) (hlam : 0 < lambda) (i : Fin n)
    (heig : ∀ a, ∑ b, gram X a b * v b = lambda * v a)
    (hv : (∑ a, (v a) ^ 2) = 1) :
    ‖normalized (score X v)‖ = 1 ∧
    Real.sqrt n * ((score X v : H n) : E n) i / Real.sqrt lambda =
      Real.sqrt ((n : ℝ) - 1) * ⟪‖contrast (by omega) i‖⁻¹ • contrast (by omega) i,
                                normalized (score X v)⟫ := by
  have hnorm_sq : ‖score X v‖ ^ 2 = lambda := by
    rw [← real_inner_self_eq_norm_sq, score, sum_inner]
    calc ∑ a, ⟪v a • X a, ∑ b, v b • X b⟫
        = ∑ a, v a * (∑ b, gram X a b * v b) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [real_inner_smul_left, inner_sum]
          congr 1
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [real_inner_smul_right, gram, mul_comm]
      _ = ∑ a, v a * (lambda * v a) := by
          refine Finset.sum_congr rfl fun a _ => by rw [heig a]
      _ = lambda * ∑ a, (v a) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
      _ = lambda := by rw [hv, mul_one]
  have hnorm : ‖score X v‖ = Real.sqrt lambda := by
    have hnn : 0 ≤ ‖score X v‖ := norm_nonneg _
    have hsq : ‖score X v‖ ^ 2 = (Real.sqrt lambda) ^ 2 := by
      rw [hnorm_sq, Real.sq_sqrt hlam.le]
    nlinarith [Real.sqrt_nonneg lambda]
  have hne : ‖score X v‖ ≠ 0 := by
    rw [hnorm]
    exact (Real.sqrt_pos.mpr hlam).ne'
  constructor
  · rw [normalized, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]
  · rw [normalized, real_inner_smul_right, hnorm, ← mul_assoc, mul_comm (Real.sqrt ((n : ℝ) - 1)),
      mul_assoc, ← sqrt_n_mul_coord_eq hn i (score X v)]
    ring

/-! ### Part 4: Spherical distribution of a coordinate -/

lemma exists_isometry_map_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ U : V ≃ₗᵢ[ℝ] V, U u = v := by
  by_cases huv : u = v
  · exact ⟨LinearIsometryEquiv.refl ℝ V, by simp [huv]⟩
  · let w := u - v
    have hw : w ≠ 0 := sub_ne_zero.mpr huv
    have hwnorm : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    refine ⟨(ℝ ∙ w)ᗮ.reflection, ?_⟩
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    have h1 : ‖w‖ ^ 2 = 2 * (1 - ⟪u, v⟫) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hu, hv,
        real_inner_comm v u]
      ring
    have h2 : ⟪w, u⟫ = 1 - ⟪u, v⟫ := by
      simp only [w, inner_sub_left, real_inner_self_eq_norm_sq, hu, real_inner_comm v u]
      ring
    have h3 : (2 : ℝ) * (⟪w, u⟫ / ‖w‖ ^ 2) = 1 := by
      rw [h1, h2]
      have hne : (1 - ⟪u, v⟫) ≠ 0 := by
        intro h
        apply hwnorm
        rw [h1, h, mul_zero]
      field_simp
    have h4 : (2 : ℕ) • (⟪w, u⟫ / ‖w‖ ^ 2) • w = w := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_ofNat, h3, one_smul]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [h4]
    simp only [w]
    abel

lemma finrank_H {n : ℕ} (hn : 0 < n) : Module.finrank ℝ (H n) = n - 1 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones n)
  have hone_ne : ones n ≠ 0 := by
    intro h
    have := congr_fun (congr_arg WithLp.ofLp h) ⟨0, hn⟩
    simp [ones] at this
  have h1 : Module.finrank ℝ (ℝ ∙ ones n) = 1 := finrank_span_singleton hone_ne
  have hE : Module.finrank ℝ (E n) = n := by simp [E]
  change Module.finrank ℝ (ℝ ∙ ones n) + Module.finrank ℝ (H n) = Module.finrank ℝ (E n) at hsum
  omega

lemma ae_ne_zero_stdGaussian {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (hdim : 0 < Module.finrank ℝ V) :
    ∀ᵐ z ∂(stdGaussian V), z ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  let b := stdOrthonormalBasis ℝ V
  let e : V := b ⟨0, hdim⟩
  let L : StrongDual ℝ V := innerSL ℝ e
  have hLnorm : ‖L‖ = 1 := by
    rw [innerSL_apply_norm, b.orthonormal.1 ⟨0, hdim⟩]
  have hmap : (stdGaussian V).map L = gaussianReal 0 1 := by
    apply Measure.ext_of_charFun
    ext t
    rw [charFun_apply, integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
    have hlin : ∀ z : V, ⟪L z, t⟫ = ⟪z, t • e⟫ := by
      intro z
      simp [L, real_inner_smul_right, real_inner_comm, mul_comm]
    simp_rw [hlin]
    rw [← charFun_apply, charFun_stdGaussian, charFun_gaussianReal]
    have hnorm : ‖t • e‖ = |t| := by
      rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 ⟨0, hdim⟩, mul_one]
    simp [hnorm, neg_div, ← Complex.ofReal_pow, sq_abs]
  have hsub : ({0} : Set V) ⊆ L ⁻¹' {0} := by
    intro x hx
    simp only [mem_singleton_iff] at hx
    simp [hx]
  have hzero : (gaussianReal 0 1) {0} = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton 0)]
    exact setLIntegral_measure_zero _ _ Real.volume_singleton
  have hle : (stdGaussian V) {0} ≤ (stdGaussian V) (L ⁻¹' {0}) := measure_mono hsub
  have hpre : (stdGaussian V) (L ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply L.continuous.measurable (measurableSet_singleton 0), hmap, hzero]
  exact nonpos_iff_eq_zero.mp (hle.trans hpre.le)

lemma invariant_sphere_proj_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (hdim : 0 < Module.finrank ℝ V)
    (ν : Measure V) [IsProbabilityMeasure ν]
    (hnorm : ∀ᵐ x ∂ν, ‖x‖ = 1)
    (hinv : ∀ U : V ≃ₗᵢ[ℝ] V, ν.map U = ν)
    (e : V) (he : ‖e‖ = 1) :
    ν.map (fun x => ⟪e, x⟫) = (stdGaussian V).map (fun z => ⟪e, normalized z⟫) := by
  have hinner_meas : ∀ u : V, Measurable (fun x : V => ⟪u, x⟫) := fun u =>
    (continuous_const.inner continuous_id).measurable
  have hnorm_meas : Measurable (fun z : V => ⟪e, normalized z⟫) :=
    (hinner_meas e).comp measurable_normalized
  have hnu_eq : ∀ u : V, ‖u‖ = 1 → ∀ s : Set ℝ, MeasurableSet s →
      ν.map (fun x => ⟪u, x⟫) s = ν.map (fun x => ⟪e, x⟫) s := by
    intro u hu s hs
    obtain ⟨U, hU⟩ := exists_isometry_map_eq he hu
    have hcomp : (fun x : V => ⟪u, x⟫) = (fun x : V => ⟪e, x⟫) ∘ U.symm := by
      ext x
      simp [← hU, LinearIsometryEquiv.inner_map_eq_flip]
    rw [hcomp, ← Measure.map_map (hinner_meas e) U.symm.continuous.measurable, hinv U.symm]
  have hgauss_eq : ∀ x : V, ‖x‖ = 1 → ∀ s : Set ℝ, MeasurableSet s →
      (stdGaussian V).map (fun z => ⟪normalized z, x⟫) s =
        (stdGaussian V).map (fun z => ⟪e, normalized z⟫) s := by
    intro x hx s hs
    obtain ⟨U, hU⟩ := exists_isometry_map_eq he hx
    have hcomp : (fun z : V => ⟪normalized z, x⟫) = (fun z : V => ⟪e, normalized z⟫) ∘ U.symm := by
      ext z
      rw [Function.comp_apply, ← hU, real_inner_comm (U e) (normalized z),
        LinearIsometryEquiv.inner_map_eq_flip, normalized_isometry]
    rw [hcomp, ← Measure.map_map hnorm_meas U.symm.continuous.measurable, stdGaussian_map U.symm]
  ext s hs
  have h1 : ν.map (fun x => ⟪e, x⟫) s =
      ∫⁻ z, ν.map (fun x => ⟪normalized z, x⟫) s ∂(stdGaussian V) := by
    have hae : ∀ᵐ z ∂(stdGaussian V),
        ν.map (fun x => ⟪normalized z, x⟫) s = ν.map (fun x => ⟪e, x⟫) s := by
      filter_upwards [ae_ne_zero_stdGaussian hdim] with z hz
      refine hnu_eq (normalized z) ?_ s hs
      rw [normalized, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  have h2 : ∀ z : V, ν.map (fun x => ⟪normalized z, x⟫) s =
      ∫⁻ x, s.indicator 1 ⟪normalized z, x⟫ ∂ν := by
    intro z
    rw [Measure.map_apply (hinner_meas (normalized z)) hs, ← lintegral_indicator_one (hinner_meas _ hs)]
    rfl
  have hmeas_prod : Measurable (fun p : V × V => s.indicator (1 : ℝ → ℝ≥0∞) ⟪normalized p.1, p.2⟫) := by
    refine Measurable.indicator measurable_const hs |>.comp ?_
    exact (measurable_normalized.comp measurable_fst).inner measurable_snd
  rw [h1]
  simp_rw [h2]
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  have h3 : ∀ x : V, ∫⁻ z, s.indicator 1 ⟪normalized z, x⟫ ∂(stdGaussian V) =
      (stdGaussian V).map (fun z => ⟪normalized z, x⟫) s := by
    intro x
    have hm : Measurable (fun z : V => ⟪normalized z, x⟫) :=
      measurable_normalized.inner measurable_const
    rw [Measure.map_apply hm hs, ← lintegral_indicator_one (hm hs)]
    rfl
  simp_rw [h3]
  have hae2 : ∀ᵐ x ∂ν,
      (stdGaussian V).map (fun z => ⟪normalized z, x⟫) s =
        (stdGaussian V).map (fun z => ⟪e, normalized z⟫) s := by
    filter_upwards [hnorm] with x hx
    exact hgauss_eq x hx s hs
  rw [lintegral_congr_ae hae2, lintegral_const, measure_univ, mul_one]

lemma exists_isometry_H_to_space {n : ℕ} (hn : 1 < n) (e : H n) (he : ‖e‖ = 1) (j : Fin (n - 1)) :
    ∃ Φ : H n ≃ₗᵢ[ℝ] Space (n - 1), Φ e = EuclideanSpace.single j 1 := by
  have hfr : Module.finrank ℝ (H n) = n - 1 := finrank_H (by omega)
  let Φ₀ : H n ≃ₗᵢ[ℝ] Space (n - 1) :=
    (stdOrthonormalBasis ℝ (H n)).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hfr))
  have h1 : ‖Φ₀ e‖ = 1 := by rw [Φ₀.norm_map, he]
  have h2 : ‖(EuclideanSpace.single j (1 : ℝ) : Space (n - 1))‖ = 1 := by
    simp [EuclideanSpace.norm_single]
  obtain ⟨U, hU⟩ := exists_isometry_map_eq h1 h2
  exact ⟨Φ₀.trans U, by simp [hU]⟩

lemma norm_toLp_eq_sqrt_energy {d : ℕ} (g : Fin d → ℝ) :
    ‖(WithLp.toLp 2 g : Space d)‖ = Real.sqrt (energy g) := by
  rw [EuclideanSpace.norm_eq]
  simp only [energy, Real.norm_eq_abs, sq_abs]

lemma part4 (n p q : ℕ) (hn : 1 < n)
    (M : Fin p → Fin q → ℝ) (load : (Fin p → Fin p → ℝ) → Fin p → ℝ)
    (hload : Measurable load) (i : Fin n) (j : Fin (n - 1))
    (hne : ∀ᵐ Z ∂(Measure.pi fun _ : Fin q => stdGaussian (H n)),
      score (mix M Z) (load (gram (mix M Z))) ≠ 0) :
    (Measure.pi fun _ : Fin q => stdGaussian (H n)).map
        (fun Z : Fin q → H n => Real.sqrt n * ((joint M load Z).2 : E n) i) =
      (product (n - 1)).map (fun g => sphereScore g j) := by
  let μ := Measure.pi fun _ : Fin q => stdGaussian (H n)
  let ν : Measure (H n) := μ.map (fun Z => (joint M load Z).2)
  have hjoint_m : Measurable (fun Z : Fin q → H n => (joint M load Z).2) :=
    measurable_snd.comp (measurable_joint M load hload)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hjoint_m.aemeasurable
  have hν_norm : ∀ᵐ x ∂ν, ‖x‖ = 1 := by
    rw [ae_map_iff hjoint_m.aemeasurable (p := fun x : H n => ‖x‖ = 1)
      (isClosed_eq continuous_norm continuous_const).measurableSet]
    filter_upwards [hne] with Z hZ
    simp only [joint, normalized, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hZ)
  have hν_inv : ∀ U : H n ≃ₗᵢ[ℝ] H n, ν.map U = ν := by
    intro U
    dsimp only [ν]
    rw [Measure.map_map U.continuous.measurable hjoint_m]
    have hcomp : (⇑U ∘ fun Z : Fin q → H n => (joint M load Z).2) =
        Prod.snd ∘ (fun Z => ((joint M load Z).1, U (joint M load Z).2)) := rfl
    have hm_pair : Measurable (fun Z : Fin q → H n => ((joint M load Z).1, U (joint M load Z).2)) :=
      (measurable_fst.comp (measurable_joint M load hload)).prodMk
        (U.continuous.measurable.comp hjoint_m)
    rw [hcomp, ← Measure.map_map measurable_snd hm_pair,
      part2 n p q M load hload U, Measure.map_map measurable_snd (measurable_joint M load hload)]
    rfl
  let e : H n := ‖contrast (by omega) i‖⁻¹ • contrast (by omega) i
  have hc_ne : ‖contrast (by omega) i‖ ≠ 0 := by
    rw [norm_contrast hn i]
    have h1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (1 : ℝ) < n := by exact_mod_cast hn
      linarith
    have h2 : (0 : ℝ) < n := by positivity
    exact div_ne_zero (Real.sqrt_pos.mpr h1).ne' (Real.sqrt_pos.mpr h2).ne'
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc_ne]
  have hdim : 0 < Module.finrank ℝ (H n) := by
    rw [finrank_H (by omega)]
    omega
  have hproj := invariant_sphere_proj_eq hdim ν hν_norm hν_inv e he
  have hcoord : (fun Z : Fin q → H n => Real.sqrt n * ((joint M load Z).2 : E n) i) =
      (fun r => Real.sqrt ((n : ℝ) - 1) * r) ∘ (fun x : H n => ⟪e, x⟫) ∘
        (fun Z => (joint M load Z).2) := by
    ext Z
    exact sqrt_n_mul_coord_eq hn i (joint M load Z).2
  have hm1 : Measurable (fun r : ℝ => Real.sqrt ((n : ℝ) - 1) * r) := by fun_prop
  have hm2 : Measurable (fun x : H n => ⟪e, x⟫) := by fun_prop
  rw [show (Measure.pi fun _ : Fin q => stdGaussian (H n)).map
      (fun Z : Fin q → H n => Real.sqrt n * ((joint M load Z).2 : E n) i) =
      (ν.map (fun x => ⟪e, x⟫)).map (fun r => Real.sqrt ((n : ℝ) - 1) * r) by
    rw [hcoord, Measure.map_map hm1 hm2, Measure.map_map (hm1.comp hm2) hjoint_m]
    rfl]
  rw [hproj]
  obtain ⟨Φ, hΦ⟩ := exists_isometry_H_to_space hn e he j
  have hstd : (stdGaussian (H n)).map Φ = (product (n - 1)).map (WithLp.toLp 2) := by
    rw [stdGaussian_map Φ, map_pi_eq_stdGaussian]
  have hinner_Φ : ∀ z : H n, ⟪e, normalized z⟫ =
      ⟪EuclideanSpace.single j (1 : ℝ), normalized (Φ z)⟫ := by
    intro z
    rw [← hΦ, normalized, normalized, Φ.norm_map, ← map_smul, Φ.inner_map_map]
  have hm_norm_j : Measurable (fun y : Space (n - 1) =>
      ⟪EuclideanSpace.single j (1 : ℝ), normalized y⟫) :=
    measurable_const.inner measurable_normalized
  have hmap_Φ : (stdGaussian (H n)).map (fun z => ⟪e, normalized z⟫) =
      ((stdGaussian (H n)).map Φ).map (fun y => ⟪EuclideanSpace.single j (1 : ℝ), normalized y⟫) := by
    rw [Measure.map_map hm_norm_j Φ.continuous.measurable]
    congr 1
    ext z
    exact hinner_Φ z
  rw [hmap_Φ, hstd,
    Measure.map_map hm1 hm_norm_j,
    Measure.map_map (hm1.comp hm_norm_j) (WithLp.measurable_toLp 2 _)]
  congr 1
  ext g
  simp only [Function.comp_apply, normalized, EuclideanSpace.inner_single_left,
    norm_toLp_eq_sqrt_energy, sphereScore, map_one, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]
  ring

/-! ### Part 7 and Beta moments -/

lemma integral_betaPDFReal_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, betaPDFReal α β x = 1 := by
  have hnn : 0 ≤ᵐ[volume] betaPDFReal α β := Filter.Eventually.of_forall fun x => by
    unfold betaPDFReal
    split_ifs with hx
    · exact (betaPDFReal_pos hx.1 hx.2 hα hβ).le |> fun h => by
        rwa [betaPDFReal, if_pos hx] at h
    · exact le_rfl
  rw [integral_eq_lintegral_of_nonneg_ae hnn (stronglyMeasurable_betaPDFReal α β).aestronglyMeasurable]
  have h1 : ∫⁻ x, ENNReal.ofReal (betaPDFReal α β x) = 1 := lintegral_betaPDF_eq_one hα hβ
  rw [h1]
  simp

lemma pow_mul_betaPDFReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) (x : ℝ) :
    x ^ k * betaPDFReal α β x =
      (beta (α + k) β / beta α β) * betaPDFReal (α + k) β x := by
  unfold betaPDFReal
  split_ifs with hx
  · have hb1 : beta α β ≠ 0 := (beta_pos hα hβ).ne'
    have hb2 : beta (α + k) β ≠ 0 := (beta_pos (by positivity) hβ).ne'
    have hpow : x ^ k * x ^ (α - 1) = x ^ (α + (k : ℝ) - 1) := by
      rw [← Real.rpow_natCast x k, ← Real.rpow_add hx.1]
      ring_nf
    calc x ^ k * (1 / beta α β * x ^ (α - 1) * (1 - x) ^ (β - 1))
        = (1 / beta α β) * (x ^ k * x ^ (α - 1)) * (1 - x) ^ (β - 1) := by ring
      _ = (1 / beta α β) * x ^ (α + k - 1) * (1 - x) ^ (β - 1) := by rw [hpow]
      _ = (beta (α + k) β / beta α β) * (1 / beta (α + k) β * x ^ (α + k - 1) * (1 - x) ^ (β - 1)) := by
          field_simp
  · ring

lemma integral_pow_mul_betaPDFReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    ∫ x, x ^ k * betaPDFReal α β x = beta (α + k) β / beta α β := by
  simp_rw [pow_mul_betaPDFReal hα hβ k]
  rw [integral_const_mul, integral_betaPDFReal_eq_one (by positivity) hβ, mul_one]

lemma beta_ratio_succ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    beta (α + (k + 1 : ℕ)) β / beta α β =
      ((α + k) / (α + β + k)) * (beta (α + k) β / beta α β) := by
  have h1 : α + ((k + 1 : ℕ) : ℝ) = (α + k) + 1 := by push_cast; ring
  have h2 : α + ((k + 1 : ℕ) : ℝ) + β = (α + k + β) + 1 := by push_cast; ring
  have h3 : α + k + β = α + β + k := by ring
  unfold beta
  rw [h2, h1, Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]
  have hga : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hgb : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hgab : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgabk : Real.Gamma (α + k + β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hden : α + k + β ≠ 0 := by positivity
  rw [h3] at hden ⊢
  field_simp

lemma part7 (d : ℝ) (hd : 1 < d) :
    (∫ x, (d * x) * betaPDFReal (1 / 2) ((d - 1) / 2) x) = 1 ∧
    (∫ x, (d * x) ^ 2 * betaPDFReal (1 / 2) ((d - 1) / 2) x) = 3 * d / (d + 2) := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < (d - 1) / 2 := by linarith
  have h0 : beta (1 / 2 + (0 : ℕ)) ((d - 1) / 2) / beta (1 / 2) ((d - 1) / 2) = 1 := by
    simp only [Nat.cast_zero, add_zero, div_self (beta_pos hα hβ).ne']
  have h1 : beta (1 / 2 + (1 : ℕ)) ((d - 1) / 2) / beta (1 / 2) ((d - 1) / 2) = 1 / d := by
    rw [beta_ratio_succ hα hβ 0, h0, mul_one]
    have hden : (1 / 2 : ℝ) + (d - 1) / 2 + (0 : ℕ) ≠ 0 := by push_cast; linarith
    have hd0 : d ≠ 0 := by linarith
    rw [div_eq_div_iff hden hd0]
    push_cast
    ring
  have h2 : beta (1 / 2 + (2 : ℕ)) ((d - 1) / 2) / beta (1 / 2) ((d - 1) / 2) =
      3 / (d * (d + 2)) := by
    rw [beta_ratio_succ hα hβ 1, h1]
    have hden : (1 / 2 : ℝ) + (d - 1) / 2 + (1 : ℕ) ≠ 0 := by push_cast; linarith
    have hd0 : d ≠ 0 := by linarith
    have hd2 : d + 2 ≠ 0 := by linarith
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hden hd0) (mul_ne_zero hd0 hd2)]
    push_cast
    ring
  constructor
  · have heq : (fun x => (d * x) * betaPDFReal (1 / 2) ((d - 1) / 2) x) =
        fun x => d * (x ^ 1 * betaPDFReal (1 / 2) ((d - 1) / 2) x) := by
      ext x; ring
    rw [heq, integral_const_mul, integral_pow_mul_betaPDFReal hα hβ 1, h1]
    have hd0 : d ≠ 0 := by linarith
    field_simp
  · have heq : (fun x => (d * x) ^ 2 * betaPDFReal (1 / 2) ((d - 1) / 2) x) =
        fun x => d ^ 2 * (x ^ 2 * betaPDFReal (1 / 2) ((d - 1) / 2) x) := by
      ext x; ring
    rw [heq, integral_const_mul, integral_pow_mul_betaPDFReal hα hβ 2, h2]
    have hd0 : d ≠ 0 := by linarith
    have hd2 : d + 2 ≠ 0 := by linarith
    field_simp

/-! ### Part 6: Beta law via moments and 2D rotations -/

lemma measure_eq_of_moments_eq_on_Icc (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
    (hν : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = ∫ x, x ^ k ∂ν) :
    μ = ν := by
  have hchar : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      (∀ᵐ x ∂ρ, x ∈ Icc (0 : ℝ) 1) → ∀ t : ℝ,
      charFun ρ t = ∑' k : ℕ, ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) *
        ((∫ x, x ^ k ∂ρ : ℝ) : ℂ) := by
    intro ρ _ hρ t
    rw [charFun_apply_real]
    have hexp : ∀ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) =
        ∑' k : ℕ, (((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) * ((x ^ k : ℝ) : ℂ) := by
      intro x
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
      refine tsum_congr fun k => ?_
      push_cast
      ring
    simp_rw [hexp]
    have hbound : ∀ k : ℕ, ∀ᵐ x ∂ρ,
        ‖(((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) * ((x ^ k : ℝ) : ℂ)‖ ≤
          |t| ^ k / (k.factorial : ℝ) := by
      intro k
      filter_upwards [hρ] with x hx
      rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
        abs_of_nonneg hx.1]
      have hxk : x ^ k ≤ 1 := pow_le_one₀ hx.1 hx.2
      calc |t| ^ k / (k.factorial : ℝ) * x ^ k
          ≤ |t| ^ k / (k.factorial : ℝ) * 1 := by
            gcongr
        _ = |t| ^ k / (k.factorial : ℝ) := mul_one _
    have hint : ∀ k : ℕ, Integrable
        (fun x : ℝ => (((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) * ((x ^ k : ℝ) : ℂ)) ρ := by
      intro k
      refine Integrable.mono' (integrable_const (|t| ^ k / (k.factorial : ℝ))) ?_ (hbound k)
      exact (Measurable.aestronglyMeasurable (by fun_prop))
    have hsum : Summable (fun k : ℕ =>
        ∫ x, ‖(((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) * ((x ^ k : ℝ) : ℂ)‖ ∂ρ) := by
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
        (fun k => ?_) (Real.summable_pow_div_factorial |t|)
      calc ∫ x, ‖(((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) * ((x ^ k : ℝ) : ℂ)‖ ∂ρ
          ≤ ∫ _x, |t| ^ k / (k.factorial : ℝ) ∂ρ :=
            integral_mono_ae (hint k).norm (integrable_const _) (hbound k)
        _ = |t| ^ k / (k.factorial : ℝ) := by simp
    rw [← integral_tsum_of_summable_integral_norm hint hsum]
    refine tsum_congr fun k => ?_
    rw [integral_const_mul, integral_complex_ofReal]
  apply Measure.ext_of_charFun
  ext t
  rw [hchar μ hμ t, hchar ν hν t]
  simp_rw [hmom]

lemma measurePreserving_product_of_isometry {d : ℕ} (U : Space d ≃ₗᵢ[ℝ] Space d) :
    MeasurePreserving (fun g : Fin d → ℝ => WithLp.ofLp (U (WithLp.toLp 2 g)))
      (product d) (product d) where
  measurable := (WithLp.measurable_ofLp 2 _).comp
    (U.continuous.measurable.comp (WithLp.measurable_toLp 2 _))
  map_eq := by
    have h1 : (fun g : Fin d → ℝ => WithLp.ofLp (U (WithLp.toLp 2 g))) =
        (WithLp.ofLp ∘ U) ∘ WithLp.toLp 2 := rfl
    rw [h1, ← Measure.map_map ((WithLp.measurable_ofLp 2 _).comp U.continuous.measurable)
      (WithLp.measurable_toLp 2 _),
      map_pi_eq_stdGaussian,
      ← Measure.map_map (WithLp.measurable_ofLp 2 _) U.continuous.measurable,
      stdGaussian_map U, ← map_pi_eq_stdGaussian,
      Measure.map_map (WithLp.measurable_ofLp 2 _) (WithLp.measurable_toLp 2 _)]
    have hid : (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin d → ℝ) → (Fin d → ℝ)) = id := rfl
    rw [hid, Measure.map_id]

lemma product_map_swap {d : ℕ} (i j : Fin d) :
    MeasurePreserving (fun g : Fin d → ℝ => g ∘ Equiv.swap i j)
      (product d) (product d) := by
  let U : Space d ≃ₗᵢ[ℝ] Space d :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have h : (fun g : Fin d → ℝ => g ∘ Equiv.swap i j) =
      fun g => WithLp.ofLp (U (WithLp.toLp 2 g)) := by
    ext g l
    simp [U, LinearIsometryEquiv.piLpCongrLeft_apply]
  rw [h]
  exact measurePreserving_product_of_isometry U

lemma product_map_neg {d : ℕ} :
    MeasurePreserving (fun g : Fin d → ℝ => -g) (product d) (product d) := by
  let U : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.neg ℝ
  have h : (fun g : Fin d → ℝ => -g) = fun g => WithLp.ofLp (U (WithLp.toLp 2 g)) := by
    ext g l
    simp [U]
  rw [h]
  exact measurePreserving_product_of_isometry U

lemma product_map_rot2D {d : ℕ} (i j : Fin d) (hij : i ≠ j) (θ : ℝ) :
    MeasurePreserving
      (fun g : Fin d → ℝ => fun l =>
        if l = i then Real.cos θ * g i + Real.sin θ * g j
        else if l = j then -Real.sin θ * g i + Real.cos θ * g j
        else g l)
      (product d) (product d) := by
  let f : Space d →ₗ[ℝ] Space d :=
    { toFun := fun x => WithLp.toLp 2 fun l =>
        if l = i then Real.cos θ * x i + Real.sin θ * x j
        else if l = j then -Real.sin θ * x i + Real.cos θ * x j
        else x l
      map_add' := fun x y => by
        ext l
        simp only [PiLp.add_apply, WithLp.ofLp_toLp]
        split_ifs <;> ring
      map_smul' := fun c x => by
        ext l
        simp only [PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  let finv : Space d →ₗ[ℝ] Space d :=
    { toFun := fun x => WithLp.toLp 2 fun l =>
        if l = i then Real.cos θ * x i - Real.sin θ * x j
        else if l = j then Real.sin θ * x i + Real.cos θ * x j
        else x l
      map_add' := fun x y => by
        ext l
        simp only [PiLp.add_apply, WithLp.ofLp_toLp]
        split_ifs <;> ring
      map_smul' := fun c x => by
        ext l
        simp only [PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  let e : Space d ≃ₗ[ℝ] Space d :=
    { f with
      invFun := finv
      left_inv := fun x => by
        ext l
        simp only [f, finv, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
        by_cases hli : l = i
        · subst hli
          simp only [if_true, hij.symm, if_false]
          linear_combination (x l) * hcs
        · by_cases hlj : l = j
          · subst hlj
            simp only [if_true, hij.symm, if_false]
            linear_combination (x l) * hcs
          · simp [hli, hlj]
      right_inv := fun x => by
        ext l
        simp only [f, finv, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
        by_cases hli : l = i
        · subst hli
          simp only [if_true, hij.symm, if_false]
          linear_combination (x l) * hcs
        · by_cases hlj : l = j
          · subst hlj
            simp only [if_true, hij.symm, if_false]
            linear_combination (x l) * hcs
          · simp [hli, hlj] }
  let U : Space d ≃ₗᵢ[ℝ] Space d :=
    { e with
      norm_map' := fun x => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        simp only [Real.norm_eq_abs, sq_abs]
        have hsum_eq : ∀ (F : Fin d → ℝ),
            ∑ l : Fin d, F l = F i + F j + ∑ l ∈ (Finset.univ.erase i).erase j, F l := by
          intro F
          have hi : i ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ i
          have hj : j ∈ (Finset.univ : Finset (Fin d)).erase i :=
            Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj]
          ring
        rw [hsum_eq, hsum_eq]
        have hrest : ∑ l ∈ (Finset.univ.erase i).erase j, (e x l) ^ 2 =
            ∑ l ∈ (Finset.univ.erase i).erase j, (x l) ^ 2 := by
          refine Finset.sum_congr rfl fun l hl => ?_
          have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
          have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          simp [e, f, hli, hlj]
        rw [hrest]
        have hfi : e x i = Real.cos θ * x i + Real.sin θ * x j := by simp [e, f]
        have hfj : e x j = -Real.sin θ * x i + Real.cos θ * x j := by simp [e, f, hij.symm]
        rw [hfi, hfj]
        linear_combination (x i ^ 2 + x j ^ 2) * hcs }
  exact measurePreserving_product_of_isometry U

lemma ae_energy_pos {d : ℕ} (hd : 0 < d) :
    ∀ᵐ g ∂(product d), 0 < energy g := by
  have h1 : ∀ᵐ z ∂(stdGaussian (Space d)), z ≠ 0 := by
    apply ae_ne_zero_stdGaussian
    simpa [Space] using hd
  rw [← map_pi_eq_stdGaussian, ae_map_iff (WithLp.measurable_toLp 2 _).aemeasurable
    (p := fun z : Space d => z ≠ 0) (isClosed_singleton.measurableSet.compl)] at h1
  filter_upwards [h1] with g hg
  have hnorm : 0 < ‖(WithLp.toLp 2 g : Space d)‖ := norm_pos_iff.mpr hg
  rw [norm_toLp_eq_sqrt_energy] at hnorm
  exact Real.sqrt_pos.mp hnorm

lemma unitCoord_abs_le_one {d : ℕ} (g : Fin d → ℝ) (i : Fin d) :
    |g i / Real.sqrt (energy g)| ≤ 1 := by
  by_cases h : energy g = 0
  · simp [h]
  · have hpos : 0 < energy g := lt_of_le_of_ne
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h)
    have hle : (g i) ^ 2 ≤ energy g :=
      Finset.single_le_sum (fun l _ => sq_nonneg (g l)) (Finset.mem_univ i)
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hpos), div_le_one (Real.sqrt_pos.mpr hpos)]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hle

lemma hasDerivAt_trig_term (m r : ℕ) (θ : ℝ) :
    HasDerivAt (fun t => Real.cos t ^ m * Real.sin t ^ r)
      ((m : ℝ) * Real.cos θ ^ (m - 1) * (-Real.sin θ) * Real.sin θ ^ r +
        Real.cos θ ^ m * ((r : ℝ) * Real.sin θ ^ (r - 1) * Real.cos θ)) θ := by
  have h1 : HasDerivAt (fun t => Real.cos t ^ m)
      ((m : ℝ) * Real.cos θ ^ (m - 1) * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).pow m
  have h2 : HasDerivAt (fun t => Real.sin t ^ r)
      ((r : ℝ) * Real.sin θ ^ (r - 1) * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).pow r
  exact h1.mul h2

lemma deriv2_trig_term_zero (m r : ℕ) :
    deriv (deriv (fun t => Real.cos t ^ m * Real.sin t ^ r)) 0 =
      if r = 0 then -(m : ℝ) else if r = 2 then 2 else 0 := by
  have hd1 : deriv (fun t => Real.cos t ^ m * Real.sin t ^ r) =
      fun t => -(m : ℝ) * (Real.cos t ^ (m - 1) * Real.sin t ^ (r + 1)) +
        (r : ℝ) * (Real.cos t ^ (m + 1) * Real.sin t ^ (r - 1)) := by
    ext t
    rw [(hasDerivAt_trig_term m r t).deriv]
    ring
  rw [hd1]
  have hA := (hasDerivAt_trig_term (m - 1) (r + 1) 0).const_mul (-(m : ℝ))
  have hB := (hasDerivAt_trig_term (m + 1) (r - 1) 0).const_mul (r : ℝ)
  rw [deriv_fun_add hA.differentiableAt hB.differentiableAt, hA.deriv, hB.deriv]
  rcases r with _ | _ | _ | r
  · simp
  · simp
  · simp
  · simp

lemma sphere_moment_recurrence {d : ℕ} (hd : 1 < d) (i : Fin d) (k : ℕ) :
    ∫ g, ((g i) ^ 2 / energy g) ^ (k + 1) ∂(product d) =
      ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + (d : ℝ))) *
        ∫ g, ((g i) ^ 2 / energy g) ^ k ∂(product d) := by
  have ⟨j, hij⟩ : ∃ j : Fin d, i ≠ j := by
    by_cases h0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  let u : (Fin d → ℝ) → Fin d → ℝ := fun g l => g l / Real.sqrt (energy g)
  have hu_sq : ∀ g l, (u g l) ^ 2 = (g l) ^ 2 / energy g := by
    intro g l
    have he_nn : 0 ≤ energy g := Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [u, div_pow]
    rw [Real.sq_sqrt he_nn]
  have hu_meas : ∀ l, Measurable (fun g => u g l) := fun l =>
    (measurable_pi_apply l).div ((Finset.measurable_sum _ fun m _ =>
      (measurable_pi_apply m).pow_const 2).sqrt)
  have hu_int : ∀ (a b : ℕ) (l₁ l₂ : Fin d),
      Integrable (fun g => u g l₁ ^ a * u g l₂ ^ b) (product d) := by
    intro a b l₁ l₂
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (((hu_meas l₁).pow_const a).mul ((hu_meas l₂).pow_const b)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
    have h1 := pow_le_one₀ (abs_nonneg _) (unitCoord_abs_le_one g l₁) (n := a)
    have h2 := pow_le_one₀ (abs_nonneg _) (unitCoord_abs_le_one g l₂) (n := b)
    nlinarith [pow_nonneg (abs_nonneg (u g l₁)) a]
  let N := 2 * k + 2
  let coeff : ℕ → ℝ := fun r =>
    (Nat.choose N r : ℝ) * ∫ g, u g i ^ (N - r) * u g j ^ r ∂(product d)
  let F : ℝ → ℝ := fun θ =>
    ∑ r ∈ Finset.range (N + 1), coeff r * (Real.cos θ ^ (N - r) * Real.sin θ ^ r)
  have hF_const : ∀ θ : ℝ, F θ = ∫ g, u g i ^ N ∂(product d) := by
    intro θ
    let R : (Fin d → ℝ) → (Fin d → ℝ) := fun g l =>
      if l = i then Real.cos θ * g i + Real.sin θ * g j
      else if l = j then -Real.sin θ * g i + Real.cos θ * g j
      else g l
    have hmp := product_map_rot2D i j hij θ
    have henergy : ∀ g, energy (R g) = energy g := by
      intro g
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hsum_eq : ∀ (G : Fin d → ℝ),
          ∑ l : Fin d, G l = G i + G j + ∑ l ∈ (Finset.univ.erase i).erase j, G l := by
        intro G
        have hi : i ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ i
        have hj : j ∈ (Finset.univ : Finset (Fin d)).erase i :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj]
        ring
      simp only [energy]
      rw [hsum_eq, hsum_eq]
      have hrest : ∑ l ∈ (Finset.univ.erase i).erase j, (R g l) ^ 2 =
          ∑ l ∈ (Finset.univ.erase i).erase j, (g l) ^ 2 := by
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        simp [R, hli, hlj]
      rw [hrest]
      simp only [R, if_true, hij.symm, if_false]
      linear_combination (g i ^ 2 + g j ^ 2) * hcs
    have hrot : ∫ g, u g i ^ N ∂(product d) =
        ∫ g, (Real.cos θ * u g i + Real.sin θ * u g j) ^ N ∂(product d) := by
      have h1 : ∫ g, u (R g) i ^ N ∂(product d) = ∫ g, u g i ^ N ∂(product d) := by
        rw [← integral_map hmp.measurable.aemeasurable (f := fun g => u g i ^ N)
          ((hu_meas i).pow_const N).aestronglyMeasurable, hmp.map_eq]
      rw [← h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      simp only [u, R, if_true, henergy]
      ring
    rw [hrot]
    have hexp : ∀ g, (Real.cos θ * u g i + Real.sin θ * u g j) ^ N =
        ∑ r ∈ Finset.range (N + 1),
          ((Nat.choose N r : ℝ) * (Real.cos θ ^ (N - r) * Real.sin θ ^ r)) *
            (u g i ^ (N - r) * u g j ^ r) := by
      intro g
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_pow, mul_pow]
      ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun r _ => (hu_int (N - r) r i j).const_mul _]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_const_mul]
    simp only [coeff]
    ring
  have hderiv2_zero : deriv (deriv F) 0 = 0 := by
    have hFeq : F = fun _ => ∫ g, u g i ^ N ∂(product d) := funext hF_const
    rw [hFeq]
    simp
  have hderiv2_sum : deriv (deriv F) 0 =
      ∑ r ∈ Finset.range (N + 1),
        coeff r * deriv (deriv (fun t => Real.cos t ^ (N - r) * Real.sin t ^ r)) 0 := by
    have hdiff1 : ∀ r ∈ Finset.range (N + 1), ∀ t,
        DifferentiableAt ℝ (fun t => coeff r * (Real.cos t ^ (N - r) * Real.sin t ^ r)) t :=
      fun r _ t => ((hasDerivAt_trig_term (N - r) r t).const_mul (coeff r)).differentiableAt
    have hd1 : deriv F = fun t =>
        ∑ r ∈ Finset.range (N + 1),
          coeff r * deriv (fun s => Real.cos s ^ (N - r) * Real.sin s ^ r) t := by
      ext t
      change deriv (fun s => ∑ r ∈ Finset.range (N + 1),
        coeff r * (Real.cos s ^ (N - r) * Real.sin s ^ r)) t = _
      rw [deriv_fun_sum (fun r hr => hdiff1 r hr t)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [deriv_const_mul _ (hasDerivAt_trig_term (N - r) r t).differentiableAt]
    rw [hd1]
    have hdiff2 : ∀ r ∈ Finset.range (N + 1),
        DifferentiableAt ℝ (fun t => coeff r * deriv (fun s => Real.cos s ^ (N - r) * Real.sin s ^ r) t) 0 := by
      intro r _
      have hdeq : deriv (fun s => Real.cos s ^ (N - r) * Real.sin s ^ r) =
          fun t => -((N - r : ℕ) : ℝ) * (Real.cos t ^ (N - r - 1) * Real.sin t ^ (r + 1)) +
            (r : ℝ) * (Real.cos t ^ (N - r + 1) * Real.sin t ^ (r - 1)) := by
        ext t
        rw [(hasDerivAt_trig_term (N - r) r t).deriv]
        ring
      rw [hdeq]
      exact (((hasDerivAt_trig_term (N - r - 1) (r + 1) 0).const_mul _).add
        ((hasDerivAt_trig_term (N - r + 1) (r - 1) 0).const_mul _)).const_mul (coeff r) |>.differentiableAt
    rw [deriv_fun_sum (fun r hr => hdiff2 r hr)]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hdeq : deriv (fun s => Real.cos s ^ (N - r) * Real.sin s ^ r) =
        fun t => -((N - r : ℕ) : ℝ) * (Real.cos t ^ (N - r - 1) * Real.sin t ^ (r + 1)) +
          (r : ℝ) * (Real.cos t ^ (N - r + 1) * Real.sin t ^ (r - 1)) := by
      ext t
      rw [(hasDerivAt_trig_term (N - r) r t).deriv]
      ring
    have hdiff_inner : DifferentiableAt ℝ (deriv (fun s => Real.cos s ^ (N - r) * Real.sin s ^ r)) 0 := by
      rw [hdeq]
      exact (((hasDerivAt_trig_term (N - r - 1) (r + 1) 0).const_mul _).add
        ((hasDerivAt_trig_term (N - r + 1) (r - 1) 0).const_mul _)).differentiableAt
    rw [deriv_const_mul _ hdiff_inner]
  rw [hderiv2_zero] at hderiv2_sum
  simp_rw [deriv2_trig_term_zero] at hderiv2_sum
  have hsum_eval : ∑ r ∈ Finset.range (N + 1),
      coeff r * (if r = 0 then -((N - r : ℕ) : ℝ) else if r = 2 then 2 else 0) =
      coeff 0 * -(N : ℝ) + coeff 2 * 2 := by
    have h0mem : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have h2mem : 2 ∈ (Finset.range (N + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h2mem]
    have hrest : ∑ r ∈ ((Finset.range (N + 1)).erase 0).erase 2,
        coeff r * (if r = 0 then -((N - r : ℕ) : ℝ) else if r = 2 then 2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr2 : r ≠ 2 := (Finset.mem_erase.mp hr).1
      have hr0 : r ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [hr0, hr2]
    rw [hrest]
    simp
  rw [hsum_eval] at hderiv2_sum
  have hchoose2 : (Nat.choose N 2 : ℝ) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ N * (N - 1) := Nat.even_mul_pred_self N |>.two_dvd
    have hcast : ((N * (N - 1) / 2 : ℕ) : ℝ) * 2 = ((N * (N - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdiv
    rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hrel : ∫ g, u g i ^ N ∂(product d) =
      ((N : ℝ) - 1) * ∫ g, u g i ^ (N - 2) * u g j ^ 2 ∂(product d) := by
    have hNne : (N : ℝ) ≠ 0 := by positivity
    simp only [coeff, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero,
      mul_one] at hderiv2_sum
    have hcomb : (N : ℝ) * (∫ g, u g i ^ N ∂(product d)) =
        (N : ℝ) * (((N : ℝ) - 1) * ∫ g, u g i ^ (N - 2) * u g j ^ 2 ∂(product d)) := by
      linear_combination hderiv2_sum + (∫ g, u g i ^ (N - 2) * u g j ^ 2 ∂(product d)) * hchoose2
    exact mul_left_cancel₀ hNne hcomb
  have hswap_eq : ∀ l : Fin d, l ≠ i →
      ∫ g, u g i ^ (N - 2) * u g l ^ 2 ∂(product d) =
        ∫ g, u g i ^ (N - 2) * u g j ^ 2 ∂(product d) := by
    intro l hli
    have hmp := product_map_swap l j
    have h1 : ∫ g, u (g ∘ Equiv.swap l j) i ^ (N - 2) * u (g ∘ Equiv.swap l j) l ^ 2 ∂(product d) =
        ∫ g, u g i ^ (N - 2) * u g l ^ 2 ∂(product d) := by
      rw [← integral_map hmp.measurable.aemeasurable
        (f := fun g => u g i ^ (N - 2) * u g l ^ 2)
        (((hu_meas i).pow_const (N - 2)).mul ((hu_meas l).pow_const 2)).aestronglyMeasurable,
        hmp.map_eq]
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    have henergy_swap : energy (g ∘ Equiv.swap l j) = energy g := by
      simp only [energy, Function.comp_apply]
      exact Equiv.sum_comp (Equiv.swap l j) (fun m => (g m) ^ 2)
    have hsi : Equiv.swap l j i = i := Equiv.swap_apply_of_ne_of_ne hli.symm hij
    simp only [u, Function.comp_apply, henergy_swap, hsi, Equiv.swap_apply_left]
  have hsum_u : ∫ g, u g i ^ (N - 2) ∂(product d) =
      ∫ g, u g i ^ N ∂(product d) +
        ((d : ℝ) - 1) * ∫ g, u g i ^ (N - 2) * u g j ^ 2 ∂(product d) := by
    have hae : ∀ᵐ g ∂(product d),
        u g i ^ (N - 2) = ∑ l : Fin d, u g i ^ (N - 2) * u g l ^ 2 := by
      filter_upwards [ae_energy_pos (by omega : 0 < d)] with g hg
      rw [← Finset.mul_sum]
      have h1 : ∑ l : Fin d, u g l ^ 2 = 1 := by
        simp_rw [hu_sq, ← Finset.sum_div]
        exact div_self hg.ne'
      rw [h1, mul_one]
    rw [integral_congr_ae hae, integral_finsetSum _ fun l _ => hu_int (N - 2) 2 i l]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      dsimp only
      rw [← pow_add]
      have h : N - 2 + 2 = N := by dsimp only [N]; omega
      rw [h]
    · have hconst : ∑ l ∈ Finset.univ.erase i,
          ∫ g, u g i ^ (N - 2) * u g l ^ 2 ∂(product d) =
          ∑ _l ∈ Finset.univ.erase i, ∫ g, u g i ^ (N - 2) * u g j ^ 2 ∂(product d) :=
        Finset.sum_congr rfl fun l hl => hswap_eq l (Finset.mem_erase.mp hl).1
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have heq1 : ∫ g, ((g i) ^ 2 / energy g) ^ (k + 1) ∂(product d) =
      ∫ g, u g i ^ N ∂(product d) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only
    rw [← hu_sq, ← pow_mul]
    have h : 2 * (k + 1) = N := by dsimp only [N]; omega
    rw [h]
  have heq2 : ∫ g, ((g i) ^ 2 / energy g) ^ k ∂(product d) =
      ∫ g, u g i ^ (N - 2) ∂(product d) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only
    rw [← hu_sq, ← pow_mul]
    have h : 2 * k = N - 2 := by dsimp only [N]; omega
    rw [h]
  rw [heq1, heq2, hsum_u]
  have hNcast : (N : ℝ) - 1 = 2 * (k : ℝ) + 1 := by
    dsimp only [N]
    push_cast
    ring
  rw [hNcast] at hrel
  have hden : 2 * (k : ℝ) + (d : ℝ) ≠ 0 := by positivity
  have hnum : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  rw [hrel]
  field_simp
  ring

lemma part6 (d : ℕ) (hd : 1 < d) (i : Fin d) :
    (product d).map (fun g => (sphereScore g i) ^ 2 / (d : ℝ)) =
      betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hf_eq : (fun g : Fin d → ℝ => (sphereScore g i) ^ 2 / (d : ℝ)) =
      fun g => (g i) ^ 2 / energy g := by
    ext g
    have he_nn : 0 ≤ energy g := Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [sphereScore, mul_pow, div_pow]
    rw [Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt he_nn]
    field_simp
  rw [hf_eq]
  have hf_meas : Measurable (fun g : Fin d → ℝ => (g i) ^ 2 / energy g) :=
    ((measurable_pi_apply i).pow_const 2).div
      (Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).pow_const 2)
  have : IsProbabilityMeasure ((product d).map (fun g => (g i) ^ 2 / energy g)) :=
    Measure.isProbabilityMeasure_map hf_meas.aemeasurable
  have : IsProbabilityMeasure (betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)) :=
    isProbabilityMeasureBeta hα hβ
  apply measure_eq_of_moments_eq_on_Icc
  · rw [ae_map_iff hf_meas.aemeasurable (p := fun x => x ∈ Icc (0 : ℝ) 1) measurableSet_Icc]
    refine Filter.Eventually.of_forall fun g => ⟨?_, ?_⟩
    · exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · by_cases h : energy g = 0
      · simp [h]
      · have hpos : 0 < energy g := lt_of_le_of_ne
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h)
        exact (div_le_one hpos).mpr
          (Finset.single_le_sum (fun l _ => sq_nonneg (g l)) (Finset.mem_univ i))
  · rw [ae_iff]
    change (volume.withDensity (betaPDF (1 / 2) (((d : ℝ) - 1) / 2))) (Icc (0 : ℝ) 1)ᶜ = 0
    rw [withDensity_apply _ measurableSet_Icc.compl]
    refine setLIntegral_eq_zero measurableSet_Icc.compl fun x hx => ?_
    rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · exact betaPDF_eq_zero_of_nonpos h.le
    · exact betaPDF_eq_zero_of_one_le h.le
  · have hbeta_mom : ∀ k : ℕ, ∫ x, x ^ k ∂(betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)) =
        beta (1 / 2 + k) (((d : ℝ) - 1) / 2) / beta (1 / 2) (((d : ℝ) - 1) / 2) := by
      intro k
      have hpdf_m : Measurable (betaPDF (1 / 2) (((d : ℝ) - 1) / 2)) :=
        (measurable_betaPDFReal _ _).ennreal_ofReal
      have hpdf_lt : ∀ᵐ x ∂volume, betaPDF (1 / 2) (((d : ℝ) - 1) / 2) x < ∞ :=
        Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
      rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul hpdf_m hpdf_lt]
      have heq : (fun x : ℝ => (betaPDF (1 / 2) (((d : ℝ) - 1) / 2) x).toReal • x ^ k) =
          fun x => x ^ k * betaPDFReal (1 / 2) (((d : ℝ) - 1) / 2) x := by
        ext x
        rw [smul_eq_mul, mul_comm, betaPDF, ENNReal.toReal_ofReal]
        unfold betaPDFReal
        split_ifs with hx
        · have hpos := betaPDFReal_pos hx.1 hx.2 hα hβ
          rw [betaPDFReal, if_pos hx] at hpos
          exact hpos.le
        · exact le_rfl
      rw [heq, integral_pow_mul_betaPDFReal hα hβ k]
    intro k
    rw [integral_map hf_meas.aemeasurable (f := fun x : ℝ => x ^ k) (by fun_prop), hbeta_mom k]
    induction k with
    | zero =>
      simp only [pow_zero, integral_const, probReal_univ, one_smul, Nat.cast_zero, add_zero,
        div_self (beta_pos hα hβ).ne']
    | succ k ih =>
      rw [sphere_moment_recurrence hd i k, ih, beta_ratio_succ hα hβ k]
      congr 1
      have hden1 : (1 / 2 : ℝ) + ((d : ℝ) - 1) / 2 + (k : ℝ) ≠ 0 := by positivity
      have hden2 : 2 * (k : ℝ) + (d : ℝ) ≠ 0 := by positivity
      rw [div_eq_div_iff hden2 hden1]
      ring

/-! ### Part 5: Normal coupling and moments of sphereScore -/

lemma integral_normal_sq : ∫ x, x ^ 2 ∂normal = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa [normal] using h

lemma integral_normal_pow_four : ∫ x, x ^ 4 ∂normal = 3 := by
  have hmgf : ∫ x, x ^ 4 ∂(gaussianReal 0 1) =
      iteratedDeriv 4 (mgf (fun x => x) (gaussianReal 0 1)) 0 := by
    rw [iteratedDeriv_mgf_zero] <;> simp
  rw [normal, hmgf, mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul]
  have hd1 : deriv (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      fun t => t * Real.exp (t ^ 2 / 2) := by
    ext t
    rw [_root_.deriv_exp (by fun_prop), deriv_div_const, deriv_fun_pow (by fun_prop)]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, deriv_id'', mul_one]
    ring
  have hd2 : deriv (fun t : ℝ => t * Real.exp (t ^ 2 / 2)) =
      fun t => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
    ext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), deriv_id'', hd1]
    ring
  have hd3 : deriv (fun t : ℝ => (1 + t ^ 2) * Real.exp (t ^ 2 / 2)) =
      fun t => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
    ext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), deriv_fun_add (by fun_prop) (by fun_prop),
      deriv_const, deriv_fun_pow (by fun_prop), deriv_id'', hd1]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, zero_add]
    ring
  have hd4 : deriv (fun t : ℝ => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2)) 0 = 3 := by
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), deriv_fun_add (by fun_prop) (by fun_prop),
      deriv_const_mul _ (by fun_prop), deriv_fun_pow (by fun_prop), deriv_id'', hd1]
    norm_num
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    hd1, hd2, hd3, hd4]

lemma integrable_normal_pow (k : ℕ) : Integrable (fun x : ℝ => x ^ k) normal := by
  have hmem := memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)
  by_cases hk : k = 0
  · subst hk; simp
  · have h := hmem.integrable_norm_rpow (by positivity) (by simp)
    refine h.mono (measurable_id.pow_const k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    simp [Real.norm_eq_abs, Real.rpow_natCast]

lemma integrable_energy_sub_sq_term (d : ℕ) (i j : Fin d) :
    Integrable (fun g : Fin d → ℝ => ((g i) ^ 2 - 1) * ((g j) ^ 2 - 1)) (product d) := by
  by_cases hij : i = j
  · subst hij
    have h1 : Integrable (fun x : ℝ => (x ^ 2 - 1) * (x ^ 2 - 1)) normal := by
      have heq : (fun x : ℝ => (x ^ 2 - 1) * (x ^ 2 - 1)) =
          fun x => x ^ 4 - 2 * x ^ 2 + 1 := by ext x; ring
      rw [heq]
      exact ((integrable_normal_pow 4).sub ((integrable_normal_pow 2).const_mul 2)).add
        (integrable_const 1)
    exact integrable_comp_eval (μ := fun _ : Fin d => normal) (i := i) h1
  · have hprod_eq : (fun g : Fin d → ℝ => ((g i) ^ 2 - 1) * ((g j) ^ 2 - 1)) =
        fun g => ∏ k : Fin d, (if k = i then (g k) ^ 2 - 1 else if k = j then (g k) ^ 2 - 1 else 1) := by
      ext g
      have hi : i ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ i
      have hj : j ∈ (Finset.univ : Finset (Fin d)).erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hj]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
          (if k = i then (g k) ^ 2 - 1 else if k = j then (g k) ^ 2 - 1 else (1 : ℝ)) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hki, hkj]
      rw [hrest, mul_one]
      simp [Ne.symm hij]
    rw [hprod_eq]
    refine Integrable.fintype_prod (f := fun k (x : ℝ) =>
      if k = i then x ^ 2 - 1 else if k = j then x ^ 2 - 1 else 1) fun k => ?_
    split_ifs
    · exact (integrable_normal_pow 2).sub (integrable_const 1)
    · exact (integrable_normal_pow 2).sub (integrable_const 1)
    · exact integrable_const 1

lemma integrable_energy_sub_sq (d : ℕ) :
    Integrable (fun g : Fin d → ℝ => (energy g - (d : ℝ)) ^ 2) (product d) := by
  have hexp : (fun g : Fin d → ℝ => (energy g - (d : ℝ)) ^ 2) =
      fun g => ∑ i : Fin d, ∑ j : Fin d, ((g i) ^ 2 - 1) * ((g j) ^ 2 - 1) := by
    ext g
    have hsub : energy g - (d : ℝ) = ∑ i : Fin d, ((g i) ^ 2 - 1) := by
      simp [energy, Finset.sum_sub_distrib]
    rw [hsub, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [hexp]
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => integrable_energy_sub_sq_term d i j

lemma integral_energy_sub_sq (d : ℕ) :
    ∫ g, (energy g - (d : ℝ)) ^ 2 ∂(product d) = 2 * (d : ℝ) := by
  have hexp : ∀ g : Fin d → ℝ, (energy g - (d : ℝ)) ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, ((g i) ^ 2 - 1) * ((g j) ^ 2 - 1) := by
    intro g
    have hsub : energy g - (d : ℝ) = ∑ i : Fin d, ((g i) ^ 2 - 1) := by
      simp [energy, Finset.sum_sub_distrib]
    rw [hsub, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => integrable_energy_sub_sq_term d i j]
  have hterm : ∀ i : Fin d,
      ∫ g, ∑ j : Fin d, ((g i) ^ 2 - 1) * ((g j) ^ 2 - 1) ∂(product d) = 2 := by
    intro i
    rw [integral_finsetSum _ fun j _ => integrable_energy_sub_sq_term d i j,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : ∫ g, ((g i) ^ 2 - 1) * ((g i) ^ 2 - 1) ∂(product d) = 2 := by
      have hmp := measurePreserving_eval (fun _ : Fin d => normal) i
      have hcomp : ∫ g, ((g i) ^ 2 - 1) * ((g i) ^ 2 - 1) ∂(product d) =
          ∫ x, (x ^ 2 - 1) * (x ^ 2 - 1) ∂normal := by
        rw [← integral_map hmp.measurable.aemeasurable (f := fun x : ℝ => (x ^ 2 - 1) * (x ^ 2 - 1))
          (by fun_prop), hmp.map_eq]
      rw [hcomp]
      have heq : (fun x : ℝ => (x ^ 2 - 1) * (x ^ 2 - 1)) =
          fun x => x ^ 4 - 2 * x ^ 2 + 1 := by ext x; ring
      have hsub_int : Integrable (fun x : ℝ => x ^ 4 - 2 * x ^ 2) normal :=
        (integrable_normal_pow 4).sub ((integrable_normal_pow 2).const_mul 2)
      have h2_int : Integrable (fun x : ℝ => 2 * x ^ 2) normal :=
        (integrable_normal_pow 2).const_mul 2
      rw [heq, integral_add hsub_int (integrable_const 1),
        integral_sub (integrable_normal_pow 4) h2_int, integral_const_mul,
        integral_normal_pow_four, integral_normal_sq]
      simp
      norm_num
    have hoff : ∑ j ∈ Finset.univ.erase i,
        ∫ g, ((g i) ^ 2 - 1) * ((g j) ^ 2 - 1) ∂(product d) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hprod_eq : (fun g : Fin d → ℝ => ((g i) ^ 2 - 1) * ((g j) ^ 2 - 1)) =
          fun g => ∏ k : Fin d, (if k = i then (g k) ^ 2 - 1 else if k = j then (g k) ^ 2 - 1 else 1) := by
        ext g
        have hi : i ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ i
        have hj' : j ∈ (Finset.univ : Finset (Fin d)).erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hj']
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
            (if k = i then (g k) ^ 2 - 1 else if k = j then (g k) ^ 2 - 1 else (1 : ℝ)) = 1 := by
          refine Finset.prod_eq_one fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hki, hkj]
        rw [hrest, mul_one]
        simp [Ne.symm hij]
      rw [hprod_eq, integral_fintype_prod_eq_prod (f := fun k (x : ℝ) =>
        if k = i then x ^ 2 - 1 else if k = j then x ^ 2 - 1 else 1)]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [if_true]
      rw [integral_sub (integrable_normal_pow 2) (integrable_const 1), integral_normal_sq]
      simp
    rw [hdiag, hoff, add_zero]
  simp_rw [hterm]
  simp [mul_comm]

lemma sphereScore_measurable {d : ℕ} (l : Fin d) :
    Measurable (fun g : Fin d → ℝ => sphereScore g l) :=
  (measurable_const.div ((Finset.measurable_sum _ fun m _ =>
    (measurable_pi_apply m).pow_const 2).sqrt)).mul (measurable_pi_apply l)

lemma sphereScore_abs_le {d : ℕ} (g : Fin d → ℝ) (l : Fin d) :
    |sphereScore g l| ≤ Real.sqrt d := by
  have h1 : sphereScore g l = Real.sqrt d * (g l / Real.sqrt (energy g)) := by
    simp only [sphereScore]; ring
  rw [h1, abs_mul, abs_of_nonneg (Real.sqrt_nonneg d)]
  calc Real.sqrt d * |g l / Real.sqrt (energy g)|
      ≤ Real.sqrt d * 1 := by gcongr; exact unitCoord_abs_le_one g l
    _ = Real.sqrt d := mul_one _

lemma sphereScore_pow_integrable {d : ℕ} (l : Fin d) (k : ℕ) :
    Integrable (fun g => (sphereScore g l) ^ k) (product d) := by
  refine Integrable.mono' (integrable_const (Real.sqrt d ^ k))
    ((sphereScore_measurable l).pow_const k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (sphereScore_abs_le g l) k

lemma part5_bound (d : ℕ) (hd : 0 < d) (i : Fin d) :
    Real.sqrt (∫ g, (sphereScore g i - g i) ^ 2 ∂(product d)) ≤ Real.sqrt (2 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  apply Real.sqrt_le_sqrt
  have herr_int : ∀ l : Fin d, Integrable (fun g => (sphereScore g l - g l) ^ 2) (product d) := by
    intro l
    have heq : (fun g : Fin d → ℝ => (sphereScore g l - g l) ^ 2) =
        fun g => (sphereScore g l) ^ 2 - 2 * (sphereScore g l * g l) + (g l) ^ 2 := by
      ext g; ring
    rw [heq]
    have hg_sq : Integrable (fun g : Fin d → ℝ => (g l) ^ 2) (product d) :=
      integrable_comp_eval (μ := fun _ : Fin d => normal) (i := l) (integrable_normal_pow 2)
    have hcross : Integrable (fun g : Fin d → ℝ => sphereScore g l * g l) (product d) := by
      have hg1 : Integrable (fun g : Fin d → ℝ => |g l|) (product d) :=
        (integrable_comp_eval (μ := fun _ : Fin d => normal) (i := l)
          (integrable_normal_pow 1)).norm.congr
          (Filter.Eventually.of_forall fun g => by simp)
      refine Integrable.mono' (hg1.const_mul (Real.sqrt d))
        ((sphereScore_measurable l).mul (measurable_pi_apply l)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun g => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      gcongr
      exact sphereScore_abs_le g l
    exact ((sphereScore_pow_integrable l 2).sub (hcross.const_mul 2)).add hg_sq
  have hswap : ∀ l : Fin d,
      ∫ g, (sphereScore g l - g l) ^ 2 ∂(product d) =
        ∫ g, (sphereScore g i - g i) ^ 2 ∂(product d) := by
    intro l
    have hmp := product_map_swap l i
    have hcomp : ∫ g, (sphereScore (g ∘ Equiv.swap l i) l - (g ∘ Equiv.swap l i) l) ^ 2 ∂(product d) =
        ∫ g, (sphereScore g l - g l) ^ 2 ∂(product d) := by
      rw [← integral_map hmp.measurable.aemeasurable
        (f := fun g : Fin d → ℝ => (sphereScore g l - g l) ^ 2)
        (((sphereScore_measurable l).sub (measurable_pi_apply l)).pow_const 2).aestronglyMeasurable,
        hmp.map_eq]
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    have henergy_swap : energy (g ∘ Equiv.swap l i) = energy g := by
      simp only [energy, Function.comp_apply]
      exact Equiv.sum_comp (Equiv.swap l i) (fun m => (g m) ^ 2)
    simp only [sphereScore, Function.comp_apply, henergy_swap, Equiv.swap_apply_left]
  have hsum_eq : (d : ℝ) * ∫ g, (sphereScore g i - g i) ^ 2 ∂(product d) =
      ∫ g, ∑ l : Fin d, (sphereScore g l - g l) ^ 2 ∂(product d) := by
    rw [integral_finsetSum _ fun l _ => herr_int l]
    simp_rw [hswap]
    simp
  have hpoint : ∀ᵐ g ∂(product d),
      ∑ l : Fin d, (sphereScore g l - g l) ^ 2 ≤ (energy g - (d : ℝ)) ^ 2 / (d : ℝ) := by
    filter_upwards [ae_energy_pos hd] with g hg
    have hR : 0 < Real.sqrt (energy g) := Real.sqrt_pos.mpr hg
    have hS : ∑ l : Fin d, (sphereScore g l - g l) ^ 2 =
        (Real.sqrt d - Real.sqrt (energy g)) ^ 2 := by
      have hterm : ∀ l : Fin d, (sphereScore g l - g l) ^ 2 =
          (Real.sqrt d / Real.sqrt (energy g) - 1) ^ 2 * (g l) ^ 2 := by
        intro l; simp only [sphereScore]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      change (Real.sqrt d / Real.sqrt (energy g) - 1) ^ 2 * energy g = _
      calc (Real.sqrt d / Real.sqrt (energy g) - 1) ^ 2 * energy g
          = (Real.sqrt d / Real.sqrt (energy g) - 1) ^ 2 * (Real.sqrt (energy g)) ^ 2 := by
            rw [Real.sq_sqrt hg.le]
        _ = ((Real.sqrt d / Real.sqrt (energy g) - 1) * Real.sqrt (energy g)) ^ 2 := by ring
        _ = (Real.sqrt d - Real.sqrt (energy g)) ^ 2 := by
            rw [sub_mul, div_mul_cancel₀ _ hR.ne', one_mul]
    rw [hS]
    have hdiff : (Real.sqrt d - Real.sqrt (energy g)) * (Real.sqrt d + Real.sqrt (energy g)) =
        (d : ℝ) - energy g := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt hg.le]
    have hsum_ge : Real.sqrt d ≤ Real.sqrt d + Real.sqrt (energy g) := by linarith
    have hsq_ge : (d : ℝ) ≤ (Real.sqrt d + Real.sqrt (energy g)) ^ 2 := by
      have := sq_le_sq' (by linarith [Real.sqrt_nonneg d]) hsum_ge
      rwa [Real.sq_sqrt (Nat.cast_nonneg d)] at this
    rw [le_div_iff₀ hd_pos]
    calc (Real.sqrt d - Real.sqrt (energy g)) ^ 2 * (d : ℝ)
        ≤ (Real.sqrt d - Real.sqrt (energy g)) ^ 2 * (Real.sqrt d + Real.sqrt (energy g)) ^ 2 := by
          gcongr
      _ = ((Real.sqrt d - Real.sqrt (energy g)) * (Real.sqrt d + Real.sqrt (energy g))) ^ 2 := by
          ring
      _ = ((d : ℝ) - energy g) ^ 2 := by rw [hdiff]
      _ = (energy g - (d : ℝ)) ^ 2 := by ring
  have hle : (d : ℝ) * ∫ g, (sphereScore g i - g i) ^ 2 ∂(product d) ≤ 2 := by
    rw [hsum_eq]
    calc ∫ g, ∑ l : Fin d, (sphereScore g l - g l) ^ 2 ∂(product d)
        ≤ ∫ g, (energy g - (d : ℝ)) ^ 2 / (d : ℝ) ∂(product d) :=
          integral_mono_ae (integrable_finsetSum _ fun l _ => herr_int l)
            ((integrable_energy_sub_sq d).div_const (d : ℝ)) hpoint
      _ = (∫ g, (energy g - (d : ℝ)) ^ 2 ∂(product d)) / (d : ℝ) := integral_div _ _
      _ = (2 * (d : ℝ)) / (d : ℝ) := by rw [integral_energy_sub_sq d]
      _ = 2 := by field_simp
  rw [le_div_iff₀ hd_pos]
  linarith

lemma part5_mean (d : ℕ) (i : Fin d) :
    (∫ g, sphereScore g i ∂(product d)) = 0 := by
  have hmp := product_map_neg (d := d)
  have hneg : ∫ g, sphereScore g i ∂(product d) =
      ∫ g, sphereScore (-g) i ∂(product d) := by
    rw [← integral_map hmp.measurable.aemeasurable (sphereScore_measurable i).aestronglyMeasurable,
      hmp.map_eq]
  have henergy_neg : ∀ g : Fin d → ℝ, energy (-g) = energy g := fun g => by
    simp [energy]
  have hs_neg : ∀ g : Fin d → ℝ, sphereScore (-g) i = -sphereScore g i := fun g => by
    simp [sphereScore, henergy_neg]
  simp_rw [hs_neg] at hneg
  rw [integral_neg] at hneg
  linarith

lemma part5_var (d : ℕ) (hd : 0 < d) (i : Fin d) :
    (∫ g, (sphereScore g i) ^ 2 ∂(product d)) = 1 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hswap : ∀ l : Fin d,
      ∫ g, (sphereScore g l) ^ 2 ∂(product d) = ∫ g, (sphereScore g i) ^ 2 ∂(product d) := by
    intro l
    have hmp := product_map_swap l i
    have hcomp : ∫ g, (sphereScore (g ∘ Equiv.swap l i) l) ^ 2 ∂(product d) =
        ∫ g, (sphereScore g l) ^ 2 ∂(product d) := by
      rw [← integral_map hmp.measurable.aemeasurable
        ((sphereScore_measurable l).pow_const 2).aestronglyMeasurable, hmp.map_eq]
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    have henergy_swap : energy (g ∘ Equiv.swap l i) = energy g := by
      simp only [energy, Function.comp_apply]
      exact Equiv.sum_comp (Equiv.swap l i) (fun m => (g m) ^ 2)
    simp only [sphereScore, Function.comp_apply, henergy_swap, Equiv.swap_apply_left]
  have hsum_eq : (d : ℝ) * ∫ g, (sphereScore g i) ^ 2 ∂(product d) = (d : ℝ) := by
    have hae : ∀ᵐ g ∂(product d), ∑ l : Fin d, (sphereScore g l) ^ 2 = (d : ℝ) := by
      filter_upwards [ae_energy_pos hd] with g hg
      have hterm : ∀ l : Fin d, (sphereScore g l) ^ 2 = ((d : ℝ) / energy g) * (g l) ^ 2 := by
        intro l
        simp only [sphereScore, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg d),
          Real.sq_sqrt hg.le]
      simp_rw [hterm, ← Finset.mul_sum]
      change ((d : ℝ) / energy g) * energy g = (d : ℝ)
      exact div_mul_cancel₀ _ hg.ne'
    calc (d : ℝ) * ∫ g, (sphereScore g i) ^ 2 ∂(product d)
        = ∑ l : Fin d, ∫ g, (sphereScore g l) ^ 2 ∂(product d) := by
          simp_rw [hswap]; simp
      _ = ∫ g, ∑ l : Fin d, (sphereScore g l) ^ 2 ∂(product d) :=
          (integral_finsetSum _ fun l _ => sphereScore_pow_integrable l 2).symm
      _ = ∫ _g, (d : ℝ) ∂(product d) := integral_congr_ae hae
      _ = (d : ℝ) := by simp
  exact mul_left_cancel₀ hd_ne (by linarith)

lemma part5_fourth (d : ℕ) (hd : 0 < d) (i : Fin d) :
    (∫ g, (sphereScore g i) ^ 4 ∂(product d)) = 3 * d / (d + 2) := by
  by_cases hd1 : d = 1
  · subst hd1
    have hae : ∀ᵐ g ∂(product 1), (sphereScore g i) ^ 4 = 1 := by
      filter_upwards [ae_energy_pos (by omega : 0 < 1)] with g hg
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      have he : energy g = (g 0) ^ 2 := by simp [energy]
      have hg0 : g 0 ≠ 0 := by
        intro h; rw [he, h] at hg; norm_num at hg
      simp only [sphereScore, he, Nat.cast_one, Real.sqrt_one, one_div]
      rw [Real.sqrt_sq_eq_abs]
      have habs : (|g 0|)⁻¹ * g 0 = 1 ∨ (|g 0|)⁻¹ * g 0 = -1 := by
        rcases lt_or_gt_of_ne hg0 with h | h
        · right; rw [abs_of_neg h]; field_simp
        · left; rw [abs_of_pos h]; field_simp
      rcases habs with h | h <;> rw [h] <;> norm_num
    rw [integral_congr_ae hae]
    simp
    norm_num
  · have hd_gt : 1 < d := by omega
    have hd_gt_r : (1 : ℝ) < d := by exact_mod_cast hd_gt
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hα : (0 : ℝ) < 1 / 2 := by norm_num
    have hβ : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
    have hf_meas : Measurable (fun g : Fin d → ℝ => (sphereScore g i) ^ 2 / (d : ℝ)) :=
      ((sphereScore_measurable i).pow_const 2).div measurable_const
    have hpow4 : ∀ g : Fin d → ℝ,
        (sphereScore g i) ^ 4 = ((d : ℝ) * ((sphereScore g i) ^ 2 / (d : ℝ))) ^ 2 := fun g => by
      field_simp
    simp_rw [hpow4]
    rw [← integral_map hf_meas.aemeasurable (f := fun x : ℝ => ((d : ℝ) * x) ^ 2) (by fun_prop),
      part6 d hd_gt i]
    have hpdf_m : Measurable (betaPDF (1 / 2) (((d : ℝ) - 1) / 2)) :=
      (measurable_betaPDFReal _ _).ennreal_ofReal
    have hpdf_lt : ∀ᵐ x ∂volume, betaPDF (1 / 2) (((d : ℝ) - 1) / 2) x < ∞ :=
      Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul hpdf_m hpdf_lt]
    have heq : (fun x : ℝ => (betaPDF (1 / 2) (((d : ℝ) - 1) / 2) x).toReal • ((d : ℝ) * x) ^ 2) =
        fun x => ((d : ℝ) * x) ^ 2 * betaPDFReal (1 / 2) (((d : ℝ) - 1) / 2) x := by
      ext x
      rw [smul_eq_mul, mul_comm, betaPDF, ENNReal.toReal_ofReal]
      unfold betaPDFReal
      split_ifs with hx
      · have hpos := betaPDFReal_pos hx.1 hx.2 hα hβ
        rw [betaPDFReal, if_pos hx] at hpos
        exact hpos.le
      · exact le_rfl
    rw [heq]
    exact (part7 (d : ℝ) hd_gt_r).2

lemma part5 (d : ℕ) (hd : 0 < d) (i : Fin d) :
    (product d).map (fun g => g i) = normal ∧
    Real.sqrt (∫ g, (sphereScore g i - g i) ^ 2 ∂(product d)) ≤ Real.sqrt (2 / (d : ℝ)) ∧
    (∫ g, sphereScore g i ∂(product d)) = 0 ∧
    (∫ g, (sphereScore g i) ^ 2 ∂(product d)) = 1 ∧
    (∫ g, (sphereScore g i) ^ 4 ∂(product d)) = 3 * d / (d + 2) :=
  ⟨(measurePreserving_eval (fun _ : Fin d => normal) i).map_eq,
   part5_bound d hd i, part5_mean d i, part5_var d hd i, part5_fourth d hd i⟩

/-! ### Parts 8, 9, 10: Finite-sample counterexamples -/

lemma part8 (n : ℕ) (u : Fin n → ℝ) (M : ℝ) (hsum : (∑ i, u i) = 0)
    (hsq : (∑ i, (u i) ^ 2) < n * M ^ 2) :
    (∑ i : Fin n × Bool, columnA M i) = 0 ∧
    (∑ i, columnB u i) = 0 ∧
    (∑ i, columnA M i * columnB u i) = 0 ∧
    (∑ i, (columnB u i) ^ 2) < (∑ i : Fin n × Bool, (columnA M i) ^ 2) ∧
    kurt (columnB u) = kurt u := by
  have hA : (∑ i : Fin n × Bool, columnA M i) = 0 := by
    rw [Fintype.sum_prod_type]
    simp [columnA]
  have hB : (∑ i : Fin n × Bool, columnB u i) = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [columnB, Fintype.sum_bool, ← two_mul, ← Finset.mul_sum, hsum, mul_zero]
  have hAB : (∑ i : Fin n × Bool, columnA M i * columnB u i) = 0 := by
    rw [Fintype.sum_prod_type]
    simp [columnA, columnB]
  have hBsq : (∑ i : Fin n × Bool, (columnB u i) ^ 2) = 2 * ∑ j, (u j) ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [columnB, Fintype.sum_bool, ← two_mul, ← Finset.mul_sum]
  have hAsq : (∑ i : Fin n × Bool, (columnA M i) ^ 2) = 2 * (n * M ^ 2) := by
    rw [Fintype.sum_prod_type]
    simp [columnA]
    ring
  have hB4 : (∑ i : Fin n × Bool, (columnB u i) ^ 4) = 2 * ∑ j, (u j) ^ 4 := by
    rw [Fintype.sum_prod_type]
    simp only [columnB, Fintype.sum_bool, ← two_mul, ← Finset.mul_sum]
  refine ⟨hA, hB, hAB, ?_, ?_⟩
  · rw [hBsq, hAsq]
    linarith
  · simp only [kurt, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
      Nat.cast_ofNat, hB4, hBsq]
    ring

lemma part9 (k : ℕ) : (∑ i, sparse k i) = 0 ∧ kurt (sparse k) = (k + 2 : ℝ) / 2 := by
  have h1 : (∑ i : Fin (k + 2), sparse k i) = 0 := by
    simp [sparse, Fin.sum_univ_succ]
  have h2 : (∑ i : Fin (k + 2), (sparse k i) ^ 2) = 2 := by
    simp [sparse, Fin.sum_univ_succ]
    norm_num
  have h4 : (∑ i : Fin (k + 2), (sparse k i) ^ 4) = 2 := by
    simp [sparse, Fin.sum_univ_succ]
    norm_num
  refine ⟨h1, ?_⟩
  simp only [kurt, Fintype.card_fin, h4, h2, Nat.cast_add, Nat.cast_ofNat]
  ring

lemma part10 : kurt (fun b : Bool => if b then (1 : ℝ) else -1) = 1 := by
  simp [kurt]
  norm_num

end OMA.P_mo_122963

theorem OMA.solution : type_of% @OMA.S_mo_122963.main := by
  refine ⟨OMA.P_mo_122963.part1, OMA.P_mo_122963.part2, OMA.P_mo_122963.part3,
    OMA.P_mo_122963.part4, OMA.P_mo_122963.part5, OMA.P_mo_122963.part6,
    OMA.P_mo_122963.part7, OMA.P_mo_122963.part8, OMA.P_mo_122963.part9,
    OMA.P_mo_122963.part10⟩
