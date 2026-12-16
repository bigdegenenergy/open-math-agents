import OMAStatements.S_mo_388876

open OMA.S_mo_388876
open MeasureTheory Filter Topology Real Set
open scoped ContDiff BigOperators InnerProductSpace

namespace OMA.P_mo_388876

/-! ### Section 1: Basic L2, MemLp, and test-function helpers -/

lemma l2Norm_nonneg (U : Set Space) (v : Space → ℝ) : 0 ≤ l2Norm U v :=
  ENNReal.toReal_nonneg

lemma abs_apply_le_norm (x : Space) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

lemma memLp_div_const {U : Set Space} {v : Space → ℝ}
    (hv : MemLp v 2 (volume.restrict U)) (c : ℝ) :
    MemLp (fun x => v x / c) 2 (volume.restrict U) := by
  simpa [div_eq_inv_mul] using hv.const_mul c⁻¹

lemma volume_annulus_lt_top (r₁ r₂ : ℝ) : volume (annulus r₁ r₂) < ⊤ :=
  lt_of_le_of_lt
    (measure_mono (show annulus r₁ r₂ ⊆ Metric.ball (0 : Space) r₂ from
      fun x hx => by simp [Metric.mem_ball, hx.2]))
    measure_ball_lt_top

lemma exists_abs_bound_of_compact_support {φ : Space → ℝ}
    (hc : Continuous φ) (hs : HasCompactSupport φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Space, |φ y| ≤ M := by
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max M 0, le_max_right _ _, fun y => by
    have h := hM y
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)⟩

lemma l2Norm_eq_norm_toLp {U : Set Space} {v : Space → ℝ}
    (hv : MemLp v 2 (volume.restrict U)) :
    l2Norm U v = ‖hv.toLp v‖ := by
  rw [Lp.norm_def, l2Norm]
  congr 1
  exact (eLpNorm_congr_ae (MemLp.coeFn_toLp hv)).symm

lemma l2Norm_sq_eq_integral {U : Set Space} {v : Space → ℝ}
    (hv : MemLp v 2 (volume.restrict U)) :
    l2Norm U v ^ 2 = ∫ x in U, (v x) ^ 2 := by
  rw [l2Norm_eq_norm_toLp hv, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hv] with x hx
  simp [hx, sq]

lemma integrable_mul_of_memLp {U : Set Space} {v w : Space → ℝ}
    (hv : MemLp v 2 (volume.restrict U)) (hw : MemLp w 2 (volume.restrict U)) :
    Integrable (fun x => v x * w x) (volume.restrict U) := by
  have h := L2.integrable_inner (𝕜 := ℝ) (hv.toLp v) (hw.toLp w)
  refine h.congr ?_
  filter_upwards [MemLp.coeFn_toLp hv, MemLp.coeFn_toLp hw] with x hxv hxw
  simp [hxv, hxw, mul_comm]

lemma inner_toLp_eq_integral {U : Set Space} {v w : Space → ℝ}
    (hv : MemLp v 2 (volume.restrict U)) (hw : MemLp w 2 (volume.restrict U)) :
    ⟪hv.toLp v, hw.toLp w⟫_ℝ = ∫ x in U, v x * w x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hv, MemLp.coeFn_toLp hw] with x hxv hxw
  simp [hxv, hxw, mul_comm]

lemma abs_integral_mul_le_l2Norm {U : Set Space} {v w : Space → ℝ}
    (hv : MemLp v 2 (volume.restrict U)) (hw : MemLp w 2 (volume.restrict U)) :
    |∫ x in U, v x * w x| ≤ l2Norm U v * l2Norm U w := by
  rw [← inner_toLp_eq_integral hv hw, l2Norm_eq_norm_toLp hv, l2Norm_eq_norm_toLp hw]
  exact abs_real_inner_le_norm (hv.toLp v) (hw.toLp w)

lemma l2Norm_add_le {U : Set Space} {v w : Space → ℝ}
    (hv : MemLp v 2 (volume.restrict U)) (hw : MemLp w 2 (volume.restrict U)) :
    l2Norm U (fun x => v x + w x) ≤ l2Norm U v + l2Norm U w := by
  have hvw : MemLp (fun x => v x + w x) 2 (volume.restrict U) := hv.add hw
  rw [l2Norm_eq_norm_toLp hvw, l2Norm_eq_norm_toLp hv, l2Norm_eq_norm_toLp hw]
  have heq : hvw.toLp (fun x => v x + w x) = hv.toLp v + hw.toLp w := by
    simpa [Pi.add_def] using MemLp.toLp_add hv hw
  rw [heq]
  exact norm_add_le _ _

lemma l2Norm_sub_le {U : Set Space} {v w : Space → ℝ}
    (hv : MemLp v 2 (volume.restrict U)) (hw : MemLp w 2 (volume.restrict U)) :
    l2Norm U (fun x => v x - w x) ≤ l2Norm U v + l2Norm U w := by
  have hvw : MemLp (fun x => v x - w x) 2 (volume.restrict U) := hv.sub hw
  rw [l2Norm_eq_norm_toLp hvw, l2Norm_eq_norm_toLp hv, l2Norm_eq_norm_toLp hw]
  have heq : hvw.toLp (fun x => v x - w x) = hv.toLp v - hw.toLp w := by
    simpa [Pi.sub_def] using MemLp.toLp_sub hv hw
  rw [heq]
  exact norm_sub_le _ _

lemma l2Norm_neg {U : Set Space} {v : Space → ℝ}
    (hv : MemLp v 2 (volume.restrict U)) :
    l2Norm U (fun x => -v x) = l2Norm U v := by
  have hnv : MemLp (fun x => -v x) 2 (volume.restrict U) := hv.neg
  rw [l2Norm_eq_norm_toLp hnv, l2Norm_eq_norm_toLp hv]
  have heq : hnv.toLp (fun x => -v x) = -hv.toLp v := by
    simpa [Pi.neg_def] using MemLp.toLp_neg hv
  rw [heq, norm_neg]

lemma l2Norm_smul {U : Set Space} (c : ℝ) {v : Space → ℝ}
    (hv : MemLp v 2 (volume.restrict U)) :
    l2Norm U (fun x => c * v x) = |c| * l2Norm U v := by
  have hcv : MemLp (fun x => c * v x) 2 (volume.restrict U) := hv.const_mul c
  rw [l2Norm_eq_norm_toLp hcv, l2Norm_eq_norm_toLp hv]
  have heq : hcv.toLp (fun x => c * v x) = c • hv.toLp v := by
    simpa [Pi.smul_def, smul_eq_mul] using MemLp.toLp_const_smul c hv
  rw [heq, norm_smul, Real.norm_eq_abs]

lemma l2Norm_sum_le {ι : Type*} (s : Finset ι) {U : Set Space}
    {v : ι → Space → ℝ} (hv : ∀ i ∈ s, MemLp (v i) 2 (volume.restrict U)) :
    l2Norm U (fun x => ∑ i ∈ s, v i x) ≤ ∑ i ∈ s, l2Norm U (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [l2Norm]
  | @insert a s ha ih =>
    have ha' : MemLp (v a) 2 (volume.restrict U) := hv a (Finset.mem_insert_self a s)
    have hs' : ∀ i ∈ s, MemLp (v i) 2 (volume.restrict U) :=
      fun i hi => hv i (Finset.mem_insert_of_mem hi)
    have hsum : MemLp (fun x => ∑ i ∈ s, v i x) 2 (volume.restrict U) := by
      have h := memLp_finset_sum s hs'
      simpa [Finset.sum_apply] using h
    calc l2Norm U (fun x => ∑ i ∈ insert a s, v i x)
        = l2Norm U (fun x => v a x + ∑ i ∈ s, v i x) := by
          simp_rw [Finset.sum_insert ha]
      _ ≤ l2Norm U (v a) + l2Norm U (fun x => ∑ i ∈ s, v i x) := l2Norm_add_le ha' hsum
      _ ≤ l2Norm U (v a) + ∑ i ∈ s, l2Norm U (v i) := by linarith [ih hs']
      _ = ∑ i ∈ insert a s, l2Norm U (v i) := by rw [Finset.sum_insert ha]

lemma memLp_mul_bounded {U : Set Space} (hU : MeasurableSet U) {h v : Space → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hh_meas : AEStronglyMeasurable h (volume.restrict U))
    (hh_bdd : ∀ x ∈ U, |h x| ≤ M) (hv : MemLp v 2 (volume.restrict U)) :
    MemLp (fun x => h x * v x) 2 (volume.restrict U) ∧
      l2Norm U (fun x => h x * v x) ≤ M * l2Norm U v := by
  have hbound : ∀ᵐ x ∂(volume.restrict U), ‖h x * v x‖ ≤ M * ‖v x‖ := by
    filter_upwards [ae_restrict_mem hU] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hh_bdd x hx) (abs_nonneg _)
  have hmem : MemLp (fun x => h x * v x) 2 (volume.restrict U) :=
    hv.of_le_mul (hh_meas.mul hv.aestronglyMeasurable) hbound
  refine ⟨hmem, ?_⟩
  have hle : eLpNorm (fun x => h x * v x) 2 (volume.restrict U) ≤
      eLpNorm (fun x => M * v x) 2 (volume.restrict U) := by
    refine eLpNorm_mono_ae ?_
    filter_upwards [hbound] with x hx
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM] using hx
  have hfin : eLpNorm (fun x => M * v x) 2 (volume.restrict U) ≠ ⊤ :=
    (hv.const_mul M).eLpNorm_lt_top.ne
  have htr := ENNReal.toReal_mono hfin hle
  rw [← l2Norm, ← l2Norm, l2Norm_smul M hv, abs_of_nonneg hM] at htr
  exact htr

lemma isOpen_annulus (r₁ r₂ : ℝ) : IsOpen (annulus r₁ r₂) := by
  have h1 : IsOpen {x : Space | r₁ < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have h2 : IsOpen {x : Space | ‖x‖ < r₂} := isOpen_lt continuous_norm continuous_const
  exact h1.inter h2

lemma measurableSet_annulus (r₁ r₂ : ℝ) : MeasurableSet (annulus r₁ r₂) :=
  (isOpen_annulus r₁ r₂).measurableSet

lemma tf_memLp {U : Set Space} {φ : Space → ℝ} (hφ : IsTestFunction U φ) :
    MemLp φ 2 (volume.restrict U) :=
  (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).restrict U

lemma tf_zero (U : Set Space) : IsTestFunction U (fun _ => 0) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩

lemma tf_add {U : Set Space} {φ ψ : Space → ℝ}
    (hφ : IsTestFunction U φ) (hψ : IsTestFunction U ψ) :
    IsTestFunction U (fun x => φ x + ψ x) :=
  ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1,
    (tsupport_add (f := φ) (g := ψ)).trans (union_subset hφ.2.2 hψ.2.2)⟩

lemma tf_sub {U : Set Space} {φ ψ : Space → ℝ}
    (hφ : IsTestFunction U φ) (hψ : IsTestFunction U ψ) :
    IsTestFunction U (fun x => φ x - ψ x) :=
  ⟨hφ.1.sub hψ.1, hφ.2.1.sub hψ.2.1,
    (tsupport_sub (f := φ) (g := ψ)).trans (union_subset hφ.2.2 hψ.2.2)⟩

lemma tf_smul {U : Set Space} (c : ℝ) {φ : Space → ℝ}
    (hφ : IsTestFunction U φ) :
    IsTestFunction U (fun x => c * φ x) :=
  ⟨contDiff_const.mul hφ.1, hφ.2.1.mul_left,
    (tsupport_mul_subset_right (f := fun _ => c) (g := φ)).trans hφ.2.2⟩

lemma tf_mul_contDiff {U : Set Space} {h φ : Space → ℝ}
    (hh : ContDiff ℝ ∞ h) (hφ : IsTestFunction U φ) :
    IsTestFunction U (fun x => h x * φ x) :=
  ⟨hh.mul hφ.1, hφ.2.1.mul_left,
    (tsupport_mul_subset_right (f := h) (g := φ)).trans hφ.2.2⟩

lemma tf_div_norm_sq {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) {φ : Space → ℝ}
    (hφ : IsTestFunction (annulus r₁ r₂) φ) :
    IsTestFunction (annulus r₁ r₂) (fun x => φ x / ‖x‖ ^ 2) := by
  have hcd : ContDiff ℝ ∞ (fun x : Space => φ x / ‖x‖ ^ 2) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hxU : x ∈ annulus r₁ r₂ := hφ.2.2 hx
      have hnorm : ‖x‖ ^ 2 ≠ 0 := by
        have hpos : 0 < ‖x‖ := lt_trans hr₁ hxU.1
        positivity
      have hsq : ContDiff ℝ ∞ (fun y : Space => ‖y‖ ^ 2) := by
        have : (fun y : Space => ‖y‖ ^ 2) = fun y => ⟪y, y⟫_ℝ := by
          ext y; exact (real_inner_self_eq_norm_sq y).symm
        rw [this]
        exact contDiff_id.inner ℝ contDiff_id
      exact (hφ.1.contDiffAt).div hsq.contDiffAt hnorm
    · have hzero : (fun y : Space => φ y / ‖y‖ ^ 2) =ᶠ[𝓝 x] 0 := by
        have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
        filter_upwards [hopen.mem_nhds hx] with y hy
        have hfy : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [hfy]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  refine ⟨hcd, ?_, ?_⟩
  · have : (fun x : Space => φ x / ‖x‖ ^ 2) = fun x => (‖x‖ ^ 2)⁻¹ * φ x := by
      ext x; ring
    rw [this]
    exact hφ.2.1.mul_left
  · have : (fun x : Space => φ x / ‖x‖ ^ 2) = fun x => (‖x‖ ^ 2)⁻¹ * φ x := by
      ext x; ring
    rw [this]
    exact (tsupport_mul_subset_right (f := fun x : Space => (‖x‖ ^ 2)⁻¹) (g := φ)).trans hφ.2.2

lemma tf_partialDerivative {U : Set Space} (i : Fin 3) {φ : Space → ℝ}
    (hφ : IsTestFunction U φ) :
    IsTestFunction U (partialDerivative i φ) := by
  have hcd : ContDiff ℝ ∞ (partialDerivative i φ) := by
    have h1 : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.1.fderiv_right (by simp)
    exact h1.clm_apply contDiff_const
  have hsub : tsupport (partialDerivative i φ) ⊆ tsupport φ :=
    tsupport_fderiv_apply_subset ℝ (f := φ) (EuclideanSpace.basisFun (Fin 3) ℝ i)
  exact ⟨hcd, hφ.2.1.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hφ.2.2⟩

lemma partialDerivative_add {φ ψ : Space → ℝ} (i : Fin 3) (x : Space)
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    partialDerivative i (fun y => φ y + ψ y) x =
      partialDerivative i φ x + partialDerivative i ψ x := by
  simp only [partialDerivative]
  rw [fderiv_fun_add hφ hψ]
  rfl

lemma partialDerivative_sub {φ ψ : Space → ℝ} (i : Fin 3) (x : Space)
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    partialDerivative i (fun y => φ y - ψ y) x =
      partialDerivative i φ x - partialDerivative i ψ x := by
  simp only [partialDerivative]
  rw [fderiv_fun_sub hφ hψ]
  rfl

lemma partialDerivative_const_mul (c : ℝ) {φ : Space → ℝ} (i : Fin 3) (x : Space)
    (hφ : DifferentiableAt ℝ φ x) :
    partialDerivative i (fun y => c * φ y) x = c * partialDerivative i φ x := by
  simp only [partialDerivative]
  rw [fderiv_const_mul hφ]
  rfl

lemma partialDerivative_mul {h φ : Space → ℝ} (i : Fin 3) (x : Space)
    (hh : DifferentiableAt ℝ h x) (hφ : DifferentiableAt ℝ φ x) :
    partialDerivative i (fun y => h y * φ y) x =
      partialDerivative i h x * φ x + h x * partialDerivative i φ x := by
  simp only [partialDerivative]
  rw [fderiv_fun_mul hh hφ]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma differentiableAt_coord (m : Fin 3) (x : Space) :
    DifferentiableAt ℝ (fun y : Space => y m) x :=
  (EuclideanSpace.proj m : Space →L[ℝ] ℝ).differentiableAt

lemma partialDerivative_coord (i j : Fin 3) (x : Space) :
    partialDerivative i (fun y : Space => y j) x = if i = j then 1 else 0 := by
  simp only [partialDerivative]
  have hproj : (fun y : Space => y j) = (EuclideanSpace.proj j : Space →L[ℝ] ℝ) := rfl
  rw [hproj, ContinuousLinearMap.fderiv]
  simp [EuclideanSpace.basisFun_apply, eq_comm]

lemma partialDerivative_norm_sq (i : Fin 3) (x : Space) :
    partialDerivative i (fun y : Space => ‖y‖ ^ 2) x = 2 * x i := by
  have hsq : (fun y : Space => ‖y‖ ^ 2) = fun y => ∑ m : Fin 3, y m * y m := by
    ext y
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq]
  rw [hsq]
  simp only [partialDerivative]
  have hd : ∀ m : Fin 3, DifferentiableAt ℝ (fun y : Space => y m * y m) x := fun m =>
    (differentiableAt_coord m x).fun_mul (differentiableAt_coord m x)
  rw [fderiv_fun_sum (fun m _ => hd m)]
  simp only [ContinuousLinearMap.sum_apply]
  have hterm : ∀ m : Fin 3,
      fderiv ℝ (fun y : Space => y m * y m) x (EuclideanSpace.basisFun (Fin 3) ℝ i) =
        if i = m then 2 * x m else 0 := by
    intro m
    have h1 := partialDerivative_mul i x (differentiableAt_coord m x) (differentiableAt_coord m x)
    rw [partialDerivative_coord] at h1
    change partialDerivative i (fun y : Space => y m * y m) x = _
    rw [h1]
    split_ifs <;> ring
  simp_rw [hterm]
  simp

lemma partialDerivative_comm {U : Set Space} {φ : Space → ℝ}
    (hφ : IsTestFunction U φ) (i j : Fin 3) (x : Space) :
    partialDerivative i (partialDerivative j φ) x =
      partialDerivative j (partialDerivative i φ) x := by
  have h2c : ContDiffAt ℝ 2 φ x := by
    have h := (contDiff_infty.mp hφ.1 2).contDiffAt (x := x)
    exact_mod_cast h
  have hsymm : IsSymmSndFDerivAt ℝ φ x := h2c.isSymmSndFDerivAt (by simp)
  have h1 : ∀ a b : Fin 3,
      partialDerivative a (partialDerivative b φ) x =
        fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b) := by
    intro a b
    have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      ((hφ.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
    have hcomp : HasFDerivAt (fun y => fderiv ℝ φ y (EuclideanSpace.basisFun (Fin 3) ℝ b))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ b)).comp
          (fderiv ℝ (fderiv ℝ φ) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ b)).hasFDerivAt.comp x
        hdiff.hasFDerivAt
    show fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.basisFun (Fin 3) ℝ b)) x
      (EuclideanSpace.basisFun (Fin 3) ℝ a) = _
    rw [hcomp.fderiv]
    rfl
  rw [h1 i j, h1 j i]
  exact hsymm.eq _ _

lemma weak_grad_symm {U : Set Space} {u : Space → ℝ} {g : Fin 3 → Space → ℝ}
    (hg : ∀ i, HasWeakPartial U u (g i) i) (i j : Fin 3) {φ : Space → ℝ}
    (hφ : IsTestFunction U φ) :
    (∫ x in U, g i x * partialDerivative j φ x) =
      ∫ x in U, g j x * partialDerivative i φ x := by
  have h1 := hg i (partialDerivative j φ) (tf_partialDerivative j hφ)
  have h2 := hg j (partialDerivative i φ) (tf_partialDerivative i hφ)
  have hcomm : (fun x => u x * partialDerivative i (partialDerivative j φ) x) =
      fun x => u x * partialDerivative j (partialDerivative i φ) x := by
    ext x; rw [partialDerivative_comm hφ i j x]
  linarith [h1, h2, congrArg (fun F => ∫ x in U, F x) hcomm]

/-! ### Section 2: Poincare inequality and H1 energy estimate -/

lemma poincare_test {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) {φ : Space → ℝ}
    (hφ : IsTestFunction (annulus r₁ r₂) φ) :
    l2Norm (annulus r₁ r₂) φ ≤ 2 * r₂ * l2Norm (annulus r₁ r₂) (partialDerivative 0 φ) := by
  set U := annulus r₁ r₂
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  have hU : MeasurableSet U := measurableSet_annulus r₁ r₂
  have hdφ : IsTestFunction U (partialDerivative 0 φ) := tf_partialDerivative 0 hφ
  have hc0 : ContDiff ℝ ∞ (fun x : Space => x 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).contDiff
  have hxφ : IsTestFunction U (fun x => x 0 * φ x) := tf_mul_contDiff hc0 hφ
  have hI : ∀ {a b : Space → ℝ}, IsTestFunction U a → IsTestFunction U b →
      Integrable (fun x => a x * b x) volume := fun ha hb =>
    (ha.1.continuous.mul hb.1.continuous).integrable_of_hasCompactSupport hb.2.1.mul_left
  have hset : ∀ {a b : Space → ℝ}, IsTestFunction U b →
      (∫ x in U, a x * b x) = ∫ x, a x * b x := fun {a b} hb =>
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hb.2.2 h)), mul_zero])
  have hibp : (∫ x, (x 0 * φ x) * partialDerivative 0 φ x) =
      -(∫ x, partialDerivative 0 (fun y => y 0 * φ y) x * φ x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (hI (tf_partialDerivative 0 hxφ) hφ) (hI hxφ hdφ) (hI hxφ hφ)
      (fun x _ => hxφ.1.differentiable (by simp) x) (fun x _ => hφ.1.differentiable (by simp) x)
  have hpt : ∀ x, partialDerivative 0 (fun y => y 0 * φ y) x * φ x =
      φ x * φ x + (x 0 * φ x) * partialDerivative 0 φ x := by
    intro x
    rw [partialDerivative_mul 0 x (differentiableAt_coord 0 x) (hφ.1.differentiable (by simp) x),
      partialDerivative_coord]
    simp only [if_true]
    ring
  have hibp2 : (∫ x, (x 0 * φ x) * partialDerivative 0 φ x) =
      -((∫ x, φ x * φ x) + ∫ x, (x 0 * φ x) * partialDerivative 0 φ x) := by
    rw [← integral_add (hI hφ hφ) (hI hxφ hdφ)]
    rw [hibp]
    congr 1
    exact integral_congr_ae (Eventually.of_forall hpt)
  have hN : l2Norm U φ ^ 2 = ∫ x, φ x * φ x := by
    rw [l2Norm_sq_eq_integral (tf_memLp hφ), ← hset (a := φ) hφ]
    simp only [sq]
  have hDn := l2Norm_nonneg U (partialDerivative 0 φ)
  have hA : |∫ x, (x 0 * φ x) * partialDerivative 0 φ x| ≤
      r₂ * l2Norm U φ * l2Norm U (partialDerivative 0 φ) := by
    rw [← hset (a := fun x => x 0 * φ x) hdφ]
    have hb := memLp_mul_bounded hU hr₂.le hc0.continuous.aestronglyMeasurable
      (fun x hx => (abs_apply_le_norm x 0).trans hx.2.le) (tf_memLp hφ)
    exact (abs_integral_mul_le_l2Norm hb.1 (tf_memLp hdφ)).trans
      (mul_le_mul_of_nonneg_right hb.2 hDn)
  have hkey : l2Norm U φ ^ 2 ≤ 2 * r₂ * l2Norm U (partialDerivative 0 φ) * l2Norm U φ := by
    have h := abs_le.mp hA
    rw [hN]
    linarith [hibp2, h.1, h.2]
  by_contra hcon
  push_neg at hcon
  have hNpos : 0 < l2Norm U φ := lt_of_le_of_lt (mul_nonneg (by linarith) hDn) hcon
  nlinarith [mul_pos (sub_pos.mpr hcon) hNpos]

lemma tendsto_l2Norm_of_h1NormSq {U : Set Space} {u : Space → ℝ} {g : Fin 3 → Space → ℝ}
    {φ : ℕ → Space → ℝ}
    (hu : MemLp u 2 (volume.restrict U))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict U))
    (hφ : ∀ n, IsTestFunction U (φ n))
    (htend : Tendsto (fun n => h1NormSq U (fun x => u x - φ n x)
      (fun i x => g i x - partialDerivative i (φ n) x)) atTop (nhds 0)) :
    Tendsto (fun n => l2Norm U (fun x => u x - φ n x)) atTop (nhds 0) ∧
    ∀ i, Tendsto (fun n => l2Norm U (fun x => g i x - partialDerivative i (φ n) x))
      atTop (nhds 0) := by
  have h_sq_zero : ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) →
      (∀ n, a n ^ 2 ≤ h1NormSq U (fun x => u x - φ n x)
        (fun i x => g i x - partialDerivative i (φ n) x)) →
      Tendsto a atTop (nhds 0) := by
    intro a ha hle
    have ha2 : Tendsto (fun n => a n ^ 2) atTop (nhds 0) :=
      squeeze_zero (fun n => sq_nonneg (a n)) hle htend
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp ha2
    simp only [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr (fun n => Real.sqrt_sq (ha n))
  refine ⟨h_sq_zero _ (fun n => l2Norm_nonneg _ _) (fun n => ?_), fun i =>
    h_sq_zero _ (fun n => l2Norm_nonneg _ _) (fun n => ?_)⟩
  · unfold h1NormSq
    have hsum : 0 ≤ ∑ i : Fin 3, l2Norm U (fun x => g i x - partialDerivative i (φ n) x) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  · unfold h1NormSq
    have h1 : 0 ≤ l2Norm U (fun x => u x - φ n x) ^ 2 := sq_nonneg _
    have h2 : l2Norm U (fun x => g i x - partialDerivative i (φ n) x) ^ 2 ≤
        ∑ j : Fin 3, l2Norm U (fun x => g j x - partialDerivative j (φ n) x) ^ 2 :=
      Finset.single_le_sum
        (f := fun j : Fin 3 => l2Norm U (fun x => g j x - partialDerivative j (φ n) x) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    linarith

lemma poincare_H10 {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {u : Space → ℝ} {g : Fin 3 → Space → ℝ}
    (hH10 : InH10 (annulus r₁ r₂) u g) :
    l2Norm (annulus r₁ r₂) u ≤ 2 * r₂ * l2Norm (annulus r₁ r₂) (g 0) := by
  set U := annulus r₁ r₂
  rcases hH10 with ⟨hu, hg, φ, hφ, htend⟩
  have ⟨htu, htg⟩ := tendsto_l2Norm_of_h1NormSq hu (fun i => (hg i).1) hφ htend
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  have hle : ∀ n, l2Norm U u - 2 * r₂ * l2Norm U (g 0) ≤
      l2Norm U (fun x => u x - φ n x) +
        2 * r₂ * l2Norm U (fun x => g 0 x - partialDerivative 0 (φ n) x) := by
    intro n
    have h1 : l2Norm U u ≤ l2Norm U (fun x => u x - φ n x) + l2Norm U (φ n) := by
      have : u = fun x => (u x - φ n x) + φ n x := by ext x; ring
      conv_lhs => rw [this]
      exact l2Norm_add_le (hu.sub (tf_memLp (hφ n))) (tf_memLp (hφ n))
    have h2 : l2Norm U (partialDerivative 0 (φ n)) ≤
        l2Norm U (fun x => g 0 x - partialDerivative 0 (φ n) x) + l2Norm U (g 0) := by
      have : partialDerivative 0 (φ n) =
          fun x => g 0 x - (g 0 x - partialDerivative 0 (φ n) x) := by ext x; ring
      conv_lhs => rw [this]
      have := l2Norm_sub_le (w := fun x => g 0 x - partialDerivative 0 (φ n) x) (hg 0).1
        ((hg 0).1.sub (tf_memLp (tf_partialDerivative 0 (hφ n))))
      linarith
    have hp := poincare_test hr₁ hr (hφ n)
    nlinarith
  have hlim : Tendsto (fun n => l2Norm U (fun x => u x - φ n x) +
      2 * r₂ * l2Norm U (fun x => g 0 x - partialDerivative 0 (φ n) x)) atTop (nhds 0) := by
    simpa using htu.add ((htg 0).const_mul (2 * r₂))
  have hnonpos : l2Norm U u - 2 * r₂ * l2Norm U (g 0) ≤ 0 :=
    ge_of_tendsto hlim (Eventually.of_forall hle)
  linarith

lemma h1_energy_bound {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {u f : Space → ℝ} {g : Fin 3 → Space → ℝ}
    (hH10 : InH10 (annulus r₁ r₂) u g)
    (hf : MemLp f 2 (volume.restrict (annulus r₁ r₂)))
    (hsol : IsWeakPoissonSolution (annulus r₁ r₂) g f) :
    (∑ i : Fin 3, l2Norm (annulus r₁ r₂) (g i) ^ 2) ≤
      (2 * r₂) ^ 2 * l2Norm (annulus r₁ r₂) f ^ 2 ∧
    l2Norm (annulus r₁ r₂) u ≤ 4 * r₂ ^ 2 * l2Norm (annulus r₁ r₂) f ∧
    ∀ i, l2Norm (annulus r₁ r₂) (g i) ≤ 2 * r₂ * l2Norm (annulus r₁ r₂) f := by
  set U := annulus r₁ r₂
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  have hpoinc := poincare_H10 hr₁ hr hH10
  rcases hH10 with ⟨hu, hg, φ, hφ, htend⟩
  have ⟨htu, htg⟩ := tendsto_l2Norm_of_h1NormSq hu (fun i => (hg i).1) hφ htend
  have hgrad_sq : (∑ i : Fin 3, l2Norm U (g i) ^ 2) = -(∫ x in U, f x * u x) := by
    have hL : Tendsto (fun n => ∫ x in U, ∑ i : Fin 3, g i x * partialDerivative i (φ n) x)
        atTop (nhds (∑ i : Fin 3, l2Norm U (g i) ^ 2)) := by
      have hterm : ∀ i : Fin 3,
          Tendsto (fun n => ∫ x in U, g i x * partialDerivative i (φ n) x)
            atTop (nhds (l2Norm U (g i) ^ 2)) := by
        intro i
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hzero : Tendsto (fun n => l2Norm U (g i) *
            l2Norm U (fun x => g i x - partialDerivative i (φ n) x)) atTop (nhds 0) := by
          simpa using (htg i).const_mul (l2Norm U (g i))
        rcases (Metric.tendsto_atTop.mp hzero) ε hε with ⟨N, hN⟩
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq, l2Norm_sq_eq_integral (hg i).1]
        have hdiff : (∫ x in U, g i x * partialDerivative i (φ n) x) -
            (∫ x in U, (g i x) ^ 2) =
            -(∫ x in U, g i x * (g i x - partialDerivative i (φ n) x)) := by
          rw [← integral_sub (integrable_mul_of_memLp (hg i).1 (tf_memLp (tf_partialDerivative i (hφ n))))
            (by simpa [sq] using integrable_mul_of_memLp (hg i).1 (hg i).1), ← integral_neg]
          congr 1; ext x; ring
        rw [hdiff, abs_neg]
        have hcs := abs_integral_mul_le_l2Norm (hg i).1
          ((hg i).1.sub (tf_memLp (tf_partialDerivative i (hφ n))))
        have hlt := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (l2Norm_nonneg _ _) (l2Norm_nonneg _ _))] at hlt
        exact lt_of_le_of_lt hcs hlt
      have hsum := tendsto_finset_sum Finset.univ (fun i _ => hterm i)
      refine hsum.congr (fun n => ?_)
      exact (integral_finset_sum Finset.univ (fun i _ =>
        integrable_mul_of_memLp (hg i).1 (tf_memLp (tf_partialDerivative i (hφ n))))).symm
    have hR : Tendsto (fun n => -(∫ x in U, f x * φ n x))
        atTop (nhds (-(∫ x in U, f x * u x))) := by
      apply Tendsto.neg
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hzero : Tendsto (fun n => l2Norm U f *
          l2Norm U (fun x => u x - φ n x)) atTop (nhds 0) := by
        simpa using htu.const_mul (l2Norm U f)
      rcases (Metric.tendsto_atTop.mp hzero) ε hε with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hdiff : (∫ x in U, f x * φ n x) - (∫ x in U, f x * u x) =
          -(∫ x in U, f x * (u x - φ n x)) := by
        rw [← integral_sub (integrable_mul_of_memLp hf (tf_memLp (hφ n)))
          (integrable_mul_of_memLp hf hu), ← integral_neg]
        congr 1; ext x; ring
      rw [hdiff, abs_neg]
      have hcs := abs_integral_mul_le_l2Norm hf (hu.sub (tf_memLp (hφ n)))
      have hlt := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (l2Norm_nonneg _ _) (l2Norm_nonneg _ _))] at hlt
      exact lt_of_le_of_lt hcs hlt
    have heq : (fun n => ∫ x in U, ∑ i : Fin 3, g i x * partialDerivative i (φ n) x) =
        fun n => -(∫ x in U, f x * φ n x) := funext (fun n => hsol (φ n) (hφ n))
    rw [heq] at hL
    exact tendsto_nhds_unique hL hR
  have hS : ∑ i : Fin 3, l2Norm U (g i) ^ 2 ≤
      l2Norm U f * (2 * r₂ * Real.sqrt (∑ i : Fin 3, l2Norm U (g i) ^ 2)) := by
    have h1 : -(∫ x in U, f x * u x) ≤ l2Norm U f * l2Norm U u :=
      (neg_le_abs _).trans (abs_integral_mul_le_l2Norm hf hu)
    have h2 : l2Norm U (g 0) ≤ Real.sqrt (∑ i : Fin 3, l2Norm U (g i) ^ 2) := by
      rw [← Real.sqrt_sq (l2Norm_nonneg U (g 0))]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j : Fin 3 => l2Norm U (g j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 3)))
    calc ∑ i : Fin 3, l2Norm U (g i) ^ 2
        = -(∫ x in U, f x * u x) := hgrad_sq
      _ ≤ l2Norm U f * l2Norm U u := h1
      _ ≤ l2Norm U f * (2 * r₂ * l2Norm U (g 0)) :=
          mul_le_mul_of_nonneg_left hpoinc (l2Norm_nonneg _ _)
      _ ≤ l2Norm U f * (2 * r₂ * Real.sqrt (∑ i : Fin 3, l2Norm U (g i) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by linarith)) (l2Norm_nonneg _ _)
  have hSnn : 0 ≤ ∑ i : Fin 3, l2Norm U (g i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsqrt_le : Real.sqrt (∑ i : Fin 3, l2Norm U (g i) ^ 2) ≤ 2 * r₂ * l2Norm U f := by
    by_cases h0 : Real.sqrt (∑ i : Fin 3, l2Norm U (g i) ^ 2) = 0
    · rw [h0]; exact mul_nonneg (by linarith) (l2Norm_nonneg _ _)
    · have hpos : 0 < Real.sqrt (∑ i : Fin 3, l2Norm U (g i) ^ 2) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have hsq : Real.sqrt (∑ i : Fin 3, l2Norm U (g i) ^ 2) *
          Real.sqrt (∑ i : Fin 3, l2Norm U (g i) ^ 2) ≤
          (2 * r₂ * l2Norm U f) * Real.sqrt (∑ i : Fin 3, l2Norm U (g i) ^ 2) := by
        rw [Real.mul_self_sqrt hSnn]; linarith
      exact le_of_mul_le_mul_right hsq hpos
  have hmain : ∑ i : Fin 3, l2Norm U (g i) ^ 2 ≤ (2 * r₂) ^ 2 * l2Norm U f ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt hSnn, mul_pow] at this
    exact this
  have hgi : ∀ i, l2Norm U (g i) ≤ 2 * r₂ * l2Norm U f := by
    intro i
    have hle : l2Norm U (g i) ^ 2 ≤ (2 * r₂ * l2Norm U f) ^ 2 := by
      calc l2Norm U (g i) ^ 2
          ≤ ∑ j : Fin 3, l2Norm U (g j) ^ 2 :=
            Finset.single_le_sum (f := fun j : Fin 3 => l2Norm U (g j) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        _ ≤ (2 * r₂) ^ 2 * l2Norm U f ^ 2 := hmain
        _ = (2 * r₂ * l2Norm U f) ^ 2 := (mul_pow _ _ 2).symm
    exact (sq_le_sq₀ (l2Norm_nonneg _ _) (mul_nonneg (by linarith) (l2Norm_nonneg _ _))).mp hle
  refine ⟨hmain, ?_, hgi⟩
  calc l2Norm U u ≤ 2 * r₂ * l2Norm U (g 0) := hpoinc
    _ ≤ 2 * r₂ * (2 * r₂ * l2Norm U f) := mul_le_mul_of_nonneg_left (hgi 0) (by linarith)
    _ = 4 * r₂ ^ 2 * l2Norm U f := by ring

/-! ### Section 3: Coordinate rotations and rotational difference quotients -/

noncomputable def rotFun (k : Fin 3) (t : ℝ) (x : Space) : Space :=
  match k with
  | ⟨0, _⟩ => WithLp.toLp 2 ![x 0, cos t * x 1 - sin t * x 2, sin t * x 1 + cos t * x 2]
  | ⟨1, _⟩ => WithLp.toLp 2 ![cos t * x 0 + sin t * x 2, x 1, -sin t * x 0 + cos t * x 2]
  | ⟨2, _⟩ => WithLp.toLp 2 ![cos t * x 0 - sin t * x 1, sin t * x 0 + cos t * x 1, x 2]

noncomputable def skewVec (k : Fin 3) (x : Space) : Space :=
  match k with
  | ⟨0, _⟩ => WithLp.toLp 2 ![0, -x 2, x 1]
  | ⟨1, _⟩ => WithLp.toLp 2 ![x 2, 0, -x 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![-x 1, x 0, 0]

lemma rotFun_norm_sq (k : Fin 3) (t : ℝ) (x : Space) :
    ‖rotFun k t x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := Real.sin_sq_add_cos_sq t
  fin_cases k
  · simp [rotFun, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    linear_combination (x 1 ^ 2 + x 2 ^ 2) * h
  · simp [rotFun, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    linear_combination (x 0 ^ 2 + x 2 ^ 2) * h
  · simp [rotFun, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * h

lemma rotFun_norm (k : Fin 3) (t : ℝ) (x : Space) : ‖rotFun k t x‖ = ‖x‖ := by
  have h := rotFun_norm_sq k t x
  nlinarith [norm_nonneg (rotFun k t x), norm_nonneg x]

lemma rotFun_add_angle (k : Fin 3) (s t : ℝ) (x : Space) :
    rotFun k s (rotFun k t x) = rotFun k (s + t) x := by
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [rotFun, Real.cos_add, Real.sin_add] <;> ring

lemma rotFun_zero (k : Fin 3) (x : Space) : rotFun k 0 x = x := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [rotFun]

noncomputable def rotMap (k : Fin 3) (t : ℝ) : Space ≃ₗᵢ[ℝ] Space where
  toFun := rotFun k t
  map_add' x y := by fin_cases k <;> ext i <;> fin_cases i <;> simp [rotFun] <;> ring
  map_smul' c x := by fin_cases k <;> ext i <;> fin_cases i <;> simp [rotFun] <;> ring
  invFun := rotFun k (-t)
  left_inv x := by rw [rotFun_add_angle, neg_add_cancel, rotFun_zero]
  right_inv x := by rw [rotFun_add_angle, add_neg_cancel, rotFun_zero]
  norm_map' x := rotFun_norm k t x

lemma rotMap_apply (k : Fin 3) (t : ℝ) (x : Space) : rotMap k t x = rotFun k t x := rfl

lemma rotMap_symm (k : Fin 3) (t : ℝ) : (rotMap k t).symm = rotMap k (-t) := by
  ext x : 1
  apply (rotMap k t).injective
  rw [LinearIsometryEquiv.apply_symm_apply, rotMap_apply, rotMap_apply, rotFun_add_angle,
    add_neg_cancel, rotFun_zero]

lemma rotMap_mem_annulus {r₁ r₂ : ℝ} (k : Fin 3) (t : ℝ) (x : Space) :
    rotMap k t x ∈ annulus r₁ r₂ ↔ x ∈ annulus r₁ r₂ := by
  simp [annulus, rotMap_apply, rotFun_norm]

lemma rotMap_measurePreserving_restrict (r₁ r₂ : ℝ) (k : Fin 3) (t : ℝ) :
    MeasurePreserving (rotMap k t) (volume.restrict (annulus r₁ r₂))
      (volume.restrict (annulus r₁ r₂)) := by
  have hmp := (rotMap k t).measurePreserving
  have hpre : (rotMap k t) ⁻¹' annulus r₁ r₂ = annulus r₁ r₂ := by
    ext x; exact rotMap_mem_annulus k t x
  have h := hmp.restrict_preimage (measurableSet_annulus r₁ r₂)
  rwa [hpre] at h

lemma integral_comp_rotMap (r₁ r₂ : ℝ) (k : Fin 3) (t : ℝ) (F : Space → ℝ) :
    (∫ x in annulus r₁ r₂, F (rotMap k t x)) = ∫ y in annulus r₁ r₂, F y :=
  (rotMap_measurePreserving_restrict r₁ r₂ k t).integral_comp'
    (f := (rotMap k t).toHomeomorph.toMeasurableEquiv) F

lemma rotMap_isTestFunction {r₁ r₂ : ℝ} (k : Fin 3) (t : ℝ) {φ : Space → ℝ}
    (hφ : IsTestFunction (annulus r₁ r₂) φ) :
    IsTestFunction (annulus r₁ r₂) (fun x => φ (rotMap k t x)) := by
  refine ⟨hφ.1.comp (rotMap k t).toContinuousLinearEquiv.contDiff, ?_, ?_⟩
  · exact hφ.2.1.comp_homeomorph (rotMap k t).toHomeomorph
  · intro x hx
    have hpre : tsupport (fun y => φ (rotMap k t y)) = (rotMap k t) ⁻¹' tsupport φ :=
      tsupport_comp_eq_preimage φ (rotMap k t).toHomeomorph
    rw [hpre] at hx
    exact (rotMap_mem_annulus k t x).mp (hφ.2.2 hx)

lemma hasDerivAt_cs_sub (a b t : ℝ) :
    HasDerivAt (fun s => cos s * a - sin s * b) (-sin t * a - cos t * b) t :=
  ((Real.hasDerivAt_cos t).mul_const a).sub ((Real.hasDerivAt_sin t).mul_const b)

lemma hasDerivAt_sc_add (a b t : ℝ) :
    HasDerivAt (fun s => sin s * a + cos s * b) (cos t * a + -sin t * b) t :=
  ((Real.hasDerivAt_sin t).mul_const a).add ((Real.hasDerivAt_cos t).mul_const b)

lemma hasDerivAt_cs_add (a b t : ℝ) :
    HasDerivAt (fun s => cos s * a + sin s * b) (-sin t * a + cos t * b) t :=
  ((Real.hasDerivAt_cos t).mul_const a).add ((Real.hasDerivAt_sin t).mul_const b)

lemma hasDerivAt_nsc_add (a b t : ℝ) :
    HasDerivAt (fun s => -sin s * a + cos s * b) (-cos t * a + -sin t * b) t :=
  ((Real.hasDerivAt_sin t).neg.mul_const a).add ((Real.hasDerivAt_cos t).mul_const b)

lemma rotMap_hasDerivAt (k : Fin 3) (t : ℝ) (x : Space) :
    HasDerivAt (fun s => rotMap k s x) (skewVec k (rotMap k t x)) t := by
  have hpi : HasDerivAt (fun s => (fun i => (rotMap k s x) i))
      (fun i => (skewVec k (rotMap k t x)) i) t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases k <;> fin_cases i
    · show HasDerivAt (fun _ : ℝ => x 0) _ t
      exact (hasDerivAt_const t (x 0)).congr_deriv (by simp [rotMap_apply, rotFun, skewVec])
    · show HasDerivAt (fun s : ℝ => cos s * x 1 - sin s * x 2) _ t
      exact (hasDerivAt_cs_sub (x 1) (x 2) t).congr_deriv
        (by simp [rotMap_apply, rotFun, skewVec] <;> ring)
    · show HasDerivAt (fun s : ℝ => sin s * x 1 + cos s * x 2) _ t
      exact (hasDerivAt_sc_add (x 1) (x 2) t).congr_deriv
        (by simp [rotMap_apply, rotFun, skewVec] <;> ring)
    · show HasDerivAt (fun s : ℝ => cos s * x 0 + sin s * x 2) _ t
      exact (hasDerivAt_cs_add (x 0) (x 2) t).congr_deriv
        (by simp [rotMap_apply, rotFun, skewVec] <;> ring)
    · show HasDerivAt (fun _ : ℝ => x 1) _ t
      exact (hasDerivAt_const t (x 1)).congr_deriv (by simp [rotMap_apply, rotFun, skewVec])
    · show HasDerivAt (fun s : ℝ => -sin s * x 0 + cos s * x 2) _ t
      exact (hasDerivAt_nsc_add (x 0) (x 2) t).congr_deriv
        (by simp [rotMap_apply, rotFun, skewVec] <;> ring)
    · show HasDerivAt (fun s : ℝ => cos s * x 0 - sin s * x 1) _ t
      exact (hasDerivAt_cs_sub (x 0) (x 1) t).congr_deriv
        (by simp [rotMap_apply, rotFun, skewVec] <;> ring)
    · show HasDerivAt (fun s : ℝ => sin s * x 0 + cos s * x 1) _ t
      exact (hasDerivAt_sc_add (x 0) (x 1) t).congr_deriv
        (by simp [rotMap_apply, rotFun, skewVec] <;> ring)
    · show HasDerivAt (fun _ : ℝ => x 2) _ t
      exact (hasDerivAt_const t (x 2)).congr_deriv (by simp [rotMap_apply, rotFun, skewVec])
  have heq := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t hpi
  exact heq

lemma continuous_rotMap_angle (k : Fin 3) (x : Space) :
    Continuous (fun s : ℝ => rotMap k (-s) x) := by
  have hpi : Continuous (fun s : ℝ => (fun j : Fin 3 => (rotMap k (-s) x) j)) := by
    refine continuous_pi fun j => ?_
    fin_cases k <;> fin_cases j <;> simp [rotMap_apply, rotFun] <;> fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hpi

lemma continuous_rotMap_uncurry (k : Fin 3) :
    Continuous (fun p : Space × ℝ => rotMap k (-p.2) p.1) := by
  have hpi : Continuous (fun p : Space × ℝ => (fun j : Fin 3 => (rotMap k (-p.2) p.1) j)) := by
    refine continuous_pi fun j => ?_
    fin_cases k <;> fin_cases j <;> simp [rotMap_apply, rotFun] <;> fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hpi

lemma skewVec_norm_le (k : Fin 3) (x : Space) : ‖skewVec k x‖ ≤ ‖x‖ := by
  have hsq : ‖skewVec k x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    fin_cases k <;> simp [skewVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] <;>
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  nlinarith [norm_nonneg (skewVec k x), norm_nonneg x]

noncomputable def angDeriv (k : Fin 3) (φ : Space → ℝ) (x : Space) : ℝ :=
  ∑ m : Fin 3, skewVec k x m * partialDerivative m φ x

lemma angDeriv_eq_fderiv (k : Fin 3) {φ : Space → ℝ} {x : Space}
    (hφ : DifferentiableAt ℝ φ x) :
    angDeriv k φ x = fderiv ℝ φ x (skewVec k x) := by
  unfold angDeriv partialDerivative
  have hv : skewVec k x = ∑ m : Fin 3, skewVec k x m • EuclideanSpace.basisFun (Fin 3) ℝ m := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_three, EuclideanSpace.basisFun_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [map_smul, smul_eq_mul]

lemma hasDerivAt_comp_rotMap (k : Fin 3) {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x : Space) (t : ℝ) :
    HasDerivAt (fun s => φ (rotMap k s x)) (angDeriv k φ (rotMap k t x)) t := by
  rw [angDeriv_eq_fderiv k (hφ.differentiable (by simp) _)]
  exact (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (rotMap_hasDerivAt k t x)

noncomputable def vecOf (g : Fin 3 → Space → ℝ) (x : Space) : Space :=
  WithLp.toLp 2 (fun i => g i x)

lemma vecOf_apply (g : Fin 3 → Space → ℝ) (x : Space) (j : Fin 3) :
    (vecOf g x) j = g j x := rfl

lemma rotMap_dot_eq (k : Fin 3) (t : ℝ) (a b : Space) :
    ∑ i : Fin 3, rotMap k t a i * b i = ∑ i : Fin 3, a i * rotMap k (-t) b i := by
  have h : ⟪rotMap k t a, b⟫_ℝ = ⟪a, (rotMap k t).symm b⟫_ℝ := by
    rw [← (rotMap k t).inner_map_map a ((rotMap k t).symm b), LinearIsometryEquiv.apply_symm_apply]
  rw [rotMap_symm] at h
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h

lemma fderiv_apply_eq_sum (φ : Space → ℝ) (y v : Space) :
    fderiv ℝ φ y v = ∑ j : Fin 3, v j * partialDerivative j φ y := by
  unfold partialDerivative
  have hv : v = ∑ m : Fin 3, v m • EuclideanSpace.basisFun (Fin 3) ℝ m := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_three, EuclideanSpace.basisFun_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [map_smul, smul_eq_mul]

lemma sum_basisFun_mul (w : Space) (i : Fin 3) :
    ∑ j : Fin 3, (EuclideanSpace.basisFun (Fin 3) ℝ i) j * w j = w i := by
  fin_cases i <;> simp [Fin.sum_univ_three, EuclideanSpace.basisFun_apply]

lemma partialDerivative_comp_rotMap (k : Fin 3) (t : ℝ) {φ : Space → ℝ}
    (hφ : Differentiable ℝ φ) (i : Fin 3) (x : Space) :
    partialDerivative i (fun y => φ (rotMap k t y)) x =
      (rotMap k (-t) (vecOf (fun j => partialDerivative j φ) (rotMap k t x))) i := by
  have hcomp : HasFDerivAt (fun y => φ (rotMap k t y)) _ x :=
    (hφ (rotMap k t x)).hasFDerivAt.comp x (rotMap k t).toContinuousLinearEquiv.hasFDerivAt
  show fderiv ℝ (fun y => φ (rotMap k t y)) x (EuclideanSpace.basisFun (Fin 3) ℝ i) = _
  rw [hcomp.fderiv]
  show (fderiv ℝ φ (rotMap k t x)) (rotMap k t (EuclideanSpace.basisFun (Fin 3) ℝ i)) = _
  rw [fderiv_apply_eq_sum]
  have h := rotMap_dot_eq k t (EuclideanSpace.basisFun (Fin 3) ℝ i)
    (vecOf (fun j => partialDerivative j φ) (rotMap k t x))
  simp only [vecOf_apply] at h
  rw [h]
  exact sum_basisFun_mul _ i

set_option maxHeartbeats 2000000 in
lemma diffQuot_test_l2_bound {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (k : Fin 3) {t : ℝ} (ht : 0 < t) {φ : Space → ℝ}
    (hφ : IsTestFunction (annulus r₁ r₂) φ) :
    l2Norm (annulus r₁ r₂) (fun x => (φ (rotMap k (-t) x) - φ x) / t) ^ 2 ≤
      r₂ ^ 2 * ∑ i : Fin 3, l2Norm (annulus r₁ r₂) (partialDerivative i φ) ^ 2 := by
  set U := annulus r₁ r₂
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  have hmem_dq : MemLp (fun x => (φ (rotMap k (-t) x) - φ x) / t) 2 (volume.restrict U) :=
    memLp_div_const ((tf_memLp (rotMap_isTestFunction k (-t) hφ)).sub (tf_memLp hφ)) t
  rw [l2Norm_sq_eq_integral hmem_dq]
  have hpt : ∀ x ∈ U, ((φ (rotMap k (-t) x) - φ x) / t) ^ 2 ≤
      (r₂ ^ 2 / t) * ∫ s in (0 : ℝ)..t, ∑ i : Fin 3, (partialDerivative i φ (rotMap k (-s) x)) ^ 2 := by
    intro x hx
    have hderiv : ∀ s : ℝ, HasDerivAt (fun s => φ (rotMap k (-s) x))
        (-angDeriv k φ (rotMap k (-s) x)) s := by
      intro s
      have h1 := hasDerivAt_comp_rotMap k hφ.1 x (-s)
      have h2 : HasDerivAt (fun s => φ (rotMap k (-s) x))
          ((-1 : ℝ) • angDeriv k φ (rotMap k (-s) x)) s :=
        HasDerivAt.scomp s h1 (hasDerivAt_neg s)
      exact h2.congr_deriv (by simp)
    have hcont : Continuous (fun s => angDeriv k φ (rotMap k (-s) x)) := by
      unfold angDeriv
      refine continuous_finset_sum Finset.univ (fun m _ => ?_)
      have hrot : Continuous (fun s : ℝ => rotMap k (-s) x) := continuous_rotMap_angle k x
      have hskew : Continuous (fun y : Space => skewVec k y m) := by
        fin_cases k <;> fin_cases m <;> simp [skewVec] <;> fun_prop
      exact (hskew.comp hrot).mul ((tf_partialDerivative m hφ).1.continuous.comp hrot)
    have hftc : φ (rotMap k (-t) x) - φ x =
        ∫ s in (0 : ℝ)..t, (-angDeriv k φ (rotMap k (-s) x)) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (fun s _ => hderiv s) (hcont.neg.intervalIntegrable _ _)
      simpa [rotMap_apply, rotFun_zero] using h.symm
    have hcs_s : (φ (rotMap k (-t) x) - φ x) ^ 2 ≤
        t * ∫ s in (0 : ℝ)..t, (angDeriv k φ (rotMap k (-s) x)) ^ 2 := by
      rw [hftc]
      obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ s in (0 : ℝ)..t, -angDeriv k φ (rotMap k (-s) x) :=
        ⟨_, rfl⟩
      rw [← hI]
      obtain ⟨q, hq⟩ : ∃ q : ℝ, q = I / t := ⟨_, rfl⟩
      have hIq : I = q * t := by rw [hq]; exact (div_mul_cancel₀ I ht.ne').symm
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (-angDeriv k φ (rotMap k (-s) x) - q) ^ 2 :=
        intervalIntegral.integral_nonneg ht.le (fun _ _ => sq_nonneg _)
      have e : (fun s : ℝ => (-angDeriv k φ (rotMap k (-s) x) - q) ^ 2) =
          fun s => (angDeriv k φ (rotMap k (-s) x)) ^ 2 +
            ((2 * q) * angDeriv k φ (rotMap k (-s) x) + q ^ 2) := by
        ext s; ring
      have hi1 : IntervalIntegrable (fun s : ℝ => (angDeriv k φ (rotMap k (-s) x)) ^ 2)
          volume 0 t := (hcont.pow 2).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun s : ℝ => (2 * q) * angDeriv k φ (rotMap k (-s) x))
          volume 0 t := (continuous_const.mul hcont).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun _ : ℝ => q ^ 2) volume 0 t := intervalIntegrable_const
      have hi23 : IntervalIntegrable (fun s : ℝ =>
          (2 * q) * angDeriv k φ (rotMap k (-s) x) + q ^ 2) volume 0 t := hi2.add hi3
      have hneg : (∫ s in (0 : ℝ)..t, angDeriv k φ (rotMap k (-s) x)) = -I := by
        rw [hI, intervalIntegral.integral_neg, neg_neg]
      rw [e, intervalIntegral.integral_add hi1 hi23, intervalIntegral.integral_add hi2 hi3,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hneg, sub_zero,
        smul_eq_mul] at hnn
      rw [hIq] at hnn ⊢
      nlinarith [mul_nonneg ht.le hnn]
    have hang_le : ∀ s : ℝ, (angDeriv k φ (rotMap k (-s) x)) ^ 2 ≤
        r₂ ^ 2 * ∑ i : Fin 3, (partialDerivative i φ (rotMap k (-s) x)) ^ 2 := by
      intro s
      set y := rotMap k (-s) x
      have hy : ‖y‖ < r₂ := ((rotMap_mem_annulus (r₁ := r₁) (r₂ := r₂) k (-s) x).mpr hx).2
      have hcs3 : (∑ m : Fin 3, skewVec k y m * partialDerivative m φ y) ^ 2 ≤
          (∑ m : Fin 3, (skewVec k y m) ^ 2) *
            (∑ m : Fin 3, (partialDerivative m φ y) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      have hsk : ∑ m : Fin 3, (skewVec k y m) ^ 2 ≤ r₂ ^ 2 := by
        have h1 : ∑ m : Fin 3, (skewVec k y m) ^ 2 = ‖skewVec k y‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        rw [h1]
        have h2 := skewVec_norm_le k y
        nlinarith [norm_nonneg (skewVec k y), norm_nonneg y]
      exact hcs3.trans (mul_le_mul_of_nonneg_right hsk (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hint_le : ∫ s in (0 : ℝ)..t, (angDeriv k φ (rotMap k (-s) x)) ^ 2 ≤
        r₂ ^ 2 * ∫ s in (0 : ℝ)..t, ∑ i : Fin 3, (partialDerivative i φ (rotMap k (-s) x)) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht.le (hcont.pow 2 |>.intervalIntegrable _ _) ?_
        (fun s _ => hang_le s)
      have hcont2 : Continuous (fun s => r₂ ^ 2 * ∑ i : Fin 3,
          (partialDerivative i φ (rotMap k (-s) x)) ^ 2) := by
        refine continuous_const.mul (continuous_finset_sum Finset.univ fun i _ => ?_)
        have hrot : Continuous (fun s : ℝ => rotMap k (-s) x) := continuous_rotMap_angle k x
        exact ((tf_partialDerivative i hφ).1.continuous.comp hrot).pow 2
      exact hcont2.intervalIntegrable _ _
    rw [div_pow]
    have hcalc : (φ (rotMap k (-t) x) - φ x) ^ 2 / t ^ 2 ≤
        (t * (r₂ ^ 2 * ∫ s in (0 : ℝ)..t,
          ∑ i : Fin 3, (partialDerivative i φ (rotMap k (-s) x)) ^ 2)) / t ^ 2 :=
      div_le_div_of_nonneg_right (hcs_s.trans (mul_le_mul_of_nonneg_left hint_le ht.le)) (sq_nonneg t)
    convert hcalc using 1
    field_simp
  let G : Space → ℝ → ℝ := fun x s => ∑ i : Fin 3, (partialDerivative i φ (rotMap k (-s) x)) ^ 2
  have hG_cont : Continuous (Function.uncurry G) := by
    refine continuous_finset_sum Finset.univ (fun i _ => ?_)
    have hrot : Continuous (fun p : Space × ℝ => rotMap k (-p.2) p.1) :=
      continuous_rotMap_uncurry k
    exact ((tf_partialDerivative i hφ).1.continuous.comp hrot).pow 2
  have hG_int : Integrable (Function.uncurry G)
      ((volume.restrict U).prod (volume.restrict (Ioc 0 t))) := by
    have hbdd : ∃ M : ℝ, ∀ p : Space × ℝ, G p.1 p.2 ≤ M := by
      have hcomp : ∀ i : Fin 3, ∃ M : ℝ, ∀ y : Space, (partialDerivative i φ y) ^ 2 ≤ M := by
        intro i
        obtain ⟨M, _, hM⟩ := exists_abs_bound_of_compact_support
          (tf_partialDerivative i hφ).1.continuous (tf_partialDerivative i hφ).2.1
        exact ⟨M ^ 2, fun y => (sq_abs _).symm.le.trans
          (pow_le_pow_left₀ (abs_nonneg _) (hM y) 2)⟩
      choose M hM using hcomp
      refine ⟨∑ i : Fin 3, M i, fun p => Finset.sum_le_sum fun i _ => hM i _⟩
    obtain ⟨M, hM⟩ := hbdd
    have hfinU : volume U < ⊤ := volume_annulus_lt_top r₁ r₂
    haveI : IsFiniteMeasure (volume.restrict U) := ⟨by simp [hfinU]⟩
    haveI : IsFiniteMeasure (volume.restrict (Ioc 0 t)) := ⟨by simp [Real.volume_Ioc]⟩
    refine Integrable.of_bound hG_cont.aestronglyMeasurable (max M 0) ?_
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact (hM p).trans (le_max_left _ _)
  have hint_mono : ∫ x in U, ((φ (rotMap k (-t) x) - φ x) / t) ^ 2 ≤
      ∫ x in U, (r₂ ^ 2 / t) * ∫ s in Ioc 0 t, G x s := by
    refine integral_mono_ae ?_ ?_ ?_
    · simpa [sq] using integrable_mul_of_memLp hmem_dq hmem_dq
    · exact hG_int.integral_prod_left.const_mul _
    · filter_upwards [ae_restrict_mem (measurableSet_annulus r₁ r₂)] with x hx
      have h := hpt x hx
      rwa [intervalIntegral.integral_of_le ht.le] at h
  have hswap : ∫ x in U, (r₂ ^ 2 / t) * ∫ s in Ioc 0 t, G x s =
      (r₂ ^ 2 / t) * ∫ s in Ioc 0 t, ∫ x in U, G x s := by
    rw [integral_const_mul, integral_integral_swap hG_int]
  have hconst_s : ∀ s : ℝ, ∫ x in U, G x s =
      ∑ i : Fin 3, l2Norm U (partialDerivative i φ) ^ 2 := by
    intro s
    refine (integral_comp_rotMap r₁ r₂ k (-s)
      (fun y => ∑ i : Fin 3, (partialDerivative i φ y) ^ 2)).trans ?_
    show (∫ y in U, ∑ i : Fin 3, (partialDerivative i φ y) ^ 2) = _
    rw [integral_finset_sum Finset.univ (fun i _ => by
      simpa [sq] using integrable_mul_of_memLp (tf_memLp (tf_partialDerivative i hφ))
        (tf_memLp (tf_partialDerivative i hφ)))]
    exact Finset.sum_congr rfl (fun i _ => (l2Norm_sq_eq_integral (tf_memLp (tf_partialDerivative i hφ))).symm)
  calc ∫ x in U, ((φ (rotMap k (-t) x) - φ x) / t) ^ 2
      ≤ (r₂ ^ 2 / t) * ∫ s in Ioc 0 t, ∫ x in U, G x s := hswap ▸ hint_mono
    _ = (r₂ ^ 2 / t) * ∫ s in Ioc 0 t, ∑ i : Fin 3, l2Norm U (partialDerivative i φ) ^ 2 := by
        simp_rw [hconst_s]
    _ = r₂ ^ 2 * ∑ i : Fin 3, l2Norm U (partialDerivative i φ) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht.le, sub_zero]
        field_simp

noncomputable def rotDiffGrad (k : Fin 3) (t : ℝ) (g : Fin 3 → Space → ℝ)
    (i : Fin 3) (x : Space) : ℝ :=
  ((rotMap k (-t) (vecOf g (rotMap k t x))) i - g i x) / t

lemma memLp_rotDiffGrad {r₁ r₂ : ℝ} (k : Fin 3) (t : ℝ) {g : Fin 3 → Space → ℝ}
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict (annulus r₁ r₂))) (i : Fin 3) :
    MemLp (rotDiffGrad k t g i) 2 (volume.restrict (annulus r₁ r₂)) := by
  set U := annulus r₁ r₂
  have hmp := rotMap_measurePreserving_restrict r₁ r₂ k t
  have hcomp : ∀ j, MemLp (fun x => g j (rotMap k t x)) 2 (volume.restrict U) :=
    fun j => (hg j).comp_measurePreserving hmp
  have hrot_mem : MemLp (fun x => (rotMap k (-t) (vecOf g (rotMap k t x))) i) 2
      (volume.restrict U) := by
    fin_cases k <;> fin_cases i <;> simp only [rotMap_apply, rotFun, vecOf,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
    · exact hcomp 0
    · exact ((hcomp 1).const_mul _).sub ((hcomp 2).const_mul _)
    · exact ((hcomp 1).const_mul _).add ((hcomp 2).const_mul _)
    · exact ((hcomp 0).const_mul _).add ((hcomp 2).const_mul _)
    · exact hcomp 1
    · exact ((hcomp 0).const_mul _).add ((hcomp 2).const_mul _)
    · exact ((hcomp 0).const_mul _).sub ((hcomp 1).const_mul _)
    · exact ((hcomp 0).const_mul _).add ((hcomp 1).const_mul _)
    · exact hcomp 2
  exact memLp_div_const (hrot_mem.sub (hg i)) t

lemma rotDiffGrad_weak_eq {r₁ r₂ : ℝ} (k : Fin 3) {t : ℝ} (ht : t ≠ 0)
    {g : Fin 3 → Space → ℝ} {f : Space → ℝ}
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict (annulus r₁ r₂)))
    (hf : MemLp f 2 (volume.restrict (annulus r₁ r₂)))
    (hsol : IsWeakPoissonSolution (annulus r₁ r₂) g f)
    {ψ : Space → ℝ} (hψ : IsTestFunction (annulus r₁ r₂) ψ) :
    (∫ x in annulus r₁ r₂, ∑ i : Fin 3, rotDiffGrad k t g i x * partialDerivative i ψ x) =
      -(∫ x in annulus r₁ r₂, f x * ((ψ (rotMap k (-t) x) - ψ x) / t)) := by
  set U := annulus r₁ r₂
  have hmp := rotMap_measurePreserving_restrict r₁ r₂ k t
  have hterm1 : (∫ x in U, ∑ i : Fin 3,
      (rotMap k (-t) (vecOf g (rotMap k t x))) i * partialDerivative i ψ x) =
      -(∫ x in U, f x * ψ (rotMap k (-t) x)) := by
    have hdot : ∀ x : Space,
        ∑ i : Fin 3, (rotMap k (-t) (vecOf g (rotMap k t x))) i * partialDerivative i ψ x =
          ∑ i : Fin 3, g i (rotMap k t x) *
            partialDerivative i (fun y => ψ (rotMap k (-t) y)) (rotMap k t x) := by
      intro x
      have h1 := rotMap_dot_eq k (-t) (vecOf g (rotMap k t x))
        (vecOf (fun i => partialDerivative i ψ) x)
      simp only [neg_neg] at h1
      have h2 : ∀ i : Fin 3,
          partialDerivative i (fun y => ψ (rotMap k (-t) y)) (rotMap k t x) =
            (rotMap k t (vecOf (fun j => partialDerivative j ψ) x)) i := by
        intro i
        have := partialDerivative_comp_rotMap k (-t) (hψ.1.differentiable (by simp)) i (rotMap k t x)
        have hinv : rotMap k (-t) (rotMap k t x) = x := by
          rw [rotMap_apply, rotMap_apply, rotFun_add_angle, neg_add_cancel, rotFun_zero]
        rw [neg_neg, hinv] at this
        exact this
      simp_rw [h2]
      simpa [vecOf] using h1
    simp_rw [hdot]
    refine (integral_comp_rotMap r₁ r₂ k t
      (fun y => ∑ i : Fin 3, g i y * partialDerivative i (fun z => ψ (rotMap k (-t) z)) y)).trans ?_
    exact hsol (fun z => ψ (rotMap k (-t) z)) (rotMap_isTestFunction k (-t) hψ)
  have hterm2 := hsol ψ hψ
  have hint1 : Integrable (fun x => ∑ i : Fin 3,
      (rotMap k (-t) (vecOf g (rotMap k t x))) i * partialDerivative i ψ x) (volume.restrict U) := by
    refine integrable_finset_sum Finset.univ (fun i _ => ?_)
    have hm : MemLp (fun x => (rotMap k (-t) (vecOf g (rotMap k t x))) i) 2 (volume.restrict U) := by
      have h := memLp_rotDiffGrad k t hg i
      have heq : (fun x => (rotMap k (-t) (vecOf g (rotMap k t x))) i) =
          fun x => t * rotDiffGrad k t g i x + g i x := by
        ext x; unfold rotDiffGrad; field_simp; ring
      rw [heq]
      exact (h.const_mul t).add (hg i)
    exact integrable_mul_of_memLp hm (tf_memLp (tf_partialDerivative i hψ))
  have hint2 : Integrable (fun x => ∑ i : Fin 3, g i x * partialDerivative i ψ x) (volume.restrict U) :=
    integrable_finset_sum Finset.univ (fun i _ =>
      integrable_mul_of_memLp (hg i) (tf_memLp (tf_partialDerivative i hψ)))
  have hL : (∫ x in U, ∑ i : Fin 3, rotDiffGrad k t g i x * partialDerivative i ψ x) =
      ((∫ x in U, ∑ i : Fin 3, (rotMap k (-t) (vecOf g (rotMap k t x))) i * partialDerivative i ψ x) -
        (∫ x in U, ∑ i : Fin 3, g i x * partialDerivative i ψ x)) / t := by
    rw [← integral_sub hint1 hint2, ← integral_div]
    congr 1; ext x
    simp only [rotDiffGrad, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_); ring
  have hR : -(∫ x in U, f x * ((ψ (rotMap k (-t) x) - ψ x) / t)) =
      (-(∫ x in U, f x * ψ (rotMap k (-t) x)) - (-(∫ x in U, f x * ψ x))) / t := by
    have hf1 := integrable_mul_of_memLp hf (tf_memLp (rotMap_isTestFunction k (-t) hψ))
    have hf2 := integrable_mul_of_memLp hf (tf_memLp hψ)
    have hpt : (fun x => f x * ((ψ (rotMap k (-t) x) - ψ x) / t)) =
        fun x => (f x * ψ (rotMap k (-t) x) - f x * ψ x) / t := by
      ext x; ring
    rw [hpt, integral_div, integral_sub hf1 hf2]
    ring
  rw [hL, hR, hterm1, hterm2]

lemma rot_expand (k : Fin 3) (s : ℝ) (v : Space) (i : Fin 3) :
    (rotMap k s v) i =
      ∑ j : Fin 3, (rotMap k s (EuclideanSpace.basisFun (Fin 3) ℝ j)) i * v j := by
  have hv : v = ∑ j : Fin 3, v j • EuclideanSpace.basisFun (Fin 3) ℝ j := by
    ext m; fin_cases m <;> simp [Fin.sum_univ_three, EuclideanSpace.basisFun_apply]
  conv_lhs => rw [hv]
  simp only [Fin.sum_univ_three, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma abs_rot_basis_le (k : Fin 3) (s : ℝ) (j i : Fin 3) :
    |(rotMap k s (EuclideanSpace.basisFun (Fin 3) ℝ j)) i| ≤ 1 := by
  refine (abs_apply_le_norm _ i).trans (le_of_eq ?_)
  rw [LinearIsometryEquiv.norm_map]
  exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 j

lemma l2Norm_comp_rotMap {r₁ r₂ : ℝ} (k : Fin 3) (t : ℝ) {v : Space → ℝ}
    (hv : MemLp v 2 (volume.restrict (annulus r₁ r₂))) :
    MemLp (fun x => v (rotMap k t x)) 2 (volume.restrict (annulus r₁ r₂)) ∧
    l2Norm (annulus r₁ r₂) (fun x => v (rotMap k t x)) = l2Norm (annulus r₁ r₂) v := by
  have hmp := rotMap_measurePreserving_restrict r₁ r₂ k t
  refine ⟨hv.comp_measurePreserving hmp, ?_⟩
  unfold l2Norm
  congr 1
  exact eLpNorm_comp_measurePreserving hv.aestronglyMeasurable hmp

lemma rotDiffGrad_eq (k : Fin 3) (t : ℝ) (h : Fin 3 → Space → ℝ) (i : Fin 3) (x : Space) :
    rotDiffGrad k t h i x = (1 / t) * ((∑ j : Fin 3,
      (rotMap k (-t) (EuclideanSpace.basisFun (Fin 3) ℝ j)) i * h j (rotMap k t x)) - h i x) := by
  unfold rotDiffGrad
  rw [rot_expand]
  simp only [vecOf_apply]
  ring

lemma rotDiffGrad_sub (k : Fin 3) (t : ℝ) (g g' : Fin 3 → Space → ℝ) (i : Fin 3) (x : Space) :
    rotDiffGrad k t (fun j y => g j y - g' j y) i x =
      rotDiffGrad k t g i x - rotDiffGrad k t g' i x := by
  rw [rotDiffGrad_eq, rotDiffGrad_eq, rotDiffGrad_eq]
  simp only [Fin.sum_univ_three]
  ring

lemma l2Norm_rotDiffGrad_le {r₁ r₂ : ℝ} (k : Fin 3) {t : ℝ} (ht : 0 < t)
    {h : Fin 3 → Space → ℝ}
    (hh : ∀ j, MemLp (h j) 2 (volume.restrict (annulus r₁ r₂))) (i : Fin 3) :
    l2Norm (annulus r₁ r₂) (rotDiffGrad k t h i) ≤
      (1 / t) * (∑ j : Fin 3, l2Norm (annulus r₁ r₂) (h j) + l2Norm (annulus r₁ r₂) (h i)) := by
  set U := annulus r₁ r₂
  have hterm : ∀ j : Fin 3, MemLp (fun x =>
        (rotMap k (-t) (EuclideanSpace.basisFun (Fin 3) ℝ j)) i * h j (rotMap k t x)) 2
        (volume.restrict U) ∧
      l2Norm U (fun x =>
        (rotMap k (-t) (EuclideanSpace.basisFun (Fin 3) ℝ j)) i * h j (rotMap k t x)) ≤
        l2Norm U (h j) := by
    intro j
    have hcm := l2Norm_comp_rotMap k t (hh j)
    refine ⟨hcm.1.const_mul _, ?_⟩
    rw [l2Norm_smul _ hcm.1, hcm.2]
    calc |(rotMap k (-t) (EuclideanSpace.basisFun (Fin 3) ℝ j)) i| * l2Norm U (h j)
        ≤ 1 * l2Norm U (h j) :=
          mul_le_mul_of_nonneg_right (abs_rot_basis_le k (-t) j i) (l2Norm_nonneg _ _)
      _ = l2Norm U (h j) := one_mul _
  have hS_mem : MemLp (fun x => ∑ j : Fin 3,
      (rotMap k (-t) (EuclideanSpace.basisFun (Fin 3) ℝ j)) i * h j (rotMap k t x)) 2
      (volume.restrict U) :=
    memLp_finsetSum Finset.univ (fun j _ => (hterm j).1)
  have hS_le : l2Norm U (fun x => ∑ j : Fin 3,
      (rotMap k (-t) (EuclideanSpace.basisFun (Fin 3) ℝ j)) i * h j (rotMap k t x)) ≤
      ∑ j : Fin 3, l2Norm U (h j) :=
    (l2Norm_sum_le Finset.univ (fun j _ => (hterm j).1)).trans
      (Finset.sum_le_sum fun j _ => (hterm j).2)
  have hSsub : MemLp (fun x => (∑ j : Fin 3,
      (rotMap k (-t) (EuclideanSpace.basisFun (Fin 3) ℝ j)) i * h j (rotMap k t x)) - h i x) 2
      (volume.restrict U) := hS_mem.sub (hh i)
  have heq : rotDiffGrad k t h i = fun x => (1 / t) * ((∑ j : Fin 3,
      (rotMap k (-t) (EuclideanSpace.basisFun (Fin 3) ℝ j)) i * h j (rotMap k t x)) - h i x) :=
    funext (fun x => rotDiffGrad_eq k t h i x)
  rw [heq, l2Norm_smul (1 / t) hSsub, abs_of_pos (one_div_pos.mpr ht)]
  have h1 := l2Norm_sub_le hS_mem (hh i)
  exact mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.mpr ht).le

lemma l2Norm_sq_eq_integral_mul {U : Set Space} {v : Space → ℝ}
    (hv : MemLp v 2 (volume.restrict U)) :
    l2Norm U v ^ 2 = ∫ x in U, v x * v x := by
  rw [l2Norm_sq_eq_integral hv]
  simp only [sq]

lemma tendsto_integral_mul_of_l2 {U : Set Space} {v w' : Space → ℝ} {w : ℕ → Space → ℝ}
    (hv : MemLp v 2 (volume.restrict U)) (hw : ∀ n, MemLp (w n) 2 (volume.restrict U))
    (hw' : MemLp w' 2 (volume.restrict U))
    (h : Tendsto (fun n => l2Norm U (fun x => w' x - w n x)) atTop (nhds 0)) :
    Tendsto (fun n => ∫ x in U, v x * w n x) atTop (nhds (∫ x in U, v x * w' x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun n => l2Norm U v * l2Norm U (fun x => w' x - w n x)) atTop (nhds 0) := by
    have h2 := h.const_mul (l2Norm U v)
    rw [mul_zero] at h2
    exact h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hz
  have hd : (∫ x in U, v x * w n x) - (∫ x in U, v x * w' x) =
      -(∫ x in U, v x * (w' x - w n x)) := by
    rw [← integral_sub (integrable_mul_of_memLp hv (hw n)) (integrable_mul_of_memLp hv hw'),
      ← integral_neg]
    congr 1; ext x; ring
  rw [Real.norm_eq_abs, hd, abs_neg]
  exact abs_integral_mul_le_l2Norm hv (hw'.sub (hw n))

lemma tendsto_l2Norm_of_l2 {U : Set Space} {w' : Space → ℝ} {w : ℕ → Space → ℝ}
    (hw : ∀ n, MemLp (w n) 2 (volume.restrict U))
    (hw' : MemLp w' 2 (volume.restrict U))
    (h : Tendsto (fun n => l2Norm U (fun x => w' x - w n x)) atTop (nhds 0)) :
    Tendsto (fun n => l2Norm U (w n)) atTop (nhds (l2Norm U w')) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
  have hd : MemLp (fun x => w' x - w n x) 2 (volume.restrict U) := hw'.sub (hw n)
  have h1 : l2Norm U (w n) ≤ l2Norm U w' + l2Norm U (fun x => w' x - w n x) := by
    have e : w n = fun x => w' x - (w' x - w n x) := by ext x; ring
    have h3 := l2Norm_sub_le hw' hd
    rw [← e] at h3
    exact h3
  have h2 : l2Norm U w' ≤ l2Norm U (w n) + l2Norm U (fun x => w' x - w n x) := by
    have e : w' = fun x => w n x + (w' x - w n x) := by ext x; ring
    have h3 := l2Norm_add_le (hw n) hd
    rw [← e] at h3
    exact h3
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

set_option maxHeartbeats 1000000 in
lemma rotDiffGrad_energy_bound {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (k : Fin 3) {t : ℝ} (ht : 0 < t)
    {u f : Space → ℝ} {g : Fin 3 → Space → ℝ}
    (hH10 : InH10 (annulus r₁ r₂) u g)
    (hf : MemLp f 2 (volume.restrict (annulus r₁ r₂)))
    (hsol : IsWeakPoissonSolution (annulus r₁ r₂) g f) :
    (∑ i : Fin 3, l2Norm (annulus r₁ r₂) (rotDiffGrad k t g i) ^ 2) ≤
      r₂ ^ 2 * l2Norm (annulus r₁ r₂) f ^ 2 := by
  set U := annulus r₁ r₂
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  rcases hH10 with ⟨hu, hg, φ, hφ, htend⟩
  have ⟨_, htg⟩ := tendsto_l2Norm_of_h1NormSq hu (fun i => (hg i).1) hφ htend
  have hgm : ∀ j, MemLp (g j) 2 (volume.restrict U) := fun j => (hg j).1
  have hψ : ∀ n, IsTestFunction U (fun x => t⁻¹ * (φ n (rotMap k t x) - φ n x)) := fun n =>
    tf_smul (t⁻¹) (tf_sub (rotMap_isTestFunction k t (hφ n)) (hφ n))
  have hψ_grad : ∀ n i x,
      partialDerivative i (fun y => t⁻¹ * (φ n (rotMap k t y) - φ n y)) x =
        rotDiffGrad k t (fun j => partialDerivative j (φ n)) i x := by
    intro n i x
    have hd1 : DifferentiableAt ℝ (fun y => φ n (rotMap k t y)) x :=
      ((rotMap_isTestFunction k t (hφ n)).1.differentiable (by simp)) x
    have hd2 : DifferentiableAt ℝ (φ n) x := ((hφ n).1.differentiable (by simp)) x
    have hd12 : DifferentiableAt ℝ (fun y => φ n (rotMap k t y) - φ n y) x := hd1.sub hd2
    rw [partialDerivative_const_mul _ i x hd12, partialDerivative_sub i x hd1 hd2,
      partialDerivative_comp_rotMap k t ((hφ n).1.differentiable (by simp)) i x]
    simp only [rotDiffGrad]
    ring
  have hgt_mem : ∀ i, MemLp (rotDiffGrad k t g i) 2 (volume.restrict U) :=
    fun i => memLp_rotDiffGrad k t hgm i
  have hP_mem : ∀ n i, MemLp
      (partialDerivative i (fun y => t⁻¹ * (φ n (rotMap k t y) - φ n y))) 2
      (volume.restrict U) :=
    fun n i => tf_memLp (tf_partialDerivative i (hψ n))
  have hconv : ∀ i, Tendsto (fun n => l2Norm U (fun x => rotDiffGrad k t g i x -
      partialDerivative i (fun y => t⁻¹ * (φ n (rotMap k t y) - φ n y)) x)) atTop (nhds 0) := by
    intro i
    have hd_mem : ∀ n j, MemLp (fun y => g j y - partialDerivative j (φ n) y) 2
        (volume.restrict U) :=
      fun n j => (hgm j).sub (tf_memLp (tf_partialDerivative j (hφ n)))
    have hle : ∀ n, l2Norm U (fun x => rotDiffGrad k t g i x -
        partialDerivative i (fun y => t⁻¹ * (φ n (rotMap k t y) - φ n y)) x) ≤
        (1 / t) * (∑ j : Fin 3, l2Norm U (fun y => g j y - partialDerivative j (φ n) y) +
          l2Norm U (fun y => g i y - partialDerivative i (φ n) y)) := by
      intro n
      have e : (fun x => rotDiffGrad k t g i x -
          partialDerivative i (fun y => t⁻¹ * (φ n (rotMap k t y) - φ n y)) x) =
          rotDiffGrad k t (fun j y => g j y - partialDerivative j (φ n) y) i := by
        ext x
        rw [hψ_grad n i x]
        exact (rotDiffGrad_sub k t g (fun j => partialDerivative j (φ n)) i x).symm
      rw [e]
      exact l2Norm_rotDiffGrad_le k ht (hd_mem n) i
    have hzero : Tendsto (fun n => (1 / t) * (∑ j : Fin 3,
        l2Norm U (fun y => g j y - partialDerivative j (φ n) y) +
        l2Norm U (fun y => g i y - partialDerivative i (φ n) y))) atTop (nhds 0) := by
      have h1 : Tendsto (fun n => ∑ j : Fin 3,
          l2Norm U (fun y => g j y - partialDerivative j (φ n) y)) atTop (nhds 0) := by
        have h0 := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) (fun j _ => htg j)
        rw [Finset.sum_const_zero] at h0
        exact h0
      have h2 := (h1.add (htg i)).const_mul (1 / t)
      rw [add_zero, mul_zero] at h2
      exact h2
    exact squeeze_zero (fun _ => l2Norm_nonneg _ _) hle hzero
  have hgen : ∀ ψ : Space → ℝ, IsTestFunction U ψ →
      (∑ i : Fin 3, ∫ x in U, rotDiffGrad k t g i x * partialDerivative i ψ x) ≤
        r₂ * l2Norm U f * Real.sqrt (∑ i : Fin 3, l2Norm U (partialDerivative i ψ) ^ 2) := by
    intro ψ hψt
    rw [← integral_finset_sum Finset.univ (fun i _ =>
      integrable_mul_of_memLp (hgt_mem i) (tf_memLp (tf_partialDerivative i hψt))),
      rotDiffGrad_weak_eq k ht.ne' hgm hf hsol hψt]
    have hmem_dq : MemLp (fun x => (ψ (rotMap k (-t) x) - ψ x) / t) 2 (volume.restrict U) :=
      memLp_div_const ((tf_memLp (rotMap_isTestFunction k (-t) hψt)).sub (tf_memLp hψt)) t
    have hcs := (neg_le_abs _).trans (abs_integral_mul_le_l2Norm hf hmem_dq)
    have hbd := diffQuot_test_l2_bound hr₁ hr k ht hψt
    have hbd' : l2Norm U (fun x => (ψ (rotMap k (-t) x) - ψ x) / t) ≤
        r₂ * Real.sqrt (∑ i : Fin 3, l2Norm U (partialDerivative i ψ) ^ 2) := by
      have h3 := Real.sqrt_le_sqrt hbd
      rw [Real.sqrt_sq (l2Norm_nonneg _ _), Real.sqrt_mul (sq_nonneg r₂),
        Real.sqrt_sq hr₂.le] at h3
      exact h3
    calc -(∫ x in U, f x * ((ψ (rotMap k (-t) x) - ψ x) / t))
        ≤ l2Norm U f * l2Norm U (fun x => (ψ (rotMap k (-t) x) - ψ x) / t) := hcs
      _ ≤ l2Norm U f * (r₂ * Real.sqrt (∑ i : Fin 3, l2Norm U (partialDerivative i ψ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbd' (l2Norm_nonneg _ _)
      _ = r₂ * l2Norm U f * Real.sqrt (∑ i : Fin 3, l2Norm U (partialDerivative i ψ) ^ 2) := by
          ring
  have hL : Tendsto (fun n => ∑ i : Fin 3, ∫ x in U, rotDiffGrad k t g i x *
      partialDerivative i (fun y => t⁻¹ * (φ n (rotMap k t y) - φ n y)) x)
      atTop (nhds (∑ i : Fin 3, l2Norm U (rotDiffGrad k t g i) ^ 2)) := by
    refine tendsto_finsetSum Finset.univ (fun i _ => ?_)
    rw [l2Norm_sq_eq_integral_mul (hgt_mem i)]
    exact tendsto_integral_mul_of_l2 (hgt_mem i) (fun n => hP_mem n i) (hgt_mem i) (hconv i)
  have hR : Tendsto (fun n => r₂ * l2Norm U f * Real.sqrt (∑ i : Fin 3,
      l2Norm U (partialDerivative i (fun y => t⁻¹ * (φ n (rotMap k t y) - φ n y))) ^ 2))
      atTop (nhds (r₂ * l2Norm U f *
        Real.sqrt (∑ i : Fin 3, l2Norm U (rotDiffGrad k t g i) ^ 2))) := by
    have hnorm : ∀ i, Tendsto (fun n => l2Norm U
        (partialDerivative i (fun y => t⁻¹ * (φ n (rotMap k t y) - φ n y))))
        atTop (nhds (l2Norm U (rotDiffGrad k t g i))) :=
      fun i => tendsto_l2Norm_of_l2 (fun n => hP_mem n i) (hgt_mem i) (hconv i)
    exact ((Real.continuous_sqrt.tendsto _).comp
      (tendsto_finsetSum Finset.univ (fun i _ => (hnorm i).pow 2))).const_mul _
  have hlim : ∑ i : Fin 3, l2Norm U (rotDiffGrad k t g i) ^ 2 ≤
      r₂ * l2Norm U f * Real.sqrt (∑ i : Fin 3, l2Norm U (rotDiffGrad k t g i) ^ 2) :=
    le_of_tendsto_of_tendsto hL hR (Eventually.of_forall (fun n => hgen _ (hψ n)))
  have hSnn : 0 ≤ ∑ i : Fin 3, l2Norm U (rotDiffGrad k t g i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsqrt_le : Real.sqrt (∑ i : Fin 3, l2Norm U (rotDiffGrad k t g i) ^ 2) ≤
      r₂ * l2Norm U f := by
    by_cases h0 : Real.sqrt (∑ i : Fin 3, l2Norm U (rotDiffGrad k t g i) ^ 2) = 0
    · rw [h0]; exact mul_nonneg hr₂.le (l2Norm_nonneg _ _)
    · have hpos : 0 < Real.sqrt (∑ i : Fin 3, l2Norm U (rotDiffGrad k t g i) ^ 2) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have hsq : Real.sqrt (∑ i : Fin 3, l2Norm U (rotDiffGrad k t g i) ^ 2) *
          Real.sqrt (∑ i : Fin 3, l2Norm U (rotDiffGrad k t g i) ^ 2) ≤
          (r₂ * l2Norm U f) * Real.sqrt (∑ i : Fin 3, l2Norm U (rotDiffGrad k t g i) ^ 2) := by
        rw [Real.mul_self_sqrt hSnn]; linarith
      exact le_of_mul_le_mul_right hsq hpos
  have hfin := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  rw [Real.sq_sqrt hSnn, mul_pow] at hfin
  exact hfin

/-! ### Section 4: Riesz representation for weak angular derivatives -/

lemma exists_l2_rep_of_bound {U : Set Space} (Λ : (Space → ℝ) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hadd : ∀ φ ψ, IsTestFunction U φ → IsTestFunction U ψ → Λ (fun x => φ x + ψ x) = Λ φ + Λ ψ)
    (hsmul : ∀ c φ, IsTestFunction U φ → Λ (fun x => c * φ x) = c * Λ φ)
    (hbdd : ∀ φ, IsTestFunction U φ → |Λ φ| ≤ M * l2Norm U φ) :
    ∃ w : Space → ℝ, MemLp w 2 (volume.restrict U) ∧
      l2Norm U w ≤ M ∧
      ∀ φ, IsTestFunction U φ → (∫ x in U, w x * φ x) = Λ φ := by
  classical
  have WD : ∀ (φ ψ : Space → ℝ) (hφ : IsTestFunction U φ) (hψ : IsTestFunction U ψ),
      (tf_memLp hφ).toLp φ = (tf_memLp hψ).toLp ψ → Λ φ = Λ ψ := by
    intro φ ψ hφ hψ heq
    have hχ : IsTestFunction U (fun x => φ x + (-1) * ψ x) := tf_add hφ (tf_smul (-1) hψ)
    have e1 : (tf_memLp hχ).toLp (fun x => φ x + (-1) * ψ x) =
        (tf_memLp hφ).toLp φ + (tf_memLp (tf_smul (-1) hψ)).toLp (fun x => (-1) * ψ x) :=
      MemLp.toLp_add (tf_memLp hφ) (tf_memLp (tf_smul (-1) hψ))
    have e2 : (tf_memLp (tf_smul (-1) hψ)).toLp (fun x => (-1) * ψ x) =
        (-1 : ℝ) • (tf_memLp hψ).toLp ψ := MemLp.toLp_const_smul (-1 : ℝ) (tf_memLp hψ)
    have hn : l2Norm U (fun x => φ x + (-1) * ψ x) = 0 := by
      rw [l2Norm_eq_norm_toLp (tf_memLp hχ), e1, e2, heq]
      simp
    have hΛ : Λ (fun x => φ x + (-1) * ψ x) = Λ φ + (-1) * Λ ψ := by
      rw [hadd φ (fun x => (-1) * ψ x) hφ (tf_smul (-1) hψ), hsmul (-1) ψ hψ]
    have hb := hbdd _ hχ
    rw [hn, mul_zero, hΛ] at hb
    have h0 := abs_nonpos_iff.mp hb
    linarith
  let S : Submodule ℝ (Lp ℝ 2 (volume.restrict U)) :=
    { carrier := {e | ∃ (φ : Space → ℝ) (h : IsTestFunction U φ), (tf_memLp h).toLp φ = e}
      add_mem' := by
        rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
        exact ⟨fun x => φ x + ψ x, tf_add hφ hψ, MemLp.toLp_add (tf_memLp hφ) (tf_memLp hψ)⟩
      zero_mem' := ⟨fun _ => 0, tf_zero U, MemLp.toLp_zero _⟩
      smul_mem' := by
        rintro c _ ⟨φ, hφ, rfl⟩
        exact ⟨fun x => c * φ x, tf_smul c hφ, MemLp.toLp_const_smul c (tf_memLp hφ)⟩ }
  have hS : ∀ e : S, ∃ (φ : Space → ℝ) (h : IsTestFunction U φ),
      (tf_memLp h).toLp φ = (e : Lp ℝ 2 (volume.restrict U)) := fun e => e.2
  choose rep hrep hrep_eq using hS
  have hrepΛ : ∀ (e : S) (φ : Space → ℝ) (hφ : IsTestFunction U φ),
      (tf_memLp hφ).toLp φ = (e : Lp ℝ 2 (volume.restrict U)) → Λ (rep e) = Λ φ :=
    fun e φ hφ h => WD _ _ (hrep e) hφ ((hrep_eq e).trans h.symm)
  let F : S →ₗ[ℝ] ℝ :=
    { toFun := fun e => Λ (rep e)
      map_add' := fun a b => by
        have h1 : (tf_memLp (tf_add (hrep a) (hrep b))).toLp (fun x => rep a x + rep b x) =
            ((a + b : S) : Lp ℝ 2 (volume.restrict U)) :=
          (MemLp.toLp_add (tf_memLp (hrep a)) (tf_memLp (hrep b))).trans
            (by rw [hrep_eq a, hrep_eq b]; rfl)
        show Λ (rep (a + b)) = Λ (rep a) + Λ (rep b)
        rw [hrepΛ (a + b) _ (tf_add (hrep a) (hrep b)) h1, hadd _ _ (hrep a) (hrep b)]
      map_smul' := fun c a => by
        have h1 : (tf_memLp (tf_smul c (hrep a))).toLp (fun x => c * rep a x) =
            ((c • a : S) : Lp ℝ 2 (volume.restrict U)) :=
          (MemLp.toLp_const_smul c (tf_memLp (hrep a))).trans (by rw [hrep_eq a]; rfl)
        show Λ (rep (c • a)) = c * Λ (rep a)
        rw [hrepΛ (c • a) _ (tf_smul c (hrep a)) h1, hsmul c _ (hrep a)] }
  have hFb : ∀ e : S, ‖F e‖ ≤ M * ‖e‖ := by
    intro e
    have h := hbdd (rep e) (hrep e)
    rw [l2Norm_eq_norm_toLp (tf_memLp (hrep e)), hrep_eq e] at h
    exact h
  obtain ⟨G, hG, hGn⟩ := exists_extension_norm_eq S (F.mkContinuous M hFb)
  have hwn : ‖(InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict U))).symm G‖ ≤ M := by
    rw [LinearIsometryEquiv.norm_map, hGn]
    exact LinearMap.mkContinuous_norm_le _ hM _
  refine ⟨((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict U))).symm G :
    Lp ℝ 2 (volume.restrict U)), Lp.memLp _, ?_, ?_⟩
  · rw [l2Norm_eq_norm_toLp (Lp.memLp _), Lp.toLp_coeFn]
    exact hwn
  · intro φ hφ
    rw [← inner_toLp_eq_integral (Lp.memLp _) (tf_memLp hφ), Lp.toLp_coeFn]
    have hmem : (tf_memLp hφ).toLp φ ∈ S := ⟨φ, hφ, rfl⟩
    refine (InnerProductSpace.toDual_symm_apply).trans ?_
    refine (hG ⟨_, hmem⟩).trans ?_
    show Λ (rep ⟨_, hmem⟩) = Λ φ
    exact hrepΛ ⟨_, hmem⟩ φ hφ rfl

lemma contDiff_skewVec (j k : Fin 3) : ContDiff ℝ ∞ (fun x : Space => skewVec j x k) := by
  fin_cases j <;> fin_cases k <;> simp [skewVec] <;> fun_prop

lemma contDiff_coord (m : Fin 3) : ContDiff ℝ ∞ (fun x : Space => x m) :=
  (EuclideanSpace.proj m : Space →L[ℝ] ℝ).contDiff

lemma contDiff_norm_sq : ContDiff ℝ ∞ (fun x : Space => ‖x‖ ^ 2) := by
  have : (fun y : Space => ‖y‖ ^ 2) = fun y => ⟪y, y⟫_ℝ := by
    ext y; exact (real_inner_self_eq_norm_sq y).symm
  rw [this]; exact contDiff_id.inner ℝ contDiff_id

lemma rotMap_zero_apply (k : Fin 3) (x : Space) : rotMap k 0 x = x := by
  rw [rotMap_apply, rotFun_zero]

lemma rotMap_neg_apply_apply (k : Fin 3) (t : ℝ) (x : Space) :
    rotMap k (-t) (rotMap k t x) = x := by
  rw [rotMap_apply, rotMap_apply, rotFun_add_angle, neg_add_cancel, rotFun_zero]

lemma norm_rotMap_sub_le (k : Fin 3) (s : ℝ) (v : Space) :
    ‖rotMap k s v - v‖ ≤ ‖v‖ * |s| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun s : ℝ => rotMap k s v)
    (f' := fun s => skewVec k (rotMap k s v)) (s := Set.univ) (x := 0) (y := s) (C := ‖v‖)
    (fun x _ => (rotMap_hasDerivAt k x v).hasDerivWithinAt)
    (fun x _ => (skewVec_norm_le k _).trans (le_of_eq (LinearIsometryEquiv.norm_map _ _)))
    convex_univ (Set.mem_univ _) (Set.mem_univ _)
  simp only [rotMap_zero_apply, sub_zero, Real.norm_eq_abs] at h
  exact h

lemma tf_angDeriv {U : Set Space} (k : Fin 3) {φ : Space → ℝ} (hφ : IsTestFunction U φ) :
    IsTestFunction U (angDeriv k φ) := by
  have e : angDeriv k φ = fun x => skewVec k x 0 * partialDerivative 0 φ x +
      (skewVec k x 1 * partialDerivative 1 φ x + skewVec k x 2 * partialDerivative 2 φ x) := by
    ext x
    simp only [angDeriv, Fin.sum_univ_three]
    ring
  rw [e]
  exact tf_add (tf_mul_contDiff (contDiff_skewVec k 0) (tf_partialDerivative 0 hφ))
    (tf_add (tf_mul_contDiff (contDiff_skewVec k 1) (tf_partialDerivative 1 hφ))
      (tf_mul_contDiff (contDiff_skewVec k 2) (tf_partialDerivative 2 hφ)))

lemma rot_ftc (k : Fin 3) {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hX : Continuous (angDeriv k φ)) (x : Space) (t : ℝ) :
    φ (rotMap k (-t) x) - φ x = ∫ s in (0 : ℝ)..t, -angDeriv k φ (rotMap k (-s) x) := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun s => φ (rotMap k (-s) x))
      (-angDeriv k φ (rotMap k (-s) x)) s := by
    intro s
    have h1 := hasDerivAt_comp_rotMap k hφ x (-s)
    have h2 : HasDerivAt (fun s => φ (rotMap k (-s) x))
        ((-1 : ℝ) • angDeriv k φ (rotMap k (-s) x)) s :=
      HasDerivAt.scomp s h1 (hasDerivAt_neg s)
    exact h2.congr_deriv (by simp)
  have hc : Continuous (fun s : ℝ => -angDeriv k φ (rotMap k (-s) x)) :=
    (hX.comp (continuous_rotMap_angle k x)).neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => hderiv s) (hc.intervalIntegrable _ _)
  simp only [neg_zero, rotMap_zero_apply] at h
  exact h.symm

lemma rot_lipschitz (k : Fin 3) {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hX : Continuous (angDeriv k φ)) {M : ℝ} (hM : ∀ y, |angDeriv k φ y| ≤ M)
    (x : Space) {t : ℝ} (ht : 0 ≤ t) :
    |φ (rotMap k (-t) x) - φ x| ≤ M * t := by
  rw [rot_ftc k hφ hX x t]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := M)
    (f := fun s => -angDeriv k φ (rotMap k (-s) x))
    (fun s _ => by rw [norm_neg, Real.norm_eq_abs]; exact hM _)
  rw [sub_zero, abs_of_nonneg ht, Real.norm_eq_abs] at h
  exact h

lemma rot_second_order {U : Set Space} (k : Fin 3) {φ : Space → ℝ} (hφ : IsTestFunction U φ)
    {M₂ : ℝ} (hM₂ : ∀ y, |angDeriv k (angDeriv k φ) y| ≤ M₂) (x : Space) {t : ℝ} (ht : 0 ≤ t) :
    |φ (rotMap k (-t) x) - φ x + t * angDeriv k φ x| ≤ M₂ * t * t := by
  have hXt := tf_angDeriv k hφ
  have hXXt := tf_angDeriv k hXt
  have hM0 : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ x)
  have hc : Continuous (fun s : ℝ => -angDeriv k φ (rotMap k (-s) x)) :=
    (hXt.1.continuous.comp (continuous_rotMap_angle k x)).neg
  have he : φ (rotMap k (-t) x) - φ x + t * angDeriv k φ x =
      ∫ s in (0 : ℝ)..t, (-angDeriv k φ (rotMap k (-s) x) + angDeriv k φ x) := by
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, ← rot_ftc k hφ.1 hXt.1.continuous x t]
    simp
  have hb : ∀ s ∈ Set.uIoc (0 : ℝ) t,
      ‖-angDeriv k φ (rotMap k (-s) x) + angDeriv k φ x‖ ≤ M₂ * t := by
    intro s hs
    rw [Set.uIoc_of_le ht] at hs
    have hl := rot_lipschitz k hXt.1 hXXt.1.continuous hM₂ x hs.1.le
    have e2 : -angDeriv k φ (rotMap k (-s) x) + angDeriv k φ x =
        -(angDeriv k φ (rotMap k (-s) x) - angDeriv k φ x) := by ring
    rw [Real.norm_eq_abs, e2, abs_neg]
    exact hl.trans (mul_le_mul_of_nonneg_left hs.2 hM0)
  rw [he]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := M₂ * t)
    (f := fun s => -angDeriv k φ (rotMap k (-s) x) + angDeriv k φ x) hb
  rw [sub_zero, abs_of_nonneg ht, Real.norm_eq_abs] at h
  exact h

set_option maxHeartbeats 1000000 in
lemma l2Norm_scalar_diffQuot_le {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (k : Fin 3) {t : ℝ} (ht : 0 < t)
    {u f : Space → ℝ} {g : Fin 3 → Space → ℝ}
    (hH10 : InH10 (annulus r₁ r₂) u g)
    (hf : MemLp f 2 (volume.restrict (annulus r₁ r₂)))
    (hsol : IsWeakPoissonSolution (annulus r₁ r₂) g f) (i : Fin 3) :
    MemLp (fun x => (g i (rotMap k t x) - g i x) / t) 2 (volume.restrict (annulus r₁ r₂)) ∧
    l2Norm (annulus r₁ r₂) (fun x => (g i (rotMap k t x) - g i x) / t) ≤
      7 * r₂ * l2Norm (annulus r₁ r₂) f := by
  set U := annulus r₁ r₂
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  have ⟨_, _, hgi_bd⟩ := h1_energy_bound hr₁ hr hH10 hf hsol
  have hg : ∀ j, MemLp (g j) 2 (volume.restrict U) := fun j => (hH10.2.1 j).1
  have hen := rotDiffGrad_energy_bound hr₁ hr k ht hH10 hf hsol
  have hfn := l2Norm_nonneg U f
  have hD : l2Norm U (rotDiffGrad k t g i) ≤ r₂ * l2Norm U f := by
    have hsq : l2Norm U (rotDiffGrad k t g i) ^ 2 ≤ (r₂ * l2Norm U f) ^ 2 := by
      rw [mul_pow]
      exact (Finset.single_le_sum (f := fun j : Fin 3 => l2Norm U (rotDiffGrad k t g j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hen
    exact (sq_le_sq₀ (l2Norm_nonneg _ _) (mul_nonneg hr₂.le hfn)).mp hsq
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → ℝ, ∀ j, e j =
      ((rotMap k (-t) (EuclideanSpace.basisFun (Fin 3) ℝ j)) i -
        (EuclideanSpace.basisFun (Fin 3) ℝ j) i) / t := ⟨_, fun _ => rfl⟩
  have hd : ∀ j : Fin 3, |e j| ≤ 1 := by
    intro j
    have h1 := norm_rotMap_sub_le k (-t) (EuclideanSpace.basisFun (Fin 3) ℝ j)
    have h2 : ‖EuclideanSpace.basisFun (Fin 3) ℝ j‖ = 1 :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 j
    rw [h2, abs_neg, abs_of_pos ht, one_mul] at h1
    have h3 := abs_apply_le_norm (rotMap k (-t) (EuclideanSpace.basisFun (Fin 3) ℝ j) -
      EuclideanSpace.basisFun (Fin 3) ℝ j) i
    rw [PiLp.sub_apply] at h3
    rw [he j, abs_div, abs_of_pos ht, div_le_one ht]
    exact h3.trans h1
  have hterm : ∀ j : Fin 3,
      MemLp (fun x => e j * g j (rotMap k t x)) 2 (volume.restrict U) ∧
      l2Norm U (fun x => e j * g j (rotMap k t x)) ≤ 2 * r₂ * l2Norm U f := by
    intro j
    have hcm := l2Norm_comp_rotMap k t (hg j)
    refine ⟨hcm.1.const_mul _, ?_⟩
    rw [l2Norm_smul _ hcm.1, hcm.2]
    calc |e j| * l2Norm U (g j) ≤ 1 * l2Norm U (g j) :=
          mul_le_mul_of_nonneg_right (hd j) (l2Norm_nonneg _ _)
      _ = l2Norm U (g j) := one_mul _
      _ ≤ 2 * r₂ * l2Norm U f := hgi_bd j
  have hS_mem : MemLp (fun x => ∑ j : Fin 3, e j * g j (rotMap k t x)) 2 (volume.restrict U) :=
    memLp_finsetSum Finset.univ (fun j _ => (hterm j).1)
  have hS_le : l2Norm U (fun x => ∑ j : Fin 3, e j * g j (rotMap k t x)) ≤
      6 * r₂ * l2Norm U f := by
    have h1 := (l2Norm_sum_le Finset.univ (fun j _ => (hterm j).1)).trans
      (Finset.sum_le_sum fun j _ => (hterm j).2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at h1
    linarith
  have hid : (fun x => (g i (rotMap k t x) - g i x) / t) =
      fun x => rotDiffGrad k t g i x - ∑ j : Fin 3, e j * g j (rotMap k t x) := by
    ext x
    have hx0 := rot_expand k 0 (vecOf g (rotMap k t x)) i
    simp only [rotMap_zero_apply, vecOf_apply, Fin.sum_univ_three] at hx0
    rw [rotDiffGrad_eq]
    simp only [he, Fin.sum_univ_three]
    rw [hx0]
    ring
  have hDm := memLp_rotDiffGrad k t hg i
  have hmem : MemLp (fun x => rotDiffGrad k t g i x - ∑ j : Fin 3, e j * g j (rotMap k t x)) 2
      (volume.restrict U) := hDm.sub hS_mem
  rw [hid]
  refine ⟨hmem, ?_⟩
  have h1 := l2Norm_sub_le hDm hS_mem
  linarith

lemma integral_scalar_diffQuot_mul {r₁ r₂ : ℝ} (k : Fin 3) {t : ℝ} {v φ : Space → ℝ}
    (hv : MemLp v 2 (volume.restrict (annulus r₁ r₂)))
    (hφ : IsTestFunction (annulus r₁ r₂) φ) :
    (∫ x in annulus r₁ r₂, ((v (rotMap k t x) - v x) / t) * φ x) =
      ∫ x in annulus r₁ r₂, v x * ((φ (rotMap k (-t) x) - φ x) / t) := by
  have hφr := rotMap_isTestFunction k (-t) hφ
  have hcv : (∫ x in annulus r₁ r₂, v (rotMap k t x) * φ x) =
      ∫ x in annulus r₁ r₂, v x * φ (rotMap k (-t) x) := by
    have h := integral_comp_rotMap r₁ r₂ k t (fun y => v y * φ (rotMap k (-t) y))
    simp only [rotMap_neg_apply_apply] at h
    exact h
  have hI1 := integrable_mul_of_memLp (l2Norm_comp_rotMap k t hv).1 (tf_memLp hφ)
  have hI2 := integrable_mul_of_memLp hv (tf_memLp hφ)
  have hI3 := integrable_mul_of_memLp hv (tf_memLp hφr)
  have e1 : (fun x => ((v (rotMap k t x) - v x) / t) * φ x) =
      fun x => (v (rotMap k t x) * φ x - v x * φ x) / t := by ext x; ring
  have e2 : (fun x => v x * ((φ (rotMap k (-t) x) - φ x) / t)) =
      fun x => (v x * φ (rotMap k (-t) x) - v x * φ x) / t := by ext x; ring
  rw [e1, e2, integral_div, integral_div, integral_sub hI1 hI2, integral_sub hI3 hI2, hcv]

set_option maxHeartbeats 1000000 in
lemma exists_weak_angDeriv {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {u f : Space → ℝ} {g : Fin 3 → Space → ℝ}
    (hH10 : InH10 (annulus r₁ r₂) u g)
    (hf : MemLp f 2 (volume.restrict (annulus r₁ r₂)))
    (hsol : IsWeakPoissonSolution (annulus r₁ r₂) g f)
    (k i : Fin 3) :
    ∃ w : Space → ℝ, MemLp w 2 (volume.restrict (annulus r₁ r₂)) ∧
      l2Norm (annulus r₁ r₂) w ≤ 7 * r₂ * l2Norm (annulus r₁ r₂) f ∧
      ∀ φ, IsTestFunction (annulus r₁ r₂) φ →
        (∫ x in annulus r₁ r₂, g i x * angDeriv k φ x) = -(∫ x in annulus r₁ r₂, w x * φ x) := by
  set U := annulus r₁ r₂
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  have hg : ∀ j, MemLp (g j) 2 (volume.restrict U) := fun j => (hH10.2.1 j).1
  have hfn := l2Norm_nonneg U f
  haveI : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_annulus_lt_top r₁ r₂⟩
  have hone : MemLp (fun _ : Space => (1 : ℝ)) 2 (volume.restrict U) := memLp_const 1
  have hbdd : ∀ φ, IsTestFunction U φ →
      |∫ x in U, g i x * angDeriv k φ x| ≤ 7 * r₂ * l2Norm U f * l2Norm U φ := by
    intro φ hφ
    have hXt := tf_angDeriv k hφ
    have hXXt := tf_angDeriv k hXt
    obtain ⟨M₂, hM₂0, hM₂⟩ := exists_abs_bound_of_compact_support hXXt.1.continuous hXXt.2.1
    have hmain : ∀ t : ℝ, 0 < t → |∫ x in U, g i x * angDeriv k φ x| ≤
        7 * r₂ * l2Norm U f * l2Norm U φ +
          (l2Norm U (g i) * (M₂ * l2Norm U (fun _ : Space => (1 : ℝ)))) * t := by
      intro t ht
      have hφr := rotMap_isTestFunction k (-t) hφ
      have hdq_mem : MemLp (fun x => (φ (rotMap k (-t) x) - φ x) / t) 2 (volume.restrict U) :=
        memLp_div_const ((tf_memLp hφr).sub (tf_memLp hφ)) t
      have hE_mem : MemLp (fun x => (φ (rotMap k (-t) x) - φ x) / t + angDeriv k φ x) 2
          (volume.restrict U) := hdq_mem.add (tf_memLp hXt)
      have hE_bd : ∀ x ∈ U, |(φ (rotMap k (-t) x) - φ x) / t + angDeriv k φ x| ≤ M₂ * t := by
        intro x _
        have h2 := rot_second_order k hφ hM₂ x ht.le
        have e : (φ (rotMap k (-t) x) - φ x) / t + angDeriv k φ x =
            (φ (rotMap k (-t) x) - φ x + t * angDeriv k φ x) / t := by
          field_simp
        rw [e, abs_div, abs_of_pos ht, div_le_iff₀ ht]
        exact h2
      have hE1 := memLp_mul_bounded (measurableSet_annulus r₁ r₂) (mul_nonneg hM₂0 ht.le)
        hE_mem.aestronglyMeasurable hE_bd hone
      have hE_l2 : l2Norm U (fun x => (φ (rotMap k (-t) x) - φ x) / t + angDeriv k φ x) ≤
          M₂ * t * l2Norm U (fun _ : Space => (1 : ℝ)) := by
        have h3 := hE1.2
        simp only [mul_one] at h3
        exact h3
      have hS := l2Norm_scalar_diffQuot_le hr₁ hr k ht hH10 hf hsol i
      have hcv := integral_scalar_diffQuot_mul k (t := t) (hg i) hφ
      have h1 : |∫ x in U, ((g i (rotMap k t x) - g i x) / t) * φ x| ≤
          7 * r₂ * l2Norm U f * l2Norm U φ :=
        (abs_integral_mul_le_l2Norm hS.1 (tf_memLp hφ)).trans
          (mul_le_mul_of_nonneg_right hS.2 (l2Norm_nonneg _ _))
      have h2 : |∫ x in U, g i x * ((φ (rotMap k (-t) x) - φ x) / t + angDeriv k φ x)| ≤
          l2Norm U (g i) * (M₂ * t * l2Norm U (fun _ : Space => (1 : ℝ))) :=
        (abs_integral_mul_le_l2Norm (hg i) hE_mem).trans
          (mul_le_mul_of_nonneg_left hE_l2 (l2Norm_nonneg _ _))
      have hsplit : (∫ x in U, g i x * angDeriv k φ x) =
          (∫ x in U, g i x * ((φ (rotMap k (-t) x) - φ x) / t + angDeriv k φ x)) -
            ∫ x in U, ((g i (rotMap k t x) - g i x) / t) * φ x := by
        rw [hcv, ← integral_sub (integrable_mul_of_memLp (hg i) hE_mem)
          (integrable_mul_of_memLp (hg i) hdq_mem)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show g i x * angDeriv k φ x =
          g i x * ((φ (rotMap k (-t) x) - φ x) / t + angDeriv k φ x) -
            g i x * ((φ (rotMap k (-t) x) - φ x) / t)
        ring
      have ⟨h1a, h1b⟩ := abs_le.mp h1
      have ⟨h2a, h2b⟩ := abs_le.mp h2
      rw [hsplit]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hB : 0 ≤ l2Norm U (g i) * (M₂ * l2Norm U (fun _ : Space => (1 : ℝ))) :=
      mul_nonneg (l2Norm_nonneg _ _) (mul_nonneg hM₂0 (l2Norm_nonneg _ _))
    by_contra hcon
    push_neg at hcon
    obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = l2Norm U (g i) * (M₂ * l2Norm U (fun _ : Space => (1 : ℝ))) :=
      ⟨_, rfl⟩
    rw [← hBdef] at hmain hB
    have hB1 : 0 < B + 1 := by linarith
    obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = (|∫ x in U, g i x * angDeriv k φ x| -
        7 * r₂ * l2Norm U f * l2Norm U φ) / (2 * (B + 1)) := ⟨_, rfl⟩
    have ht : 0 < t := by
      rw [htdef]
      exact div_pos (by linarith) (by linarith)
    have e : (B + 1) * t = (|∫ x in U, g i x * angDeriv k φ x| -
        7 * r₂ * l2Norm U f * l2Norm U φ) / 2 := by
      rw [htdef]
      field_simp
    have h := hmain t ht
    nlinarith [h, e, ht]
  have hXadd : ∀ (φ ψ : Space → ℝ), IsTestFunction U φ → IsTestFunction U ψ → ∀ x,
      angDeriv k (fun y => φ y + ψ y) x = angDeriv k φ x + angDeriv k ψ x := by
    intro φ ψ hφ hψ x
    simp only [angDeriv]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [partialDerivative_add m x (hφ.1.differentiable (by simp) x)
      (hψ.1.differentiable (by simp) x)]
    ring
  have hXsmul : ∀ (c : ℝ) (φ : Space → ℝ), IsTestFunction U φ → ∀ x,
      angDeriv k (fun y => c * φ y) x = c * angDeriv k φ x := by
    intro c φ hφ x
    simp only [angDeriv]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [partialDerivative_const_mul c m x (hφ.1.differentiable (by simp) x)]
    ring
  have hΛadd : ∀ φ ψ : Space → ℝ, IsTestFunction U φ → IsTestFunction U ψ →
      -(∫ x in U, g i x * angDeriv k (fun y => φ y + ψ y) x) =
        -(∫ x in U, g i x * angDeriv k φ x) + -(∫ x in U, g i x * angDeriv k ψ x) := by
    intro φ ψ hφ hψ
    rw [← neg_add, ← integral_add (integrable_mul_of_memLp (hg i) (tf_memLp (tf_angDeriv k hφ)))
      (integrable_mul_of_memLp (hg i) (tf_memLp (tf_angDeriv k hψ)))]
    refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x => ?_))
    show g i x * angDeriv k (fun y => φ y + ψ y) x =
      g i x * angDeriv k φ x + g i x * angDeriv k ψ x
    rw [hXadd φ ψ hφ hψ x]
    ring
  have hΛsmul : ∀ (c : ℝ) (φ : Space → ℝ), IsTestFunction U φ →
      -(∫ x in U, g i x * angDeriv k (fun y => c * φ y) x) =
        c * -(∫ x in U, g i x * angDeriv k φ x) := by
    intro c φ hφ
    rw [mul_neg, ← integral_const_mul]
    refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x => ?_))
    show g i x * angDeriv k (fun y => c * φ y) x = c * (g i x * angDeriv k φ x)
    rw [hXsmul c φ hφ x]
    ring
  have hΛbd : ∀ φ : Space → ℝ, IsTestFunction U φ →
      |-(∫ x in U, g i x * angDeriv k φ x)| ≤ 7 * r₂ * l2Norm U f * l2Norm U φ := by
    intro φ hφ
    rw [abs_neg]
    exact hbdd φ hφ
  obtain ⟨w, hw_mem, hw_bd, hw_eq⟩ := exists_l2_rep_of_bound (U := U)
    (fun φ => -(∫ x in U, g i x * angDeriv k φ x))
    (mul_nonneg (mul_nonneg (by norm_num) hr₂.le) hfn) hΛadd hΛsmul hΛbd
  refine ⟨w, hw_mem, hw_bd, fun φ hφ => ?_⟩
  have h : (∫ x in U, w x * φ x) = -(∫ x in U, g i x * angDeriv k φ x) := hw_eq φ hφ
  rw [h, neg_neg]

/-! ### Section 5: Explicit algebraic assembly of the weak Hessian -/

noncomputable def radialDeriv (φ : Space → ℝ) (x : Space) : ℝ :=
  ∑ m : Fin 3, x m * partialDerivative m φ x

lemma norm_sq_mul_partial_eq (j : Fin 3) (φ : Space → ℝ) (x : Space) :
    ‖x‖ ^ 2 * partialDerivative j φ x =
      x j * radialDeriv φ x - ∑ k : Fin 3, skewVec j x k * angDeriv k φ x := by
  rw [EuclideanSpace.norm_sq_eq]
  fin_cases j <;>
    simp [radialDeriv, angDeriv, skewVec, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] <;> ring

lemma partial_eq_radial_sub_ang (j : Fin 3) (φ : Space → ℝ) {x : Space} (hx : ‖x‖ ≠ 0) :
    partialDerivative j φ x =
      (x j / ‖x‖ ^ 2) * radialDeriv φ x -
        ∑ k : Fin 3, (skewVec j x k / ‖x‖ ^ 2) * angDeriv k φ x := by
  have h2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have h := norm_sq_mul_partial_eq j φ x
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, ← sub_div, ← h, mul_div_cancel_left₀ _ h2]

lemma angDeriv_mul {h φ : Space → ℝ} (k : Fin 3) (x : Space)
    (hh : DifferentiableAt ℝ h x) (hφ : DifferentiableAt ℝ φ x) :
    angDeriv k (fun y => h y * φ y) x = angDeriv k h x * φ x + h x * angDeriv k φ x := by
  unfold angDeriv
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [partialDerivative_mul m x hh hφ]
  ring

lemma angDeriv_norm_sq (k : Fin 3) (x : Space) :
    angDeriv k (fun y : Space => ‖y‖ ^ 2) x = 0 := by
  unfold angDeriv
  simp_rw [partialDerivative_norm_sq]
  fin_cases k <;> simp [skewVec, Fin.sum_univ_three] <;> ring

lemma angDeriv_coord (k m : Fin 3) (x : Space) :
    angDeriv k (fun y : Space => y m) x = skewVec k x m := by
  unfold angDeriv
  simp_rw [partialDerivative_coord]
  fin_cases k <;> fin_cases m <;> simp [skewVec, Fin.sum_univ_three]

lemma angDeriv_zero (k : Fin 3) (x : Space) : angDeriv k (fun _ : Space => (0 : ℝ)) x = 0 := by
  simp [angDeriv, partialDerivative]

lemma angDeriv_neg_coord (k l : Fin 3) (x : Space) :
    angDeriv k (fun y : Space => -y l) x = -skewVec k x l := by
  rw [← angDeriv_coord k l x]
  unfold angDeriv
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have e : (fun y : Space => -y l) = fun y => (-1 : ℝ) * y l := by ext y; ring
  rw [e, partialDerivative_const_mul (-1) m x (differentiableAt_coord l x)]
  ring

lemma angDeriv_skewVec (k j m : Fin 3) (x : Space) :
    angDeriv k (fun y : Space => skewVec j y m) x = skewVec j (skewVec k x) m := by
  fin_cases j <;> fin_cases m
  · exact angDeriv_zero k x
  · exact angDeriv_neg_coord k 2 x
  · exact angDeriv_coord k 1 x
  · exact angDeriv_coord k 2 x
  · exact angDeriv_zero k x
  · exact angDeriv_neg_coord k 0 x
  · exact angDeriv_neg_coord k 1 x
  · exact angDeriv_coord k 0 x
  · exact angDeriv_zero k x

lemma sum_angDeriv_skewVec (m : Fin 3) (x : Space) :
    ∑ k : Fin 3, skewVec m (skewVec k x) k = 2 * x m := by
  fin_cases m <;> simp [skewVec, Fin.sum_univ_three] <;> ring

lemma radialDeriv_mul {h φ : Space → ℝ} (x : Space)
    (hh : DifferentiableAt ℝ h x) (hφ : DifferentiableAt ℝ φ x) :
    radialDeriv (fun y => h y * φ y) x = radialDeriv h x * φ x + h x * radialDeriv φ x := by
  unfold radialDeriv
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [partialDerivative_mul m x hh hφ]
  ring

lemma radialDeriv_coord_div_norm_sq (i : Fin 3) {x : Space} (hx : ‖x‖ ≠ 0) :
    radialDeriv (fun y : Space => y i / ‖y‖ ^ 2) x = -(x i / ‖x‖ ^ 2) := by
  have h2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hsq : DifferentiableAt ℝ (fun y : Space => ‖y‖ ^ 2) x :=
    contDiff_norm_sq.differentiable (by simp) x
  have hprod : (fun y : Space => (y i / ‖y‖ ^ 2) * ‖y‖ ^ 2) =ᶠ[𝓝 x] fun y => y i := by
    filter_upwards [(isOpen_ne.preimage continuous_norm).mem_nhds hx] with y hy
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hy)
  have h1 : radialDeriv (fun y : Space => (y i / ‖y‖ ^ 2) * ‖y‖ ^ 2) x =
      radialDeriv (fun y : Space => y i) x := by
    unfold radialDeriv partialDerivative
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [hprod.fderiv_eq]
  have hdiv : DifferentiableAt ℝ (fun y : Space => y i / ‖y‖ ^ 2) x := by
    have hsq_cd : ContDiff ℝ ∞ (fun y : Space => ‖y‖ ^ 2) := by
      have : (fun y : Space => ‖y‖ ^ 2) = fun y => ⟪y, y⟫_ℝ := by
        ext y; exact (real_inner_self_eq_norm_sq y).symm
      rw [this]; exact contDiff_id.inner ℝ contDiff_id
    exact ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffAt.div
      hsq_cd.contDiffAt h2).differentiableAt (by simp)
  rw [radialDeriv_mul x hdiv hsq] at h1
  have hrad_y : radialDeriv (fun y : Space => y i) x = x i := by
    unfold radialDeriv; simp [partialDerivative_coord]
  have hrad_sq : radialDeriv (fun y : Space => ‖y‖ ^ 2) x = 2 * ‖x‖ ^ 2 := by
    unfold radialDeriv; simp_rw [partialDerivative_norm_sq]
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]; ring
  rw [hrad_y, hrad_sq] at h1
  have : radialDeriv (fun y : Space => y i / ‖y‖ ^ 2) x * ‖x‖ ^ 2 = -x i := by
    have hcancel : x i / ‖x‖ ^ 2 * (2 * ‖x‖ ^ 2) = 2 * x i := by field_simp
    linarith
  rw [← neg_div, eq_div_iff h2]
  exact this

lemma angDeriv_div_norm_sq {h : Space → ℝ} (k : Fin 3) {x : Space} (hx : ‖x‖ ≠ 0)
    (hh : DifferentiableAt ℝ h x) :
    angDeriv k (fun y : Space => h y / ‖y‖ ^ 2) x = angDeriv k h x / ‖x‖ ^ 2 := by
  have h2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hsq : DifferentiableAt ℝ (fun y : Space => ‖y‖ ^ 2) x :=
    contDiff_norm_sq.differentiable (by simp) x
  have hprod : (fun y : Space => (h y / ‖y‖ ^ 2) * ‖y‖ ^ 2) =ᶠ[𝓝 x] h := by
    filter_upwards [(isOpen_ne.preimage continuous_norm).mem_nhds hx] with y hy
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hy)
  have h1 : angDeriv k (fun y : Space => (h y / ‖y‖ ^ 2) * ‖y‖ ^ 2) x = angDeriv k h x := by
    unfold angDeriv partialDerivative
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [hprod.fderiv_eq]
  have hinv : DifferentiableAt ℝ (fun y : Space => (‖y‖ ^ 2)⁻¹) x := hsq.inv h2
  have hdiv : DifferentiableAt ℝ (fun y : Space => h y / ‖y‖ ^ 2) x := by
    have e : (fun y : Space => h y / ‖y‖ ^ 2) = fun y => h y * (‖y‖ ^ 2)⁻¹ := by
      ext y; rw [div_eq_mul_inv]
    rw [e]
    exact hh.mul hinv
  rw [angDeriv_mul k x hdiv hsq, angDeriv_norm_sq k x, mul_zero, add_zero] at h1
  exact (eq_div_iff h2).mpr h1

lemma ibp_angDeriv_mul_poly {r₁ r₂ : ℝ} (k : Fin 3) {v w h : Space → ℝ}
    (hv : MemLp v 2 (volume.restrict (annulus r₁ r₂)))
    (hw : MemLp w 2 (volume.restrict (annulus r₁ r₂)))
    (hweak : ∀ φ, IsTestFunction (annulus r₁ r₂) φ →
      (∫ x in annulus r₁ r₂, v x * angDeriv k φ x) = -(∫ x in annulus r₁ r₂, w x * φ x))
    (hh : ContDiff ℝ ∞ h)
    {φ : Space → ℝ} (hφ : IsTestFunction (annulus r₁ r₂) φ) :
    (∫ x in annulus r₁ r₂, v x * (h x * angDeriv k φ x)) =
      -(∫ x in annulus r₁ r₂, (w x * h x + v x * angDeriv k h x) * φ x) := by
  set U := annulus r₁ r₂
  have hprod : ∀ x, h x * angDeriv k φ x =
      angDeriv k (fun y => h y * φ y) x - angDeriv k h x * φ x := fun x => by
    linarith [angDeriv_mul k x (hh.differentiable (by simp) x) (hφ.1.differentiable (by simp) x)]
  have htest := tf_mul_contDiff hh hφ
  have h1 := hweak (fun y => h y * φ y) htest
  have hint_a : Integrable (fun x => v x * angDeriv k (fun y => h y * φ y) x) (volume.restrict U) := by
    unfold angDeriv
    simp_rw [Finset.mul_sum]
    refine integrable_finset_sum Finset.univ (fun m _ => ?_)
    have hm : MemLp (fun x => skewVec k x m * partialDerivative m (fun y => h y * φ y) x) 2
        (volume.restrict U) :=
      tf_memLp (tf_mul_contDiff (by
        fin_cases k <;> fin_cases m <;> simp [skewVec] <;> fun_prop) (tf_partialDerivative m htest))
    simpa [mul_assoc] using integrable_mul_of_memLp hv hm
  have hint_b : Integrable (fun x => v x * (angDeriv k h x * φ x)) (volume.restrict U) := by
    have hcd_ah : ContDiff ℝ ∞ (angDeriv k h) := by
      unfold angDeriv
      refine ContDiff.sum (fun m _ => ?_)
      have hsk : ContDiff ℝ ∞ (fun y : Space => skewVec k y m) := by
        fin_cases k <;> fin_cases m <;> simp [skewVec] <;> fun_prop
      exact hsk.mul ((hh.fderiv_right (by simp)).clm_apply contDiff_const)
    exact integrable_mul_of_memLp hv (tf_memLp (tf_mul_contDiff hcd_ah hφ))
  have hint_c : Integrable (fun x => w x * (h x * φ x)) (volume.restrict U) :=
    integrable_mul_of_memLp hw (tf_memLp htest)
  have hL : (∫ x in U, v x * (h x * angDeriv k φ x)) =
      (∫ x in U, v x * angDeriv k (fun y => h y * φ y) x) -
        (∫ x in U, v x * (angDeriv k h x * φ x)) := by
    rw [← integral_sub hint_a hint_b]
    congr 1; ext x; rw [hprod x]; ring
  rw [hL, h1, sub_eq_add_neg, ← neg_add, ← integral_add hint_c hint_b]
  refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x => ?_))
  show w x * (h x * φ x) + v x * (angDeriv k h x * φ x) =
    (w x * h x + v x * angDeriv k h x) * φ x
  ring

lemma ibp_angDeriv_mul_div_norm_sq {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (k : Fin 3) {v w h : Space → ℝ}
    (hv : MemLp v 2 (volume.restrict (annulus r₁ r₂)))
    (hw : MemLp w 2 (volume.restrict (annulus r₁ r₂)))
    (hweak : ∀ φ, IsTestFunction (annulus r₁ r₂) φ →
      (∫ x in annulus r₁ r₂, v x * angDeriv k φ x) = -(∫ x in annulus r₁ r₂, w x * φ x))
    (hh : ContDiff ℝ ∞ h)
    {φ : Space → ℝ} (hφ : IsTestFunction (annulus r₁ r₂) φ) :
    (∫ x in annulus r₁ r₂, v x * ((h x / ‖x‖ ^ 2) * angDeriv k φ x)) =
      -(∫ x in annulus r₁ r₂, ((w x * h x + v x * angDeriv k h x) / ‖x‖ ^ 2) * φ x) := by
  set U := annulus r₁ r₂
  have htest : IsTestFunction U (fun y => (h y * φ y) / ‖y‖ ^ 2) :=
    tf_div_norm_sq hr₁ (tf_mul_contDiff hh hφ)
  have h1 := hweak (fun y => (h y * φ y) / ‖y‖ ^ 2) htest
  have hpt : ∀ x ∈ U, (h x / ‖x‖ ^ 2) * angDeriv k φ x =
      angDeriv k (fun y => (h y * φ y) / ‖y‖ ^ 2) x - (angDeriv k h x / ‖x‖ ^ 2) * φ x := by
    intro x hx
    have hnx : ‖x‖ ≠ 0 := (lt_trans hr₁ hx.1).ne'
    rw [angDeriv_div_norm_sq k hnx (show DifferentiableAt ℝ (fun y => h y * φ y) x from
      (hh.differentiable (by simp) x).mul (hφ.1.differentiable (by simp) x)),
      angDeriv_mul k x (hh.differentiable (by simp) x) (hφ.1.differentiable (by simp) x)]
    ring
  have hint_a : Integrable (fun x => v x * angDeriv k (fun y => (h y * φ y) / ‖y‖ ^ 2) x)
      (volume.restrict U) := by
    unfold angDeriv
    simp_rw [Finset.mul_sum]
    refine integrable_finset_sum Finset.univ (fun m _ => ?_)
    have hm : MemLp (fun x => skewVec k x m * partialDerivative m (fun y => (h y * φ y) / ‖y‖ ^ 2) x) 2
        (volume.restrict U) :=
      tf_memLp (tf_mul_contDiff (by
        fin_cases k <;> fin_cases m <;> simp [skewVec] <;> fun_prop) (tf_partialDerivative m htest))
    simpa [mul_assoc] using integrable_mul_of_memLp hv hm
  have hint_b : Integrable (fun x => v x * ((angDeriv k h x / ‖x‖ ^ 2) * φ x))
      (volume.restrict U) := by
    have hcd_ah : ContDiff ℝ ∞ (angDeriv k h) := by
      unfold angDeriv
      refine ContDiff.sum (fun m _ => ?_)
      have hsk : ContDiff ℝ ∞ (fun y : Space => skewVec k y m) := by
        fin_cases k <;> fin_cases m <;> simp [skewVec] <;> fun_prop
      exact hsk.mul ((hh.fderiv_right (by simp)).clm_apply contDiff_const)
    have htf := tf_div_norm_sq hr₁ (tf_mul_contDiff hcd_ah hφ)
    have heq : (fun x => v x * ((angDeriv k h x / ‖x‖ ^ 2) * φ x)) =
        fun x => v x * ((angDeriv k h x * φ x) / ‖x‖ ^ 2) := by ext x; ring
    rw [heq]
    exact integrable_mul_of_memLp hv (tf_memLp htf)
  have hint_c : Integrable (fun x => w x * ((h x * φ x) / ‖x‖ ^ 2)) (volume.restrict U) :=
    integrable_mul_of_memLp hw (tf_memLp htest)
  have hL : (∫ x in U, v x * ((h x / ‖x‖ ^ 2) * angDeriv k φ x)) =
      (∫ x in U, v x * angDeriv k (fun y => (h y * φ y) / ‖y‖ ^ 2) x) -
        (∫ x in U, v x * ((angDeriv k h x / ‖x‖ ^ 2) * φ x)) := by
    rw [← integral_sub hint_a hint_b]
    refine setIntegral_congr_fun (measurableSet_annulus r₁ r₂) (fun x hx => ?_)
    rw [hpt x hx]; ring
  rw [hL, h1, sub_eq_add_neg, ← neg_add, ← integral_add hint_c hint_b]
  refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x => ?_))
  show w x * (h x * φ x / ‖x‖ ^ 2) + v x * (angDeriv k h x / ‖x‖ ^ 2 * φ x) =
    (w x * h x + v x * angDeriv k h x) / ‖x‖ ^ 2 * φ x
  ring

lemma memLp_coord_mul {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (m : Fin 3) {v : Space → ℝ}
    (hv : MemLp v 2 (volume.restrict (annulus r₁ r₂))) :
    MemLp (fun x => x m * v x) 2 (volume.restrict (annulus r₁ r₂)) ∧
      l2Norm (annulus r₁ r₂) (fun x => x m * v x) ≤ r₂ * l2Norm (annulus r₁ r₂) v :=
  memLp_mul_bounded (measurableSet_annulus r₁ r₂) hr₂.le
    (contDiff_coord m).continuous.aestronglyMeasurable
    (fun x hx => (abs_apply_le_norm x m).trans hx.2.le) hv

lemma memLp_skew_mul {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (m k : Fin 3) {v : Space → ℝ}
    (hv : MemLp v 2 (volume.restrict (annulus r₁ r₂))) :
    MemLp (fun x => skewVec m x k * v x) 2 (volume.restrict (annulus r₁ r₂)) ∧
      l2Norm (annulus r₁ r₂) (fun x => skewVec m x k * v x) ≤ r₂ * l2Norm (annulus r₁ r₂) v :=
  memLp_mul_bounded (measurableSet_annulus r₁ r₂) hr₂.le
    (contDiff_skewVec m k).continuous.aestronglyMeasurable
    (fun x hx => ((abs_apply_le_norm (skewVec m x) k).trans (skewVec_norm_le m x)).trans hx.2.le) hv

lemma memLp_div_norm_sq_mul {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) {h : Space → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hh : Continuous h) (hbdd : ∀ x ∈ annulus r₁ r₂, |h x| ≤ M)
    {v : Space → ℝ} (hv : MemLp v 2 (volume.restrict (annulus r₁ r₂))) :
    MemLp (fun x => (h x / ‖x‖ ^ 2) * v x) 2 (volume.restrict (annulus r₁ r₂)) ∧
      l2Norm (annulus r₁ r₂) (fun x => (h x / ‖x‖ ^ 2) * v x) ≤
        (M / r₁ ^ 2) * l2Norm (annulus r₁ r₂) v := by
  refine memLp_mul_bounded (measurableSet_annulus r₁ r₂) (div_nonneg hM (sq_nonneg r₁)) ?_ ?_ hv
  · exact (hh.measurable.div contDiff_norm_sq.continuous.measurable).aestronglyMeasurable
  · intro x hx
    rw [abs_div, abs_of_nonneg (sq_nonneg ‖x‖)]
    exact div_le_div₀ hM (hbdd x hx) (sq_pos_of_pos hr₁)
      (by nlinarith [hx.1, norm_nonneg x])

set_option maxHeartbeats 2000000 in
lemma step5A_R0 {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {f : Space → ℝ} {g : Fin 3 → Space → ℝ} {w : Fin 3 → Fin 3 → Space → ℝ}
    (hf : MemLp f 2 (volume.restrict (annulus r₁ r₂)))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict (annulus r₁ r₂)))
    (hg_bd : ∀ i, l2Norm (annulus r₁ r₂) (g i) ≤ 2 * r₂ * l2Norm (annulus r₁ r₂) f)
    (hsol : IsWeakPoissonSolution (annulus r₁ r₂) g f)
    (hw_mem : ∀ k i, MemLp (w k i) 2 (volume.restrict (annulus r₁ r₂)))
    (hw_bd : ∀ k i, l2Norm (annulus r₁ r₂) (w k i) ≤ 7 * r₂ * l2Norm (annulus r₁ r₂) f)
    (hw_eq : ∀ k i φ, IsTestFunction (annulus r₁ r₂) φ →
      (∫ x in annulus r₁ r₂, g i x * angDeriv k φ x) =
        -(∫ x in annulus r₁ r₂, w k i x * φ x)) :
    let R0 : Space → ℝ := fun x =>
      ‖x‖ ^ 2 * f x + 4 * (∑ m : Fin 3, x m * g m x) +
        ∑ m : Fin 3, ∑ k : Fin 3, skewVec m x k * w k m x
    MemLp R0 2 (volume.restrict (annulus r₁ r₂)) ∧
    l2Norm (annulus r₁ r₂) R0 ≤ (r₂ ^ 2 + 24 * r₂ ^ 2 + 63 * r₂ ^ 2) * l2Norm (annulus r₁ r₂) f ∧
    ∀ θ : Space → ℝ, IsTestFunction (annulus r₁ r₂) θ →
      (∫ x in annulus r₁ r₂, (∑ m : Fin 3, x m * g m x) * radialDeriv θ x) =
        -(∫ x in annulus r₁ r₂, R0 x * θ x) := by
  intro R0
  set U := annulus r₁ r₂
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  have hU_meas : MeasurableSet U := measurableSet_annulus r₁ r₂
  have hmem_coord_mul : ∀ (m : Fin 3) (v : Space → ℝ), MemLp v 2 (volume.restrict U) →
      MemLp (fun x => x m * v x) 2 (volume.restrict U) ∧
        l2Norm U (fun x => x m * v x) ≤ r₂ * l2Norm U v := fun m _ hv => memLp_coord_mul hr₂ m hv
  have hmem_skew_mul : ∀ (m k : Fin 3) (v : Space → ℝ), MemLp v 2 (volume.restrict U) →
      MemLp (fun x => skewVec m x k * v x) 2 (volume.restrict U) ∧
        l2Norm U (fun x => skewVec m x k * v x) ≤ r₂ * l2Norm U v := fun m k _ hv => memLp_skew_mul hr₂ m k hv
  let cR0 : ℝ := r₂ ^ 2 + 24 * r₂ ^ 2 + 63 * r₂ ^ 2
  have hmem_norm_sq_f : MemLp (fun x => ‖x‖ ^ 2 * f x) 2 (volume.restrict U) ∧
      l2Norm U (fun x => ‖x‖ ^ 2 * f x) ≤ r₂ ^ 2 * l2Norm U f :=
    memLp_mul_bounded hU_meas (sq_nonneg r₂) contDiff_norm_sq.continuous.aestronglyMeasurable
      (fun x hx => by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hx.2, norm_nonneg x]) hf
  have hR0_mem : MemLp R0 2 (volume.restrict U) := by
    have h1 : MemLp (fun x => ∑ m : Fin 3, x m * g m x) 2 (volume.restrict U) := by
      simpa [Finset.sum_apply] using memLp_finset_sum Finset.univ (fun m _ => (hmem_coord_mul m (g m) (hg m)).1)
    have h2 : MemLp (fun x => ∑ m : Fin 3, ∑ k : Fin 3, skewVec m x k * w k m x) 2 (volume.restrict U) := by
      have hinner : ∀ m : Fin 3, MemLp (fun x => ∑ k : Fin 3, skewVec m x k * w k m x) 2 (volume.restrict U) :=
        fun m => by simpa [Finset.sum_apply] using
          memLp_finset_sum Finset.univ (fun k _ => (hmem_skew_mul m k (w k m) (hw_mem k m)).1)
      simpa [Finset.sum_apply] using memLp_finset_sum Finset.univ (fun m _ => hinner m)
    exact (hmem_norm_sq_f.1.add (h1.const_mul 4)).add h2
  have hR0_bd : l2Norm U R0 ≤ cR0 * l2Norm U f := by
    have h1_mem : MemLp (fun x => ∑ m : Fin 3, x m * g m x) 2 (volume.restrict U) := by
      simpa [Finset.sum_apply] using memLp_finset_sum Finset.univ (fun m _ => (hmem_coord_mul m (g m) (hg m)).1)
    have h1_bd : l2Norm U (fun x => ∑ m : Fin 3, x m * g m x) ≤ 6 * r₂ ^ 2 * l2Norm U f := by
      calc l2Norm U (fun x => ∑ m : Fin 3, x m * g m x)
          ≤ ∑ m : Fin 3, l2Norm U (fun x => x m * g m x) :=
            l2Norm_sum_le Finset.univ (fun m _ => (hmem_coord_mul m (g m) (hg m)).1)
        _ ≤ ∑ m : Fin 3, (r₂ * (2 * r₂ * l2Norm U f)) :=
            Finset.sum_le_sum (fun m _ => (hmem_coord_mul m (g m) (hg m)).2.trans
              (mul_le_mul_of_nonneg_left (hg_bd m) hr₂.le))
        _ = 6 * r₂ ^ 2 * l2Norm U f := by simp; ring
    have h2_mem : MemLp (fun x => ∑ m : Fin 3, ∑ k : Fin 3, skewVec m x k * w k m x) 2 (volume.restrict U) := by
      have hinner : ∀ m : Fin 3, MemLp (fun x => ∑ k : Fin 3, skewVec m x k * w k m x) 2 (volume.restrict U) :=
        fun m => by simpa [Finset.sum_apply] using
          memLp_finset_sum Finset.univ (fun k _ => (hmem_skew_mul m k (w k m) (hw_mem k m)).1)
      simpa [Finset.sum_apply] using memLp_finset_sum Finset.univ (fun m _ => hinner m)
    have h2_bd : l2Norm U (fun x => ∑ m : Fin 3, ∑ k : Fin 3, skewVec m x k * w k m x) ≤
        63 * r₂ ^ 2 * l2Norm U f := by
      have hinner_m : ∀ m : Fin 3, MemLp (fun x => ∑ k : Fin 3, skewVec m x k * w k m x) 2 (volume.restrict U) :=
        fun m => by simpa [Finset.sum_apply] using
          memLp_finset_sum Finset.univ (fun k _ => (hmem_skew_mul m k (w k m) (hw_mem k m)).1)
      calc l2Norm U (fun x => ∑ m : Fin 3, ∑ k : Fin 3, skewVec m x k * w k m x)
          ≤ ∑ m : Fin 3, l2Norm U (fun x => ∑ k : Fin 3, skewVec m x k * w k m x) :=
            l2Norm_sum_le Finset.univ (fun m _ => hinner_m m)
        _ ≤ ∑ m : Fin 3, ∑ k : Fin 3, l2Norm U (fun x => skewVec m x k * w k m x) :=
            Finset.sum_le_sum (fun m _ =>
              l2Norm_sum_le Finset.univ (fun k _ => (hmem_skew_mul m k (w k m) (hw_mem k m)).1))
        _ ≤ ∑ _m : Fin 3, ∑ _k : Fin 3, (r₂ * (7 * r₂ * l2Norm U f)) :=
            Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun k _ =>
              (hmem_skew_mul m k (w k m) (hw_mem k m)).2.trans
                (mul_le_mul_of_nonneg_left (hw_bd k m) hr₂.le)))
        _ = 63 * r₂ ^ 2 * l2Norm U f := by simp; ring
    have h4_mem : MemLp (fun x => 4 * ∑ m : Fin 3, x m * g m x) 2 (volume.restrict U) :=
      h1_mem.const_mul 4
    have hA_mem : MemLp (fun x => ‖x‖ ^ 2 * f x + 4 * ∑ m : Fin 3, x m * g m x) 2
        (volume.restrict U) := hmem_norm_sq_f.1.add h4_mem
    have hle1 : l2Norm U R0 ≤
        l2Norm U (fun x => ‖x‖ ^ 2 * f x + 4 * ∑ m : Fin 3, x m * g m x) +
          l2Norm U (fun x => ∑ m : Fin 3, ∑ k : Fin 3, skewVec m x k * w k m x) :=
      l2Norm_add_le hA_mem h2_mem
    have hle2 : l2Norm U (fun x => ‖x‖ ^ 2 * f x + 4 * ∑ m : Fin 3, x m * g m x) ≤
        l2Norm U (fun x => ‖x‖ ^ 2 * f x) +
          l2Norm U (fun x => 4 * ∑ m : Fin 3, x m * g m x) :=
      l2Norm_add_le hmem_norm_sq_f.1 h4_mem
    have h4 : l2Norm U (fun x => 4 * ∑ m : Fin 3, x m * g m x) =
        4 * l2Norm U (fun x => ∑ m : Fin 3, x m * g m x) := by
      rw [l2Norm_smul 4 h1_mem, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hc : cR0 * l2Norm U f = r₂ ^ 2 * l2Norm U f + 4 * (6 * r₂ ^ 2 * l2Norm U f) +
        63 * r₂ ^ 2 * l2Norm U f := by simp only [cR0]; ring
    have h5 := hmem_norm_sq_f.2
    linarith [hle1, hle2, h4, h5, h1_bd, h2_bd, hc]
  have hR0_eq : ∀ θ : Space → ℝ, IsTestFunction U θ →
      (∫ x in U, (∑ m : Fin 3, x m * g m x) * radialDeriv θ x) = -(∫ x in U, R0 x * θ x) := by
    intro θ hθ
    have hpt : ∀ x : Space, (∑ m : Fin 3, x m * g m x) * radialDeriv θ x =
        (∑ m : Fin 3, g m x * partialDerivative m (fun y => ‖y‖ ^ 2 * θ y) x) -
        2 * (∑ m : Fin 3, x m * g m x) * θ x +
        ∑ m : Fin 3, ∑ k : Fin 3, g m x * (skewVec m x k * angDeriv k θ x) := by
      intro x
      have hm_eq : ∀ m : Fin 3, x m * g m x * radialDeriv θ x =
          g m x * partialDerivative m (fun y => ‖y‖ ^ 2 * θ y) x -
          2 * (x m * g m x) * θ x +
          ∑ k : Fin 3, g m x * (skewVec m x k * angDeriv k θ x) := by
        intro m
        rw [partialDerivative_mul m x (contDiff_norm_sq.differentiable (by simp) x)
          (hθ.1.differentiable (by simp) x), partialDerivative_norm_sq]
        have h := norm_sq_mul_partial_eq m θ x
        rw [← Finset.mul_sum]
        linear_combination -g m x * h
      rw [Finset.sum_mul]
      calc ∑ m : Fin 3, x m * g m x * radialDeriv θ x
          = ∑ m : Fin 3, (g m x * partialDerivative m (fun y => ‖y‖ ^ 2 * θ y) x -
              2 * (x m * g m x) * θ x +
              ∑ k : Fin 3, g m x * (skewVec m x k * angDeriv k θ x)) :=
            Finset.sum_congr rfl (fun m _ => hm_eq m)
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
              ← Finset.mul_sum]
    have htest_sq : IsTestFunction U (fun y => ‖y‖ ^ 2 * θ y) := tf_mul_contDiff contDiff_norm_sq hθ
    have h1 := hsol (fun y => ‖y‖ ^ 2 * θ y) htest_sq
    have h2 : ∀ m k : Fin 3,
        (∫ x in U, g m x * (skewVec m x k * angDeriv k θ x)) =
          -(∫ x in U, (w k m x * skewVec m x k + g m x * skewVec m (skewVec k x) k) * θ x) := by
      intro m k
      have h := ibp_angDeriv_mul_poly k (hg m) (hw_mem k m) (hw_eq k m) (contDiff_skewVec m k) hθ
      simp_rw [angDeriv_skewVec] at h
      exact h
    have hint1 : Integrable (fun x => ∑ m : Fin 3, g m x * partialDerivative m (fun y => ‖y‖ ^ 2 * θ y) x)
        (volume.restrict U) :=
      integrable_finset_sum Finset.univ (fun m _ =>
        integrable_mul_of_memLp (hg m) (tf_memLp (tf_partialDerivative m htest_sq)))
    have hint2 : Integrable (fun x => 2 * (∑ m : Fin 3, x m * g m x) * θ x) (volume.restrict U) := by
      have h1m0 : MemLp (fun x => ∑ m : Fin 3, x m * g m x) 2 (volume.restrict U) := by
        simpa [Finset.sum_apply] using memLp_finset_sum Finset.univ
          (fun m _ => (hmem_coord_mul m (g m) (hg m)).1)
      have h1m : MemLp (fun x => 2 * ∑ m : Fin 3, x m * g m x) 2 (volume.restrict U) :=
        h1m0.const_mul 2
      exact integrable_mul_of_memLp h1m (tf_memLp hθ)
    have hint3 : ∀ m k : Fin 3, Integrable (fun x => g m x * (skewVec m x k * angDeriv k θ x))
        (volume.restrict U) := by
      intro m k
      have hang_mem : MemLp (angDeriv k θ) 2 (volume.restrict U) := by
        unfold angDeriv
        simpa [Finset.sum_apply] using memLp_finset_sum Finset.univ (fun j _ =>
          tf_memLp (tf_mul_contDiff (contDiff_skewVec k j) (tf_partialDerivative j hθ)))
      exact integrable_mul_of_memLp (hg m) (hmem_skew_mul m k (angDeriv k θ) hang_mem).1
    have hint3_sum : Integrable (fun x => ∑ m : Fin 3, ∑ k : Fin 3, g m x * (skewVec m x k * angDeriv k θ x))
        (volume.restrict U) :=
      integrable_finset_sum Finset.univ (fun m _ =>
        integrable_finset_sum Finset.univ (fun k _ => hint3 m k))
    have hL : (∫ x in U, (∑ m : Fin 3, x m * g m x) * radialDeriv θ x) =
        (∫ x in U, ∑ m : Fin 3, g m x * partialDerivative m (fun y => ‖y‖ ^ 2 * θ y) x) -
        (∫ x in U, 2 * (∑ m : Fin 3, x m * g m x) * θ x) +
        ∑ m : Fin 3, ∑ k : Fin 3, ∫ x in U, g m x * (skewVec m x k * angDeriv k θ x) := by
      simp_rw [hpt]
      have hint12 : Integrable (fun x =>
          (∑ m : Fin 3, g m x * partialDerivative m (fun y => ‖y‖ ^ 2 * θ y) x) -
            2 * (∑ m : Fin 3, x m * g m x) * θ x) (volume.restrict U) := hint1.sub hint2
      rw [integral_add hint12 hint3_sum, integral_sub hint1 hint2,
        integral_finset_sum Finset.univ (fun m _ =>
          integrable_finset_sum Finset.univ (fun k _ => hint3 m k))]
      congr 1
      exact Finset.sum_congr rfl (fun m _ => integral_finset_sum Finset.univ (fun k _ => hint3 m k))
    rw [hL, h1]
    simp_rw [h2, Finset.sum_neg_distrib]
    have hint_w : ∀ m k : Fin 3, Integrable
        (fun x => (w k m x * skewVec m x k + g m x * skewVec m (skewVec k x) k) * θ x)
        (volume.restrict U) := by
      intro m k
      have hm1 : MemLp (fun x => w k m x * skewVec m x k) 2 (volume.restrict U) := by
        simpa [mul_comm] using (hmem_skew_mul m k (w k m) (hw_mem k m)).1
      have hm2 : MemLp (fun x => g m x * skewVec m (skewVec k x) k) 2 (volume.restrict U) := by
        have hcd : ContDiff ℝ ∞ (fun x : Space => skewVec m (skewVec k x) k) := by
          fin_cases m <;> fin_cases k <;> simp [skewVec] <;> fun_prop
        exact (memLp_mul_bounded hU_meas hr₂.le hcd.continuous.aestronglyMeasurable
          (fun x hx => by
            calc |skewVec m (skewVec k x) k| ≤ ‖skewVec m (skewVec k x)‖ := abs_apply_le_norm _ k
              _ ≤ ‖skewVec k x‖ := skewVec_norm_le m _
              _ ≤ ‖x‖ := skewVec_norm_le k x
              _ ≤ r₂ := hx.2.le) (hg m)).1 |> fun h => by simpa [mul_comm] using h
      exact integrable_mul_of_memLp (hm1.add hm2) (tf_memLp hθ)
    have hsum_int : ∑ m : Fin 3, ∑ k : Fin 3,
        (∫ x in U, (w k m x * skewVec m x k + g m x * skewVec m (skewVec k x) k) * θ x) =
        ∫ x in U, (∑ m : Fin 3, ∑ k : Fin 3,
          (w k m x * skewVec m x k + g m x * skewVec m (skewVec k x) k) * θ x) := by
      rw [integral_finset_sum Finset.univ (fun m _ =>
        integrable_finset_sum Finset.univ (fun k _ => hint_w m k))]
      exact Finset.sum_congr rfl (fun m _ =>
        (integral_finset_sum Finset.univ (fun k _ => hint_w m k)).symm)
    rw [hsum_int]
    have hint_f : Integrable (fun x => f x * (‖x‖ ^ 2 * θ x)) (volume.restrict U) :=
      integrable_mul_of_memLp hf (tf_memLp htest_sq)
    have hint_sum_all : Integrable (fun x => ∑ m : Fin 3, ∑ k : Fin 3,
        (w k m x * skewVec m x k + g m x * skewVec m (skewVec k x) k) * θ x) (volume.restrict U) :=
      integrable_finset_sum Finset.univ (fun m _ =>
        integrable_finset_sum Finset.univ (fun k _ => hint_w m k))
    have hcomb : -(∫ x in U, f x * (‖x‖ ^ 2 * θ x)) -
        (∫ x in U, 2 * (∑ m : Fin 3, x m * g m x) * θ x) +
        -(∫ x in U, ∑ m : Fin 3, ∑ k : Fin 3,
          (w k m x * skewVec m x k + g m x * skewVec m (skewVec k x) k) * θ x) =
        -(∫ x in U, (f x * (‖x‖ ^ 2 * θ x) + 2 * (∑ m : Fin 3, x m * g m x) * θ x +
          ∑ m : Fin 3, ∑ k : Fin 3,
            (w k m x * skewVec m x k + g m x * skewVec m (skewVec k x) k) * θ x)) := by
      have hint_f2 : Integrable (fun x => f x * (‖x‖ ^ 2 * θ x) +
          2 * (∑ m : Fin 3, x m * g m x) * θ x) (volume.restrict U) := hint_f.add hint2
      rw [integral_add hint_f2 hint_sum_all, integral_add hint_f hint2]; ring
    rw [hcomb]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have halg : ∑ m : Fin 3, ∑ k : Fin 3, g m x * skewVec m (skewVec k x) k =
        2 * ∑ m : Fin 3, x m * g m x := by
      simp_rw [← Finset.mul_sum, sum_angDeriv_skewVec, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun m _ => by ring)
    have halg2 : ∑ m : Fin 3, ∑ k : Fin 3,
        (w k m x * skewVec m x k + g m x * skewVec m (skewVec k x) k) * θ x =
        (∑ m : Fin 3, ∑ k : Fin 3, skewVec m x k * w k m x +
          2 * ∑ m : Fin 3, x m * g m x) * θ x := by
      rw [← halg, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    beta_reduce
    rw [halg2]
    simp only [R0]; ring
  exact ⟨hR0_mem, hR0_bd, hR0_eq⟩

lemma memLp_Q3_term {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {f : Space → ℝ} {g : Fin 3 → Space → ℝ} {w : Fin 3 → Fin 3 → Space → ℝ}
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict (annulus r₁ r₂)))
    (hg_bd : ∀ i, l2Norm (annulus r₁ r₂) (g i) ≤ 2 * r₂ * l2Norm (annulus r₁ r₂) f)
    (hw_mem : ∀ k i, MemLp (w k i) 2 (volume.restrict (annulus r₁ r₂)))
    (hw_bd : ∀ k i, l2Norm (annulus r₁ r₂) (w k i) ≤ 7 * r₂ * l2Norm (annulus r₁ r₂) f)
    (i m k : Fin 3) :
    MemLp (fun x => (w k m x * (x m * skewVec i x k) +
      g m x * angDeriv k (fun y => y m * skewVec i y k) x) / ‖x‖ ^ 2) 2
      (volume.restrict (annulus r₁ r₂)) ∧
    l2Norm (annulus r₁ r₂) (fun x => (w k m x * (x m * skewVec i x k) +
      g m x * angDeriv k (fun y => y m * skewVec i y k) x) / ‖x‖ ^ 2) ≤
      ((r₂ ^ 2 / r₁ ^ 2) * (7 * r₂) + (2 * r₂ ^ 2 / r₁ ^ 2) * (2 * r₂)) *
        l2Norm (annulus r₁ r₂) f := by
  set U := annulus r₁ r₂
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  have ha := memLp_div_norm_sq_mul hr₁ (h := fun x => x m * skewVec i x k) (sq_nonneg r₂)
    ((contDiff_coord m).continuous.mul (contDiff_skewVec i k).continuous)
    (fun x hx => by
      rw [abs_mul, sq]
      exact mul_le_mul ((abs_apply_le_norm x m).trans hx.2.le)
        (((abs_apply_le_norm _ k).trans (skewVec_norm_le i x)).trans hx.2.le)
        (abs_nonneg _) hr₂.le)
    (hw_mem k m)
  have hderiv_eq : ∀ x : Space, angDeriv k (fun y => y m * skewVec i y k) x =
      skewVec k x m * skewVec i x k + x m * skewVec i (skewVec k x) k := fun x => by
    rw [angDeriv_mul k x ((contDiff_coord m).differentiable (by simp) x)
      ((contDiff_skewVec i k).differentiable (by simp) x),
      angDeriv_coord, angDeriv_skewVec]
  have hb := memLp_div_norm_sq_mul hr₁
    (h := fun x => angDeriv k (fun y => y m * skewVec i y k) x)
    (show (0 : ℝ) ≤ 2 * r₂ ^ 2 by positivity)
    (by
      simp_rw [hderiv_eq]
      have hc1 := (contDiff_skewVec k m).continuous.mul (contDiff_skewVec i k).continuous
      have hc2 : Continuous (fun x : Space => x m * skewVec i (skewVec k x) k) := by
        refine (contDiff_coord m).continuous.mul ?_
        fin_cases i <;> fin_cases k <;> simp [skewVec] <;> fun_prop
      exact hc1.add hc2)
    (fun x hx => by
      rw [hderiv_eq x]
      have h1 : |skewVec k x m * skewVec i x k| ≤ r₂ ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul (((abs_apply_le_norm _ m).trans (skewVec_norm_le k x)).trans hx.2.le)
          (((abs_apply_le_norm _ k).trans (skewVec_norm_le i x)).trans hx.2.le)
          (abs_nonneg _) hr₂.le
      have h2 : |x m * skewVec i (skewVec k x) k| ≤ r₂ ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul ((abs_apply_le_norm x m).trans hx.2.le)
          ((((abs_apply_le_norm _ k).trans (skewVec_norm_le i _)).trans
            (skewVec_norm_le k x)).trans hx.2.le)
          (abs_nonneg _) hr₂.le
      linarith [abs_add_le (skewVec k x m * skewVec i x k) (x m * skewVec i (skewVec k x) k)])
    (hg m)
  have heq : (fun x => (w k m x * (x m * skewVec i x k) +
        g m x * angDeriv k (fun y => y m * skewVec i y k) x) / ‖x‖ ^ 2) =
      fun x => ((x m * skewVec i x k) / ‖x‖ ^ 2) * w k m x +
        (angDeriv k (fun y => y m * skewVec i y k) x / ‖x‖ ^ 2) * g m x := by
    ext x; ring
  rw [heq]
  refine ⟨ha.1.add hb.1, ?_⟩
  have h1 := l2Norm_add_le ha.1 hb.1
  have h2 := ha.2.trans (mul_le_mul_of_nonneg_left (hw_bd k m) (by positivity))
  have h3 := hb.2.trans (mul_le_mul_of_nonneg_left (hg_bd m) (by positivity))
  linarith

set_option maxHeartbeats 2000000 in
lemma step5B_Q {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {f R0 : Space → ℝ} {g : Fin 3 → Space → ℝ} {w : Fin 3 → Fin 3 → Space → ℝ}
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict (annulus r₁ r₂)))
    (hg_bd : ∀ i, l2Norm (annulus r₁ r₂) (g i) ≤ 2 * r₂ * l2Norm (annulus r₁ r₂) f)
    (hw_mem : ∀ k i, MemLp (w k i) 2 (volume.restrict (annulus r₁ r₂)))
    (hw_bd : ∀ k i, l2Norm (annulus r₁ r₂) (w k i) ≤ 7 * r₂ * l2Norm (annulus r₁ r₂) f)
    (hw_eq : ∀ k i φ, IsTestFunction (annulus r₁ r₂) φ →
      (∫ x in annulus r₁ r₂, g i x * angDeriv k φ x) =
        -(∫ x in annulus r₁ r₂, w k i x * φ x))
    (hR0_mem : MemLp R0 2 (volume.restrict (annulus r₁ r₂)))
    (hR0_bd : l2Norm (annulus r₁ r₂) R0 ≤
      (r₂ ^ 2 + 24 * r₂ ^ 2 + 63 * r₂ ^ 2) * l2Norm (annulus r₁ r₂) f)
    (hR0_eq : ∀ θ : Space → ℝ, IsTestFunction (annulus r₁ r₂) θ →
      (∫ x in annulus r₁ r₂, (∑ m : Fin 3, x m * g m x) * radialDeriv θ x) =
        -(∫ x in annulus r₁ r₂, R0 x * θ x)) :
    let Q : Fin 3 → Space → ℝ := fun i x =>
      (x i / ‖x‖ ^ 2) * R0 x - (x i / ‖x‖ ^ 2) * (∑ m : Fin 3, x m * g m x) -
        ∑ m : Fin 3, ∑ k : Fin 3,
          (w k m x * (x m * skewVec i x k) +
            g m x * angDeriv k (fun y => y m * skewVec i y k) x) / ‖x‖ ^ 2
    let cR0 : ℝ := r₂ ^ 2 + 24 * r₂ ^ 2 + 63 * r₂ ^ 2
    let cQ : ℝ := (r₂ / r₁ ^ 2) * cR0 + (r₂ / r₁ ^ 2) * (6 * r₂ ^ 2) +
        9 * (r₂ ^ 2 / r₁ ^ 2) * (7 * r₂) + 9 * (2 * r₂ ^ 2 / r₁ ^ 2) * (2 * r₂)
    (∀ i : Fin 3, MemLp (Q i) 2 (volume.restrict (annulus r₁ r₂)) ∧
      l2Norm (annulus r₁ r₂) (Q i) ≤ cQ * l2Norm (annulus r₁ r₂) f) ∧
    (∀ (i : Fin 3) (ψ : Space → ℝ), IsTestFunction (annulus r₁ r₂) ψ →
      (∫ x in annulus r₁ r₂, (∑ m : Fin 3, x m * g m x) * partialDerivative i ψ x) =
        -(∫ x in annulus r₁ r₂, Q i x * ψ x)) := by
  intro Q cR0 cQ
  set U := annulus r₁ r₂
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  have hU_meas : MeasurableSet U := measurableSet_annulus r₁ r₂
  have hmem_coord_mul : ∀ (m : Fin 3) (v : Space → ℝ), MemLp v 2 (volume.restrict U) →
      MemLp (fun x => x m * v x) 2 (volume.restrict U) ∧
        l2Norm U (fun x => x m * v x) ≤ r₂ * l2Norm U v := fun m _ hv => memLp_coord_mul hr₂ m hv
  have hmem_div_norm_sq : ∀ (h : Space → ℝ) (M : ℝ) (hM : 0 ≤ M),
      Continuous h → (∀ x ∈ U, |h x| ≤ M) →
      ∀ (v : Space → ℝ), MemLp v 2 (volume.restrict U) →
        MemLp (fun x => (h x / ‖x‖ ^ 2) * v x) 2 (volume.restrict U) ∧
          l2Norm U (fun x => (h x / ‖x‖ ^ 2) * v x) ≤ (M / r₁ ^ 2) * l2Norm U v :=
    fun _ _ hM hh hbdd _ hv => memLp_div_norm_sq_mul hr₁ hM hh hbdd hv
  have hQ_mem_bd : ∀ i : Fin 3, MemLp (Q i) 2 (volume.restrict U) ∧
      l2Norm U (Q i) ≤ cQ * l2Norm U f := by
    intro i
    have ht1 := hmem_div_norm_sq (fun x => x i) r₂ hr₂.le (contDiff_coord i).continuous
      (fun x hx => (abs_apply_le_norm x i).trans hx.2.le) R0 hR0_mem
    have hxg_mem : MemLp (fun x => ∑ m : Fin 3, x m * g m x) 2 (volume.restrict U) := by
      simpa [Finset.sum_apply] using memLp_finset_sum Finset.univ
        (fun m _ => (hmem_coord_mul m (g m) (hg m)).1)
    have hxg_bd : l2Norm U (fun x => ∑ m : Fin 3, x m * g m x) ≤ 6 * r₂ ^ 2 * l2Norm U f := by
      calc l2Norm U (fun x => ∑ m : Fin 3, x m * g m x)
          ≤ ∑ m : Fin 3, l2Norm U (fun x => x m * g m x) :=
            l2Norm_sum_le Finset.univ (fun m _ => (hmem_coord_mul m (g m) (hg m)).1)
        _ ≤ ∑ _m : Fin 3, (r₂ * (2 * r₂ * l2Norm U f)) :=
            Finset.sum_le_sum (fun m _ => (hmem_coord_mul m (g m) (hg m)).2.trans
              (mul_le_mul_of_nonneg_left (hg_bd m) hr₂.le))
        _ = 6 * r₂ ^ 2 * l2Norm U f := by simp; ring
    have ht2 := hmem_div_norm_sq (fun x => x i) r₂ hr₂.le (contDiff_coord i).continuous
      (fun x hx => (abs_apply_le_norm x i).trans hx.2.le) _ hxg_mem
    have ht3_item := fun m k => memLp_Q3_term hr₁ hr hg hg_bd hw_mem hw_bd i m k
    have ht3_mem : MemLp (fun x => ∑ m : Fin 3, ∑ k : Fin 3,
        (w k m x * (x m * skewVec i x k) +
          g m x * angDeriv k (fun y => y m * skewVec i y k) x) / ‖x‖ ^ 2) 2 (volume.restrict U) := by
      have hin : ∀ m : Fin 3, MemLp (fun x => ∑ k : Fin 3,
          (w k m x * (x m * skewVec i x k) +
            g m x * angDeriv k (fun y => y m * skewVec i y k) x) / ‖x‖ ^ 2) 2 (volume.restrict U) :=
        fun m => by simpa [Finset.sum_apply] using
          memLp_finset_sum Finset.univ (fun k _ => (ht3_item m k).1)
      simpa [Finset.sum_apply] using memLp_finset_sum Finset.univ (fun m _ => hin m)
    refine ⟨(ht1.1.sub ht2.1).sub ht3_mem, ?_⟩
    have hbd1 := ht1.2.trans (mul_le_mul_of_nonneg_left hR0_bd (by positivity))
    have hbd2 := ht2.2.trans (mul_le_mul_of_nonneg_left hxg_bd (by positivity))
    have hbd3 : l2Norm U (fun x => ∑ m : Fin 3, ∑ k : Fin 3,
        (w k m x * (x m * skewVec i x k) +
          g m x * angDeriv k (fun y => y m * skewVec i y k) x) / ‖x‖ ^ 2) ≤
        9 * ((r₂ ^ 2 / r₁ ^ 2) * (7 * r₂) + (2 * r₂ ^ 2 / r₁ ^ 2) * (2 * r₂)) * l2Norm U f := by
      have hin : ∀ m : Fin 3, MemLp (fun x => ∑ k : Fin 3,
          (w k m x * (x m * skewVec i x k) +
            g m x * angDeriv k (fun y => y m * skewVec i y k) x) / ‖x‖ ^ 2) 2 (volume.restrict U) :=
        fun m => by simpa [Finset.sum_apply] using
          memLp_finset_sum Finset.univ (fun k _ => (ht3_item m k).1)
      calc l2Norm U _ ≤ ∑ m : Fin 3, l2Norm U (fun x => ∑ k : Fin 3, _) :=
            l2Norm_sum_le Finset.univ (fun m _ => hin m)
        _ ≤ ∑ m : Fin 3, ∑ k : Fin 3, l2Norm U _ :=
            Finset.sum_le_sum (fun m _ => l2Norm_sum_le Finset.univ (fun k _ => (ht3_item m k).1))
        _ ≤ ∑ _m : Fin 3, ∑ _k : Fin 3,
              (((r₂ ^ 2 / r₁ ^ 2) * (7 * r₂) + (2 * r₂ ^ 2 / r₁ ^ 2) * (2 * r₂)) * l2Norm U f) :=
            Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun k _ => (ht3_item m k).2))
        _ = _ := by simp; ring
    have hle1 : l2Norm U (Q i) ≤
        l2Norm U (fun x => (x i / ‖x‖ ^ 2) * R0 x - (x i / ‖x‖ ^ 2) * (∑ m : Fin 3, x m * g m x)) +
        l2Norm U (fun x => ∑ m : Fin 3, ∑ k : Fin 3,
          (w k m x * (x m * skewVec i x k) +
            g m x * angDeriv k (fun y => y m * skewVec i y k) x) / ‖x‖ ^ 2) :=
      l2Norm_sub_le (ht1.1.sub ht2.1) ht3_mem
    have hle2 := l2Norm_sub_le ht1.1 ht2.1
    have hcq : cQ * l2Norm U f = (r₂ / r₁ ^ 2) * ((r₂ ^ 2 + 24 * r₂ ^ 2 + 63 * r₂ ^ 2) * l2Norm U f) +
        (r₂ / r₁ ^ 2) * (6 * r₂ ^ 2 * l2Norm U f) +
        9 * ((r₂ ^ 2 / r₁ ^ 2) * (7 * r₂) + (2 * r₂ ^ 2 / r₁ ^ 2) * (2 * r₂)) * l2Norm U f := by
      simp only [cQ, cR0]; ring
    linarith
  have hQ_eq : ∀ (i : Fin 3) (ψ : Space → ℝ), IsTestFunction U ψ →
      (∫ x in U, (∑ m : Fin 3, x m * g m x) * partialDerivative i ψ x) = -(∫ x in U, Q i x * ψ x) := by
    intro i ψ hψ
    let θ : Space → ℝ := fun x => (x i * ψ x) / ‖x‖ ^ 2
    have hθ : IsTestFunction U θ := tf_div_norm_sq hr₁ (tf_mul_contDiff (contDiff_coord i) hψ)
    have hrad_pt : ∀ x ∈ U, (x i / ‖x‖ ^ 2) * radialDeriv ψ x = radialDeriv θ x + θ x := by
      intro x hx
      have hnx : ‖x‖ ≠ 0 := (lt_trans hr₁ hx.1).ne'
      have hdiv : DifferentiableAt ℝ (fun y : Space => y i / ‖y‖ ^ 2) x :=
        ((contDiff_coord i).contDiffAt.div contDiff_norm_sq.contDiffAt
          (pow_ne_zero 2 hnx)).differentiableAt (by simp)
      have heq : θ = fun y => (y i / ‖y‖ ^ 2) * ψ y := by ext y; simp [θ]; ring
      rw [heq, radialDeriv_mul x hdiv (hψ.1.differentiable (by simp) x),
        radialDeriv_coord_div_norm_sq i hnx]
      ring
    have hpt : ∀ x ∈ U, (∑ m : Fin 3, x m * g m x) * partialDerivative i ψ x =
        (∑ m : Fin 3, x m * g m x) * radialDeriv θ x +
        (∑ m : Fin 3, x m * g m x) * θ x -
        ∑ m : Fin 3, ∑ k : Fin 3, g m x * (((x m * skewVec i x k) / ‖x‖ ^ 2) * angDeriv k ψ x) := by
      intro x hx
      have hnx : ‖x‖ ≠ 0 := (lt_trans hr₁ hx.1).ne'
      rw [partial_eq_radial_sub_ang i ψ hnx, hrad_pt x hx, mul_sub, mul_add]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_); ring
    have h1 := hR0_eq θ hθ
    have h2 : ∀ m k : Fin 3,
        (∫ x in U, g m x * (((x m * skewVec i x k) / ‖x‖ ^ 2) * angDeriv k ψ x)) =
          -(∫ x in U, ((w k m x * (x m * skewVec i x k) +
            g m x * angDeriv k (fun y => y m * skewVec i y k) x) / ‖x‖ ^ 2) * ψ x) :=
      fun m k => ibp_angDeriv_mul_div_norm_sq hr₁ k (hg m) (hw_mem k m) (hw_eq k m)
        ((contDiff_coord m).mul (contDiff_skewVec i k)) hψ
    have hxg_mem : MemLp (fun x => ∑ m : Fin 3, x m * g m x) 2 (volume.restrict U) := by
      simpa [Finset.sum_apply] using memLp_finset_sum Finset.univ
        (fun m _ => (hmem_coord_mul m (g m) (hg m)).1)
    have hint1 : Integrable (fun x => (∑ m : Fin 3, x m * g m x) * radialDeriv θ x)
        (volume.restrict U) := by
      have hm : MemLp (radialDeriv θ) 2 (volume.restrict U) := by
        unfold radialDeriv
        simpa [Finset.sum_apply] using memLp_finset_sum Finset.univ (fun m _ =>
          (tf_memLp (tf_mul_contDiff (contDiff_coord m) (tf_partialDerivative m hθ))))
      exact integrable_mul_of_memLp hxg_mem hm
    have hint2 : Integrable (fun x => (∑ m : Fin 3, x m * g m x) * θ x) (volume.restrict U) :=
      integrable_mul_of_memLp hxg_mem (tf_memLp hθ)
    have hint3 : ∀ m k : Fin 3,
        Integrable (fun x => g m x * (((x m * skewVec i x k) / ‖x‖ ^ 2) * angDeriv k ψ x))
          (volume.restrict U) := by
      intro m k
      have hm : MemLp (fun x => ((x m * skewVec i x k) / ‖x‖ ^ 2) * angDeriv k ψ x) 2
          (volume.restrict U) := by
        have hang_mem : MemLp (angDeriv k ψ) 2 (volume.restrict U) := by
          unfold angDeriv
          simpa [Finset.sum_apply] using memLp_finset_sum Finset.univ (fun j _ =>
            (tf_memLp (tf_mul_contDiff (contDiff_skewVec k j) (tf_partialDerivative j hψ))))
        exact (hmem_div_norm_sq (fun x => x m * skewVec i x k) (r₂ ^ 2) (sq_nonneg r₂)
          ((contDiff_coord m).continuous.mul (contDiff_skewVec i k).continuous)
          (fun x hx => by
            rw [abs_mul, sq]
            exact mul_le_mul ((abs_apply_le_norm x m).trans hx.2.le)
              (((abs_apply_le_norm _ k).trans (skewVec_norm_le i x)).trans hx.2.le)
              (abs_nonneg _) hr₂.le) (angDeriv k ψ) hang_mem).1
      exact integrable_mul_of_memLp (hg m) hm
    have hint3_sum : Integrable (fun x => ∑ m : Fin 3, ∑ k : Fin 3,
        g m x * (((x m * skewVec i x k) / ‖x‖ ^ 2) * angDeriv k ψ x)) (volume.restrict U) :=
      integrable_finset_sum Finset.univ (fun m _ =>
        integrable_finset_sum Finset.univ (fun k _ => hint3 m k))
    have hL : (∫ x in U, (∑ m : Fin 3, x m * g m x) * partialDerivative i ψ x) =
        (∫ x in U, (∑ m : Fin 3, x m * g m x) * radialDeriv θ x) +
        (∫ x in U, (∑ m : Fin 3, x m * g m x) * θ x) -
        ∑ m : Fin 3, ∑ k : Fin 3,
          ∫ x in U, g m x * (((x m * skewVec i x k) / ‖x‖ ^ 2) * angDeriv k ψ x) := by
      have hadd12 : Integrable (fun x => (∑ m : Fin 3, x m * g m x) * radialDeriv θ x +
          (∑ m : Fin 3, x m * g m x) * θ x) (volume.restrict U) := hint1.add hint2
      rw [setIntegral_congr_fun hU_meas hpt, integral_sub hadd12 hint3_sum,
        integral_add hint1 hint2,
        integral_finset_sum Finset.univ (fun m _ =>
          integrable_finset_sum Finset.univ (fun k _ => hint3 m k))]
      congr 1
      exact Finset.sum_congr rfl (fun m _ => integral_finset_sum Finset.univ (fun k _ => hint3 m k))
    rw [hL, h1]
    simp_rw [h2, Finset.sum_neg_distrib, sub_neg_eq_add]
    have hint_R0 : Integrable (fun x => R0 x * θ x) (volume.restrict U) :=
      integrable_mul_of_memLp hR0_mem (tf_memLp hθ)
    have hint_Q3 : ∀ m k : Fin 3, Integrable (fun x =>
        ((w k m x * (x m * skewVec i x k) +
          g m x * angDeriv k (fun y => y m * skewVec i y k) x) / ‖x‖ ^ 2) * ψ x)
        (volume.restrict U) := fun m k =>
      integrable_mul_of_memLp (memLp_Q3_term hr₁ hr hg hg_bd hw_mem hw_bd i m k).1 (tf_memLp hψ)
    have hint_Q3_sum : Integrable (fun x => ∑ m : Fin 3, ∑ k : Fin 3,
        ((w k m x * (x m * skewVec i x k) +
          g m x * angDeriv k (fun y => y m * skewVec i y k) x) / ‖x‖ ^ 2) * ψ x)
        (volume.restrict U) :=
      integrable_finset_sum Finset.univ (fun m _ =>
        integrable_finset_sum Finset.univ (fun k _ => hint_Q3 m k))
    have hsum3 : ∑ m : Fin 3, ∑ k : Fin 3, ∫ x in U,
        ((w k m x * (x m * skewVec i x k) +
          g m x * angDeriv k (fun y => y m * skewVec i y k) x) / ‖x‖ ^ 2) * ψ x =
        ∫ x in U, ∑ m : Fin 3, ∑ k : Fin 3,
          ((w k m x * (x m * skewVec i x k) +
            g m x * angDeriv k (fun y => y m * skewVec i y k) x) / ‖x‖ ^ 2) * ψ x := by
      rw [integral_finset_sum Finset.univ (fun m _ =>
        integrable_finset_sum Finset.univ (fun k _ => hint_Q3 m k))]
      exact Finset.sum_congr rfl (fun m _ =>
        (integral_finset_sum Finset.univ (fun k _ => hint_Q3 m k)).symm)
    rw [hsum3]
    have hcomb : -(∫ x in U, R0 x * θ x) + (∫ x in U, (∑ m : Fin 3, x m * g m x) * θ x) +
        (∫ x in U, ∑ m : Fin 3, ∑ k : Fin 3,
          ((w k m x * (x m * skewVec i x k) +
            g m x * angDeriv k (fun y => y m * skewVec i y k) x) / ‖x‖ ^ 2) * ψ x) =
        -(∫ x in U, (R0 x * θ x - (∑ m : Fin 3, x m * g m x) * θ x -
          ∑ m : Fin 3, ∑ k : Fin 3,
            ((w k m x * (x m * skewVec i x k) +
              g m x * angDeriv k (fun y => y m * skewVec i y k) x) / ‖x‖ ^ 2) * ψ x)) := by
      have hsub12 : Integrable (fun x => R0 x * θ x - (∑ m : Fin 3, x m * g m x) * θ x)
          (volume.restrict U) := hint_R0.sub hint2
      rw [integral_sub hsub12 hint_Q3_sum, integral_sub hint_R0 hint2]; ring
    rw [hcomb]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Q, θ, sub_mul, Finset.sum_mul, Finset.mul_sum]
    have h1 : ∀ m, x i / ‖x‖ ^ 2 * (x m * g m x) * ψ x = x m * g m x * (x i * ψ x / ‖x‖ ^ 2) :=
      fun _ => by ring
    simp_rw [h1]
    ring
  exact ⟨hQ_mem_bd, hQ_eq⟩

lemma continuous_skewVec_skewVec (j k : Fin 3) :
    Continuous (fun x : Space => skewVec j (skewVec k x) k) := by
  fin_cases j <;> fin_cases k <;> simp [skewVec] <;> fun_prop

lemma differentiableAt_coord_div_norm_sq (i : Fin 3) {x : Space} (hx : ‖x‖ ≠ 0) :
    DifferentiableAt ℝ (fun y : Space => y i / ‖y‖ ^ 2) x :=
  ((contDiff_coord i).contDiffAt.div contDiff_norm_sq.contDiffAt
    (pow_ne_zero 2 hx)).differentiableAt (by simp)

lemma step5C_radial {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {u : Space → ℝ} {g Q : Fin 3 → Space → ℝ}
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict (annulus r₁ r₂)))
    (hg_weak : ∀ i, HasWeakPartial (annulus r₁ r₂) u (g i) i)
    (hQ_mem : ∀ i, MemLp (Q i) 2 (volume.restrict (annulus r₁ r₂)))
    (hQ_eq : ∀ (i : Fin 3) (ψ : Space → ℝ), IsTestFunction (annulus r₁ r₂) ψ →
      (∫ x in annulus r₁ r₂, (∑ m : Fin 3, x m * g m x) * partialDerivative i ψ x) =
        -(∫ x in annulus r₁ r₂, Q i x * ψ x))
    (i : Fin 3) {ψ : Space → ℝ} (hψ : IsTestFunction (annulus r₁ r₂) ψ) :
    (∫ x in annulus r₁ r₂, g i x * radialDeriv ψ x) =
      -(∫ x in annulus r₁ r₂, (Q i x + 2 * g i x) * ψ x) := by
  set U := annulus r₁ r₂
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  have hmem_coord_mul : ∀ (m : Fin 3) (v : Space → ℝ), MemLp v 2 (volume.restrict U) →
      MemLp (fun x => x m * v x) 2 (volume.restrict U) ∧
        l2Norm U (fun x => x m * v x) ≤ r₂ * l2Norm U v := fun m _ hv => memLp_coord_mul hr₂ m hv
  have hpt : ∀ x : Space, g i x * radialDeriv ψ x =
      (∑ m : Fin 3, g i x * partialDerivative m (fun y => y m * ψ y) x) - 3 * (g i x * ψ x) := by
    intro x
    unfold radialDeriv
    rw [Finset.mul_sum]
    have hm : ∀ m : Fin 3, g i x * partialDerivative m (fun y => y m * ψ y) x =
        g i x * ψ x + g i x * (x m * partialDerivative m ψ x) := fun m => by
      have hcm : DifferentiableAt ℝ (fun y : Space => y m) x :=
        (contDiff_coord m).differentiable (by simp) x
      rw [partialDerivative_mul m x hcm (hψ.1.differentiable (by simp) x), partialDerivative_coord]
      simp; ring
    simp_rw [hm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hint_m : ∀ m : Fin 3, Integrable (fun x => g i x * partialDerivative m (fun y => y m * ψ y) x)
      (volume.restrict U) := fun m =>
    integrable_mul_of_memLp (hg i) (tf_memLp (tf_partialDerivative m (tf_mul_contDiff (contDiff_coord m) hψ)))
  have hint_gψ : Integrable (fun x => 3 * (g i x * ψ x)) (volume.restrict U) :=
    (integrable_mul_of_memLp (hg i) (tf_memLp hψ)).const_mul 3
  have h1 : (∫ x in U, g i x * radialDeriv ψ x) =
      (∑ m : Fin 3, ∫ x in U, g i x * partialDerivative m (fun y => y m * ψ y) x) -
      3 * (∫ x in U, g i x * ψ x) := by
    simp_rw [hpt]
    rw [integral_sub (integrable_finset_sum Finset.univ fun m _ => hint_m m) hint_gψ,
      integral_finset_sum Finset.univ (fun m _ => hint_m m), integral_const_mul]
  have hsym : ∀ m : Fin 3,
      (∫ x in U, g i x * partialDerivative m (fun y => y m * ψ y) x) =
        ∫ x in U, g m x * partialDerivative i (fun y => y m * ψ y) x := fun m =>
    weak_grad_symm hg_weak i m (tf_mul_contDiff (contDiff_coord m) hψ)
  have h2 : ∑ m : Fin 3, ∫ x in U, g m x * partialDerivative i (fun y => y m * ψ y) x =
      (∫ x in U, g i x * ψ x) + (∫ x in U, (∑ m : Fin 3, x m * g m x) * partialDerivative i ψ x) := by
    have hpt2 : ∀ x : Space,
        ∑ m : Fin 3, g m x * partialDerivative i (fun y => y m * ψ y) x =
          g i x * ψ x + (∑ m : Fin 3, x m * g m x) * partialDerivative i ψ x := by
      intro x
      have hm : ∀ m : Fin 3, g m x * partialDerivative i (fun y => y m * ψ y) x =
          (if i = m then g m x * ψ x else 0) + (x m * g m x) * partialDerivative i ψ x := fun m => by
        have hcm : DifferentiableAt ℝ (fun y : Space => y m) x :=
          (contDiff_coord m).differentiable (by simp) x
        rw [partialDerivative_mul i x hcm (hψ.1.differentiable (by simp) x), partialDerivative_coord]
        split_ifs <;> ring
      simp [hm, Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.sum_mul]
    have hint_m2 : ∀ m : Fin 3, Integrable (fun x => g m x * partialDerivative i (fun y => y m * ψ y) x)
        (volume.restrict U) := fun m =>
      integrable_mul_of_memLp (hg m) (tf_memLp (tf_partialDerivative i (tf_mul_contDiff (contDiff_coord m) hψ)))
    rw [← integral_finset_sum Finset.univ (fun m _ => hint_m2 m)]
    simp_rw [hpt2]
    have hxg_mem : MemLp (fun x => ∑ m : Fin 3, x m * g m x) 2 (volume.restrict U) := by
      simpa [Finset.sum_apply] using memLp_finset_sum Finset.univ
        (fun m _ => (hmem_coord_mul m (g m) (hg m)).1)
    rw [integral_add (integrable_mul_of_memLp (hg i) (tf_memLp hψ))
      (integrable_mul_of_memLp hxg_mem (tf_memLp (tf_partialDerivative i hψ)))]
  rw [h1]
  simp_rw [hsym]
  rw [h2, hQ_eq i ψ hψ]
  have hint_Q := integrable_mul_of_memLp (hQ_mem i) (tf_memLp hψ)
  have hint_g := integrable_mul_of_memLp (hg i) (tf_memLp hψ)
  have hcomb : (∫ x in U, g i x * ψ x) + -(∫ x in U, Q i x * ψ x) - 3 * (∫ x in U, g i x * ψ x) =
      -((∫ x in U, Q i x * ψ x) + 2 * (∫ x in U, g i x * ψ x)) := by ring
  rw [hcomb, ← integral_const_mul, ← integral_add hint_Q (hint_g.const_mul 2)]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun x => ?_); ring

set_option maxHeartbeats 2000000 in
lemma main_proof : type_of% @OMA.S_mo_388876.main := by
  intro r₁ r₂ hr₁ hr
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  let cR0 : ℝ := r₂ ^ 2 + 24 * r₂ ^ 2 + 63 * r₂ ^ 2
  let cQ : ℝ := (r₂ / r₁ ^ 2) * cR0 + (r₂ / r₁ ^ 2) * (6 * r₂ ^ 2) +
      9 * (r₂ ^ 2 / r₁ ^ 2) * (7 * r₂) + 9 * (2 * r₂ ^ 2 / r₁ ^ 2) * (2 * r₂)
  let cH : ℝ := (r₂ / r₁ ^ 2) * (cQ + 2 * r₂) + 3 * (r₂ / r₁ ^ 2) * (7 * r₂) +
      3 * (r₂ / r₁ ^ 2) * (2 * r₂)
  let C : ℝ := Real.sqrt ((4 * r₂ ^ 2) ^ 2 + 3 * (2 * r₂) ^ 2 + 9 * cH ^ 2) + 1
  refine ⟨C, by positivity, ?_⟩
  intro u f g hH10 hf hsol
  set U := annulus r₁ r₂
  have hU_meas : MeasurableSet U := measurableSet_annulus r₁ r₂
  have hu : MemLp u 2 (volume.restrict U) := hH10.1
  have hg : ∀ i, MemLp (g i) 2 (volume.restrict U) := fun i => (hH10.2.1 i).1
  have hg_weak : ∀ i, HasWeakPartial U u (g i) i := fun i => (hH10.2.1 i).2
  have ⟨_, hu_bd, hg_bd⟩ := h1_energy_bound hr₁ hr hH10 hf hsol
  have hw_ex : ∀ k i : Fin 3, ∃ w : Space → ℝ, MemLp w 2 (volume.restrict U) ∧
      l2Norm U w ≤ 7 * r₂ * l2Norm U f ∧
      ∀ φ, IsTestFunction U φ →
        (∫ x in U, g i x * angDeriv k φ x) = -(∫ x in U, w x * φ x) :=
    fun k i => exists_weak_angDeriv hr₁ hr hH10 hf hsol k i
  choose w hw_mem hw_bd hw_eq using hw_ex
  have hmem_coord_mul : ∀ (m : Fin 3) (v : Space → ℝ), MemLp v 2 (volume.restrict U) →
      MemLp (fun x => x m * v x) 2 (volume.restrict U) ∧
        l2Norm U (fun x => x m * v x) ≤ r₂ * l2Norm U v := fun m _ hv => memLp_coord_mul hr₂ m hv
  have hmem_div_norm_sq : ∀ (h : Space → ℝ) (M : ℝ) (hM : 0 ≤ M),
      Continuous h → (∀ x ∈ U, |h x| ≤ M) →
      ∀ (v : Space → ℝ), MemLp v 2 (volume.restrict U) →
        MemLp (fun x => (h x / ‖x‖ ^ 2) * v x) 2 (volume.restrict U) ∧
          l2Norm U (fun x => (h x / ‖x‖ ^ 2) * v x) ≤ (M / r₁ ^ 2) * l2Norm U v :=
    fun _ _ hM hh hbdd _ hv => memLp_div_norm_sq_mul hr₁ hM hh hbdd hv
  let R0 : Space → ℝ := fun x =>
    ‖x‖ ^ 2 * f x + 4 * (∑ m : Fin 3, x m * g m x) +
      ∑ m : Fin 3, ∑ k : Fin 3, skewVec m x k * w k m x
  have ⟨hR0_mem, hR0_bd, hR0_eq⟩ := step5A_R0 hr₁ hr hf hg hg_bd hsol hw_mem hw_bd hw_eq
  let Q : Fin 3 → Space → ℝ := fun i x =>
    (x i / ‖x‖ ^ 2) * R0 x - (x i / ‖x‖ ^ 2) * (∑ m : Fin 3, x m * g m x) -
      ∑ m : Fin 3, ∑ k : Fin 3,
        (w k m x * (x m * skewVec i x k) +
          g m x * angDeriv k (fun y => y m * skewVec i y k) x) / ‖x‖ ^ 2
  have ⟨hQ_mem_bd, hQ_eq⟩ := step5B_Q hr₁ hr hg hg_bd hw_mem hw_bd hw_eq hR0_mem hR0_bd hR0_eq
  -- Step 5C: ∫ g_i (x · ∇ ψ) = -∫ (Q_i + 2 g_i) ψ
  have hC : ∀ (i : Fin 3) (ψ : Space → ℝ), IsTestFunction U ψ →
      (∫ x in U, g i x * radialDeriv ψ x) = -(∫ x in U, (Q i x + 2 * g i x) * ψ x) :=
    fun i _ hψ => step5C_radial hr₁ hr hg hg_weak (fun j => (hQ_mem_bd j).1) hQ_eq i hψ
  -- Step 5D: Define the explicit weak Hessian H i j
  let H : Fin 3 → Fin 3 → Space → ℝ := fun i j x =>
    (x j / ‖x‖ ^ 2) * (Q i x + g i x) -
      ∑ k : Fin 3, (w k i x * skewVec j x k + g i x * skewVec j (skewVec k x) k) / ‖x‖ ^ 2
  have hH_mem_bd : ∀ i j : Fin 3, MemLp (H i j) 2 (volume.restrict U) ∧
      l2Norm U (H i j) ≤ cH * l2Norm U f := by
    intro i j
    have ht1 := hmem_div_norm_sq (fun x => x j) r₂ hr₂.le (contDiff_coord j).continuous
      (fun x hx => (abs_apply_le_norm x j).trans hx.2.le)
      (fun x => Q i x + g i x) ((hQ_mem_bd i).1.add (hg i))
    have ht2_item : ∀ k : Fin 3,
        MemLp (fun x => (w k i x * skewVec j x k + g i x * skewVec j (skewVec k x) k) / ‖x‖ ^ 2)
          2 (volume.restrict U) ∧
        l2Norm U (fun x => (w k i x * skewVec j x k + g i x * skewVec j (skewVec k x) k) / ‖x‖ ^ 2) ≤
          ((r₂ / r₁ ^ 2) * (7 * r₂) + (r₂ / r₁ ^ 2) * (2 * r₂)) * l2Norm U f := by
      intro k
      have ha := hmem_div_norm_sq (fun x => skewVec j x k) r₂ hr₂.le
        (contDiff_skewVec j k).continuous
        (fun x hx => ((abs_apply_le_norm _ k).trans (skewVec_norm_le j x)).trans hx.2.le)
        (w k i) (hw_mem k i)
      have hb := hmem_div_norm_sq (fun x => skewVec j (skewVec k x) k) r₂ hr₂.le
        (continuous_skewVec_skewVec j k)
        (fun x hx => (((abs_apply_le_norm _ k).trans (skewVec_norm_le j _)).trans
          (skewVec_norm_le k x)).trans hx.2.le)
        (g i) (hg i)
      have heq : (fun x => (w k i x * skewVec j x k + g i x * skewVec j (skewVec k x) k) / ‖x‖ ^ 2) =
          fun x => (skewVec j x k / ‖x‖ ^ 2) * w k i x +
            (skewVec j (skewVec k x) k / ‖x‖ ^ 2) * g i x := by ext x; ring
      rw [heq]
      refine ⟨ha.1.add hb.1, ?_⟩
      have h1 := l2Norm_add_le ha.1 hb.1
      have h2 := ha.2.trans (mul_le_mul_of_nonneg_left (hw_bd k i) (by positivity))
      have h3 := hb.2.trans (mul_le_mul_of_nonneg_left (hg_bd i) (by positivity))
      linarith
    have ht2_mem : MemLp (fun x => ∑ k : Fin 3,
        (w k i x * skewVec j x k + g i x * skewVec j (skewVec k x) k) / ‖x‖ ^ 2) 2
        (volume.restrict U) := by
      simpa [Finset.sum_apply] using memLp_finset_sum Finset.univ (fun k _ => (ht2_item k).1)
    refine ⟨ht1.1.sub ht2_mem, ?_⟩
    have hbd1 : l2Norm U (fun x => (x j / ‖x‖ ^ 2) * (Q i x + g i x)) ≤
        (r₂ / r₁ ^ 2) * (cQ + 2 * r₂) * l2Norm U f := by
      have hQg := (l2Norm_add_le (hQ_mem_bd i).1 (hg i)).trans (add_le_add (hQ_mem_bd i).2 (hg_bd i))
      have h := ht1.2.trans (mul_le_mul_of_nonneg_left hQg (by positivity))
      linarith
    have hbd2 : l2Norm U (fun x => ∑ k : Fin 3,
        (w k i x * skewVec j x k + g i x * skewVec j (skewVec k x) k) / ‖x‖ ^ 2) ≤
        3 * ((r₂ / r₁ ^ 2) * (7 * r₂) + (r₂ / r₁ ^ 2) * (2 * r₂)) * l2Norm U f := by
      calc l2Norm U _ ≤ ∑ k : Fin 3, l2Norm U _ :=
            l2Norm_sum_le Finset.univ (fun k _ => (ht2_item k).1)
        _ ≤ ∑ _k : Fin 3, (((r₂ / r₁ ^ 2) * (7 * r₂) + (r₂ / r₁ ^ 2) * (2 * r₂)) * l2Norm U f) :=
            Finset.sum_le_sum (fun k _ => (ht2_item k).2)
        _ = _ := by simp; ring
    have hch : cH * l2Norm U f = (r₂ / r₁ ^ 2) * (cQ + 2 * r₂) * l2Norm U f +
        3 * ((r₂ / r₁ ^ 2) * (7 * r₂) + (r₂ / r₁ ^ 2) * (2 * r₂)) * l2Norm U f := by
      simp only [cH]; ring
    have hleH : l2Norm U (H i j) ≤
        l2Norm U (fun x => (x j / ‖x‖ ^ 2) * (Q i x + g i x)) +
        l2Norm U (fun x => ∑ k : Fin 3,
          (w k i x * skewVec j x k + g i x * skewVec j (skewVec k x) k) / ‖x‖ ^ 2) :=
      l2Norm_sub_le ht1.1 ht2_mem
    linarith [hleH, hbd1, hbd2, hch]
  have hH_weak : ∀ i j : Fin 3, HasWeakPartial U (g i) (H i j) j := by
    intro i j φ hφ
    let ψ : Space → ℝ := fun x => (x j * φ x) / ‖x‖ ^ 2
    have hψ : IsTestFunction U ψ := tf_div_norm_sq hr₁ (tf_mul_contDiff (contDiff_coord j) hφ)
    have hrad_pt : ∀ x ∈ U, (x j / ‖x‖ ^ 2) * radialDeriv φ x = radialDeriv ψ x + ψ x := by
      intro x hx
      have hnx : ‖x‖ ≠ 0 := (lt_trans hr₁ hx.1).ne'
      have hdiv : DifferentiableAt ℝ (fun y : Space => y j / ‖y‖ ^ 2) x :=
        differentiableAt_coord_div_norm_sq j hnx
      have heq : ψ = fun y => (y j / ‖y‖ ^ 2) * φ y := by ext y; simp [ψ]; ring
      rw [heq, radialDeriv_mul x hdiv (hφ.1.differentiable (by simp) x),
        radialDeriv_coord_div_norm_sq j hnx]
      ring
    have hpt : ∀ x ∈ U, g i x * partialDerivative j φ x =
        g i x * radialDeriv ψ x + g i x * ψ x -
          ∑ k : Fin 3, g i x * ((skewVec j x k / ‖x‖ ^ 2) * angDeriv k φ x) := by
      intro x hx
      have hnx : ‖x‖ ≠ 0 := (lt_trans hr₁ hx.1).ne'
      rw [partial_eq_radial_sub_ang j φ hnx, hrad_pt x hx, mul_sub, mul_add, Finset.mul_sum]
    have h1 := hC i ψ hψ
    have h2 : ∀ k : Fin 3,
        (∫ x in U, g i x * ((skewVec j x k / ‖x‖ ^ 2) * angDeriv k φ x)) =
          -(∫ x in U, ((w k i x * skewVec j x k + g i x * skewVec j (skewVec k x) k) / ‖x‖ ^ 2) *
            φ x) := fun k => by
      have h := ibp_angDeriv_mul_div_norm_sq hr₁ k (hg i) (hw_mem k i) (hw_eq k i)
        (contDiff_skewVec j k) hφ
      simp_rw [angDeriv_skewVec] at h
      exact h
    have hint1 : Integrable (fun x => g i x * radialDeriv ψ x) (volume.restrict U) := by
      have hm : MemLp (radialDeriv ψ) 2 (volume.restrict U) := by
        unfold radialDeriv
        simpa [Finset.sum_apply] using memLp_finset_sum Finset.univ (fun m _ =>
          (tf_memLp (tf_mul_contDiff (contDiff_coord m) (tf_partialDerivative m hψ))))
      exact integrable_mul_of_memLp (hg i) hm
    have hint2 : Integrable (fun x => g i x * ψ x) (volume.restrict U) :=
      integrable_mul_of_memLp (hg i) (tf_memLp hψ)
    have hint3 : ∀ k : Fin 3, Integrable (fun x => g i x * ((skewVec j x k / ‖x‖ ^ 2) * angDeriv k φ x))
        (volume.restrict U) := by
      intro k
      have hang_mem : MemLp (angDeriv k φ) 2 (volume.restrict U) := by
        unfold angDeriv
        simpa [Finset.sum_apply] using memLp_finset_sum Finset.univ (fun m _ =>
          (tf_memLp (tf_mul_contDiff (contDiff_skewVec k m) (tf_partialDerivative m hφ))))
      have hm := (hmem_div_norm_sq (fun x => skewVec j x k) r₂ hr₂.le
        (contDiff_skewVec j k).continuous
        (fun x hx => ((abs_apply_le_norm _ k).trans (skewVec_norm_le j x)).trans hx.2.le)
        (angDeriv k φ) hang_mem).1
      exact integrable_mul_of_memLp (hg i) hm
    have hL : (∫ x in U, g i x * partialDerivative j φ x) =
        (∫ x in U, g i x * radialDeriv ψ x) + (∫ x in U, g i x * ψ x) -
          ∑ k : Fin 3, ∫ x in U, g i x * ((skewVec j x k / ‖x‖ ^ 2) * angDeriv k φ x) := by
      have hadd12 : Integrable (fun x => g i x * radialDeriv ψ x + g i x * ψ x)
          (volume.restrict U) := hint1.add hint2
      rw [setIntegral_congr_fun hU_meas hpt,
        integral_sub hadd12 (integrable_finset_sum Finset.univ fun k _ => hint3 k),
        integral_add hint1 hint2,
        integral_finset_sum Finset.univ (fun k _ => hint3 k)]
    rw [hL, h1]
    simp_rw [h2, Finset.sum_neg_distrib, sub_neg_eq_add]
    have hint_Q2g : Integrable (fun x => (Q i x + 2 * g i x) * ψ x) (volume.restrict U) :=
      integrable_mul_of_memLp ((hQ_mem_bd i).1.add ((hg i).const_mul 2)) (tf_memLp hψ)
    have hint_k : ∀ k : Fin 3, Integrable (fun x =>
        ((w k i x * skewVec j x k + g i x * skewVec j (skewVec k x) k) / ‖x‖ ^ 2) * φ x)
        (volume.restrict U) := by
      intro k
      have ha := (hmem_div_norm_sq (fun x => skewVec j x k) r₂ hr₂.le
        (contDiff_skewVec j k).continuous
        (fun x hx => ((abs_apply_le_norm _ k).trans (skewVec_norm_le j x)).trans hx.2.le)
        (w k i) (hw_mem k i)).1
      have hb := (hmem_div_norm_sq (fun x => skewVec j (skewVec k x) k) r₂ hr₂.le
        (continuous_skewVec_skewVec j k)
        (fun x hx => (((abs_apply_le_norm _ k).trans (skewVec_norm_le j _)).trans
          (skewVec_norm_le k x)).trans hx.2.le)
        (g i) (hg i)).1
      have hm : MemLp (fun x => (w k i x * skewVec j x k + g i x * skewVec j (skewVec k x) k) / ‖x‖ ^ 2)
          2 (volume.restrict U) := by
        have heq : (fun x => (w k i x * skewVec j x k + g i x * skewVec j (skewVec k x) k) / ‖x‖ ^ 2) =
            fun x => (skewVec j x k / ‖x‖ ^ 2) * w k i x +
              (skewVec j (skewVec k x) k / ‖x‖ ^ 2) * g i x := by ext x; ring
        rw [heq]; exact ha.add hb
      exact integrable_mul_of_memLp hm (tf_memLp hφ)
    rw [← integral_finset_sum Finset.univ (fun k _ => hint_k k)]
    have hcomb : -(∫ x in U, (Q i x + 2 * g i x) * ψ x) + (∫ x in U, g i x * ψ x) +
        (∫ x in U, ∑ k : Fin 3,
          ((w k i x * skewVec j x k + g i x * skewVec j (skewVec k x) k) / ‖x‖ ^ 2) * φ x) =
        -(∫ x in U, ((Q i x + 2 * g i x) * ψ x - g i x * ψ x -
          ∑ k : Fin 3,
            ((w k i x * skewVec j x k + g i x * skewVec j (skewVec k x) k) / ‖x‖ ^ 2) * φ x)) := by
      have hsub : Integrable (fun x => (Q i x + 2 * g i x) * ψ x - g i x * ψ x)
          (volume.restrict U) := hint_Q2g.sub hint2
      rw [integral_sub hsub (integrable_finset_sum Finset.univ fun k _ => hint_k k),
        integral_sub hint_Q2g hint2]; ring
    rw [hcomb]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [H, ψ, sub_mul, Finset.sum_mul]; ring
  -- Final assembly of h2Norm bound
  refine ⟨H, fun i j => ⟨(hH_mem_bd i j).1, hH_weak i j⟩, ?_⟩
  unfold h2Norm h1NormSq
  have hsum_g : ∑ i : Fin 3, l2Norm U (g i) ^ 2 ≤ 3 * (2 * r₂) ^ 2 * l2Norm U f ^ 2 := by
    calc ∑ i : Fin 3, l2Norm U (g i) ^ 2
        ≤ ∑ _i : Fin 3, (2 * r₂ * l2Norm U f) ^ 2 :=
          Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (l2Norm_nonneg _ _) (hg_bd i) 2)
      _ = 3 * (2 * r₂) ^ 2 * l2Norm U f ^ 2 := by simp [mul_pow]; ring
  have hsum_H : ∑ i : Fin 3, ∑ j : Fin 3, l2Norm U (H i j) ^ 2 ≤
      9 * cH ^ 2 * l2Norm U f ^ 2 := by
    calc ∑ i : Fin 3, ∑ j : Fin 3, l2Norm U (H i j) ^ 2
        ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (cH * l2Norm U f) ^ 2 :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
            pow_le_pow_left₀ (l2Norm_nonneg _ _) (hH_mem_bd i j).2 2))
      _ = 9 * cH ^ 2 * l2Norm U f ^ 2 := by simp [mul_pow]; ring
  have hu_sq : l2Norm U u ^ 2 ≤ (4 * r₂ ^ 2) ^ 2 * l2Norm U f ^ 2 := by
    have := pow_le_pow_left₀ (l2Norm_nonneg _ _) hu_bd 2
    rwa [mul_pow] at this
  have htot : l2Norm U u ^ 2 + ∑ i : Fin 3, l2Norm U (g i) ^ 2 +
      ∑ i : Fin 3, ∑ j : Fin 3, l2Norm U (H i j) ^ 2 ≤
      ((4 * r₂ ^ 2) ^ 2 + 3 * (2 * r₂) ^ 2 + 9 * cH ^ 2) * l2Norm U f ^ 2 := by
    linarith
  have hC_ge : Real.sqrt ((4 * r₂ ^ 2) ^ 2 + 3 * (2 * r₂) ^ 2 + 9 * cH ^ 2) ≤ C := by
    simp only [C]; linarith
  calc Real.sqrt (l2Norm U u ^ 2 + ∑ i : Fin 3, l2Norm U (g i) ^ 2 +
          ∑ i : Fin 3, ∑ j : Fin 3, l2Norm U (H i j) ^ 2)
      ≤ Real.sqrt (((4 * r₂ ^ 2) ^ 2 + 3 * (2 * r₂) ^ 2 + 9 * cH ^ 2) * l2Norm U f ^ 2) :=
        Real.sqrt_le_sqrt htot
    _ = Real.sqrt ((4 * r₂ ^ 2) ^ 2 + 3 * (2 * r₂) ^ 2 + 9 * cH ^ 2) * l2Norm U f := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (l2Norm_nonneg _ _)]
    _ ≤ C * l2Norm U f := mul_le_mul_of_nonneg_right hC_ge (l2Norm_nonneg _ _)

end OMA.P_mo_388876

theorem OMA.solution : type_of% @OMA.S_mo_388876.main :=
  OMA.P_mo_388876.main_proof
