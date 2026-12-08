import OMAStatements.S_mo_110710

open OMA.S_mo_110710
open MeasureTheory Metric Set Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Convolution ENNReal NNReal Pointwise

namespace OMA.P_mo_110710

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable abbrev basisVec {n : ℕ} (i : Fin n) : E n := EuclideanSpace.single i (1 : ℝ)

noncomputable def pd {n : ℕ} (i : Fin n) (f : E n → ℝ) (x : E n) : ℝ :=
  fderiv ℝ f x (basisVec i)

lemma pd_add {n : ℕ} (i : Fin n) {f g : E n → ℝ} {x : E n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y + g y) x = pd i f x + pd i g x := by
  simp [pd, fderiv_fun_add hf hg]

lemma pd_sub {n : ℕ} (i : Fin n) {f g : E n → ℝ} {x : E n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y - g y) x = pd i f x - pd i g x := by
  simp [pd, fderiv_fun_sub hf hg]

lemma pd_mul {n : ℕ} (i : Fin n) {f g : E n → ℝ} {x : E n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x := by
  have h := fderiv_fun_mul hf hg
  have h1 := congrArg (fun L => L (basisVec i)) h
  simp only [pd, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at h1 ⊢
  linarith

lemma pd_contDiff {n : ℕ} (i : Fin n) {m : ℕ∞} {f : E n → ℝ}
    (hf : ContDiff ℝ (m + 1) f) : ContDiff ℝ m (pd i f) := by
  change ContDiff ℝ m (fun x => (ContinuousLinearMap.apply ℝ ℝ (basisVec i)) (fderiv ℝ f x))
  exact (ContinuousLinearMap.apply ℝ ℝ (basisVec i)).contDiff.comp (hf.fderiv_right (by simp))

lemma pd_contDiff_infty {n : ℕ} (i : Fin n) {f : E n → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (pd i f) := by
  change ContDiff ℝ ∞ (fun x => (ContinuousLinearMap.apply ℝ ℝ (basisVec i)) (fderiv ℝ f x))
  exact (ContinuousLinearMap.apply ℝ ℝ (basisVec i)).contDiff.comp (hf.fderiv_right (by simp))

lemma pd_hasCompactSupport {n : ℕ} (i : Fin n) {f : E n → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (pd i f) := by
  refine (hf.fderiv ℝ).mono ?_
  intro x hx
  simp only [Function.mem_support, ne_eq, pd] at hx ⊢
  intro h0
  exact hx (by simp [h0])

lemma pd_tsupport_subset {n : ℕ} (i : Fin n) (f : E n → ℝ) :
    tsupport (pd i f) ⊆ tsupport f := by
  refine (tsupport_fderiv_subset ℝ (f := f)).trans' ?_
  apply closure_mono
  intro x hx
  simp only [Function.mem_support, ne_eq, pd] at hx ⊢
  intro h0
  exact hx (by simp [h0])

lemma pd_eq_of_eventuallyEq {n : ℕ} (i : Fin n) {f g : E n → ℝ} {x : E n}
    (h : f =ᶠ[𝓝 x] g) : pd i f x = pd i g x := by
  simp [pd, h.fderiv_eq]

lemma pd_comm {n : ℕ} (i j : Fin n) {f : E n → ℝ} (hf : ContDiff ℝ 2 f) (x : E n) :
    pd i (pd j f) x = pd j (pd i f) x := by
  have h1 : ∀ k l : Fin n, pd k (pd l f) x = fderiv ℝ (fderiv ℝ f) x (basisVec k) (basisVec l) := by
    intro k l
    have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (basisVec l)).hasFDerivAt.comp x hdiff.hasFDerivAt
    have hfd : fderiv ℝ (pd l f) x =
        (ContinuousLinearMap.apply ℝ ℝ (basisVec l)).comp (fderiv ℝ (fderiv ℝ f) x) :=
      hcomp.fderiv
    simp [pd, hfd]
  rw [h1 i j, h1 j i]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) (basisVec i) (basisVec j)

lemma inner_gradient_eq_sum {n : ℕ} (w : E n) (v : E n → ℝ) (x : E n) :
    ⟪w, gradient v x⟫ = ∑ i : Fin n, w i * pd i v x := by
  rw [real_inner_comm]
  have h1 : ⟪gradient v x, w⟫ = fderiv ℝ v x w := by
    change InnerProductSpace.toDual ℝ (E n) (gradient v x) w = fderiv ℝ v x w
    rw [toDual_gradient]
  rw [h1]
  have hw : w = ∑ i : Fin n, w i • basisVec i := by
    ext j
    simp [basisVec, EuclideanSpace.single_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  simp [map_sum, map_smul, smul_eq_mul, pd]

lemma pd_comp_sub {n : ℕ} (i : Fin n) {φ : E n → ℝ} (hφ : ContDiff ℝ 1 φ) (x y : E n) :
    pd i (fun t => φ (x - t)) y = - pd i φ (x - y) := by
  have h1 : HasFDerivAt (fun t : E n => x - t) (-ContinuousLinearMap.id ℝ (E n)) y := by
    simpa using (hasFDerivAt_const x y).fun_sub (hasFDerivAt_id y)
  have h2 : HasFDerivAt φ (fderiv ℝ φ (x - y)) (x - y) :=
    (hφ.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have h3 : HasFDerivAt (fun t : E n => φ (x - t))
      ((fderiv ℝ φ (x - y)).comp (-ContinuousLinearMap.id ℝ (E n))) y := h2.comp y h1
  simp [pd, h3.fderiv]

lemma integral_pd_eq_zero {n : ℕ} (i : Fin n) {f : E n → ℝ}
    (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) :
    ∫ x : E n, pd i f x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  set e1 := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
  set e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  set e12 := e1.trans e2
  have hmp : MeasurePreserving e12 volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)))
  have hcont : Continuous (pd i f) := (pd_contDiff i (m := 0) (by simpa using hf)).continuous
  have hint : Integrable (pd i f) volume :=
    hcont.integrable_of_hasCompactSupport (pd_hasCompactSupport i hcs)
  have hsymm := hmp.symm
  rw [← hsymm.integral_comp' (g := pd i f)]
  have hint2 : Integrable (fun p : ℝ × (Fin m → ℝ) => pd i f (e12.symm p)) volume :=
    (hsymm.integrable_comp_emb e12.symm.measurableEmbedding).2 hint
  rw [show (volume : Measure (ℝ × (Fin m → ℝ))) = volume.prod volume from rfl,
    integral_prod_symm _ hint2]
  have hslice : ∀ y : Fin m → ℝ, ∫ t : ℝ, pd i f (e12.symm (t, y)) = 0 := by
    intro y
    let γ : ℝ → E (m + 1) := fun t => e12.symm (t, y)
    have hγ_add : ∀ t s : ℝ, γ (t + s) = γ t + s • basisVec i := by
      intro t s
      ext j
      simp only [γ, e12, e1, e2, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
        MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp, basisVec,
        PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
      by_cases hj : j = i
      · subst hj
        simp [Fin.insertNth_apply_same]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [hj, Fin.insertNth_apply_succAbove]
    have hγ_lin : γ = fun s => γ 0 + s • basisVec i := by
      funext s
      simpa using hγ_add 0 s
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (basisVec i) t := by
      intro t
      rw [hγ_lin]
      have h := (hasDerivAt_const t (γ 0)).fun_add ((hasDerivAt_id t).smul_const (basisVec i))
      simpa using h
    have hfg_deriv : ∀ t : ℝ, HasDerivAt (fun s => f (γ s)) (pd i f (γ t)) t := by
      intro t
      have hfd := (hf.differentiable one_ne_zero (γ t)).hasFDerivAt
      exact hfd.comp_hasDerivAt t (hγ_deriv t)
    have hbdd : Bornology.IsBounded (tsupport f) := hcs.isCompact.isBounded
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E (m + 1))
    set M : ℝ := max 1 (R + ‖γ 0‖ + 1)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hzero_out : ∀ t : ℝ, M ≤ |t| → f (γ t) = 0 ∧ pd i f (γ t) = 0 := by
      intro t ht
      have hnorm : R < ‖γ t‖ := by
        have h1 : γ t = γ 0 + t • basisVec i := by simpa using hγ_add 0 t
        have h2 : ‖t • basisVec i‖ = |t| := by
          rw [norm_smul, Real.norm_eq_abs, EuclideanSpace.norm_single, norm_one, mul_one]
        have h3 : |t| - ‖γ 0‖ ≤ ‖γ t‖ := by
          rw [h1, ← h2]
          have := norm_sub_norm_le (t • basisVec i) (-γ 0)
          simp only [sub_neg_eq_add, norm_neg] at this
          linarith [add_comm (t • basisVec i) (γ 0) ▸ this]
        have hM1 : R + ‖γ 0‖ + 1 ≤ M := le_max_right _ _
        linarith
      have hnot_tsupp : γ t ∉ tsupport f := by
        intro hmem
        have hle := hR hmem
        simp only [mem_closedBall, dist_zero_right] at hle
        linarith
      refine ⟨image_eq_zero_of_notMem_tsupport hnot_tsupp, ?_⟩
      exact image_eq_zero_of_notMem_tsupport (fun hmem => hnot_tsupp (pd_tsupport_subset i f hmem))
    have hsupp_Ioc : Function.support (fun t => pd i f (γ t)) ⊆ Ioc (-M) M := by
      intro t ht
      simp only [Function.mem_support, ne_eq] at ht
      by_contra hnot
      have habs : M ≤ |t| := by
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hnot
        rcases hnot with hle | hgt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact ht (hzero_out t habs).2
    have hcont_slice : Continuous (fun t => pd i f (γ t)) := by
      have hγ_cont : Continuous γ := by
        rw [hγ_lin]
        exact continuous_const.add (continuous_id.smul continuous_const)
      exact hcont.comp hγ_cont
    have hEq : ∫ t : ℝ, pd i f (γ t) = ∫ t in (-M)..M, pd i f (γ t) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro t ht
      by_contra hne
      exact ht (hsupp_Ioc hne)
    rw [hEq]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => f (γ s))
      (f' := fun s => pd i f (γ s)) (a := -M) (b := M)
      (fun t _ => hfg_deriv t)
      (hcont_slice.intervalIntegrable (-M) M)
    rw [hftc, (hzero_out M (by rw [abs_of_pos hM_pos])).1,
      (hzero_out (-M) (by rw [abs_neg, abs_of_pos hM_pos])).1, sub_self]
  simp [hslice]

lemma integral_pd_mul_right {n : ℕ} (i : Fin n) {f g : E n → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hcs : HasCompactSupport g) :
    ∫ x : E n, pd i f x * g x = - ∫ x : E n, f x * pd i g x := by
  have h0 : ∫ x : E n, pd i (fun y => f y * g y) x = 0 :=
    integral_pd_eq_zero i (hf.mul hg) hcs.mul_left
  have h1 : (fun x => pd i (fun y => f y * g y) x) = fun x => pd i f x * g x + f x * pd i g x := by
    ext x
    exact pd_mul i (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)
  have hint1 : Integrable (fun x => pd i f x * g x) volume :=
    ((pd_contDiff i (m := 0) (by simpa using hf)).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      hcs.mul_left
  have hint2 : Integrable (fun x => f x * pd i g x) volume :=
    (hf.continuous.mul (pd_contDiff i (m := 0) (by simpa using hg)).continuous).integrable_of_hasCompactSupport
      (pd_hasCompactSupport i hcs).mul_left
  rw [h1, integral_add hint1 hint2] at h0
  linarith

lemma integral_hessian_eq_integral_laplacian {n : ℕ} {w : E n → ℝ}
    (hw : ContDiff ℝ ∞ w) (hcs : HasCompactSupport w) :
    ∑ i : Fin n, ∑ j : Fin n, ∫ x : E n, (pd i (pd j w) x) ^ 2 =
      ∫ x : E n, (∑ i : Fin n, pd i (pd i w) x) ^ 2 := by
  have hterm : ∀ i j : Fin n,
      ∫ x : E n, (pd i (pd j w) x) ^ 2 = ∫ x : E n, pd j (pd j w) x * pd i (pd i w) x := by
    intro i j
    have h1 : (fun x => (pd i (pd j w) x) ^ 2) = fun x => pd i (pd j w) x * pd i (pd j w) x := by
      ext x; ring
    rw [h1]
    have hstep1 := integral_pd_mul_right i
      (f := pd j w) (g := pd i (pd j w))
      ((pd_contDiff_infty j hw).of_le (by simp))
      ((pd_contDiff_infty i (pd_contDiff_infty j hw)).of_le (by simp))
      (pd_hasCompactSupport i (pd_hasCompactSupport j hcs))
    rw [hstep1]
    have hcomm : (fun x => pd j w x * pd i (pd i (pd j w)) x) =
        fun x => pd j w x * pd j (pd i (pd i w)) x := by
      ext x
      have ha : pd i (pd j w) = pd j (pd i w) := by
        ext y; exact pd_comm i j (hw.of_le (WithTop.coe_le_coe.2 le_top)) y
      rw [ha]
      rw [pd_comm i j ((pd_contDiff_infty i hw).of_le (WithTop.coe_le_coe.2 le_top)) x]
    rw [hcomm]
    have hstep2 := integral_pd_mul_right j
      (f := pd j w) (g := pd i (pd i w))
      ((pd_contDiff_infty j hw).of_le (by simp))
      ((pd_contDiff_infty i (pd_contDiff_infty i hw)).of_le (by simp))
      (pd_hasCompactSupport i (pd_hasCompactSupport i hcs))
    linarith
  simp_rw [hterm]
  have hint : ∀ i j : Fin n, Integrable (fun x => pd j (pd j w) x * pd i (pd i w) x) volume := by
    intro i j
    exact ((pd_contDiff_infty j (pd_contDiff_infty j hw)).continuous.mul
      (pd_contDiff_infty i (pd_contDiff_infty i hw)).continuous).integrable_of_hasCompactSupport
      (pd_hasCompactSupport i (pd_hasCompactSupport i hcs)).mul_left
  calc ∑ i : Fin n, ∑ j : Fin n, ∫ x : E n, pd j (pd j w) x * pd i (pd i w) x
      = ∑ i : Fin n, ∫ x : E n, ∑ j : Fin n, pd j (pd j w) x * pd i (pd i w) x := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← integral_finsetSum _ (fun j _ => hint i j)]
    _ = ∫ x : E n, ∑ i : Fin n, ∑ j : Fin n, pd j (pd j w) x * pd i (pd i w) x := by
        rw [← integral_finsetSum]
        intro i _
        exact integrable_finset_sum _ (fun j _ => hint i j)
    _ = ∫ x : E n, (∑ i : Fin n, pd i (pd i w) x) ^ 2 := by
        congr 1; ext x
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _

noncomputable def bump {n : ℕ} (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : E n) :=
  ⟨r / 2, r, half_pos hr, half_lt_self hr⟩

noncomputable def moll {n : ℕ} (r : ℝ) (hr : 0 < r) (f : E n → ℝ) : E n → ℝ :=
  ((bump r hr).normed volume) ⋆[lsmul ℝ ℝ, volume] f

lemma lsmul_flip_eq : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ := by
  ext a b
  simp [mul_comm]

lemma moll_eq_right {n : ℕ} (r : ℝ) (hr : 0 < r) (f : E n → ℝ) :
    moll r hr f = f ⋆[lsmul ℝ ℝ, volume] ((bump r hr).normed volume) := by
  unfold moll
  rw [← convolution_flip, lsmul_flip_eq]

lemma moll_apply {n : ℕ} (r : ℝ) (hr : 0 < r) (f : E n → ℝ) (x : E n) :
    moll r hr f x = ∫ t : E n, f t * (bump r hr).normed volume (x - t) := by
  rw [moll_eq_right, convolution_def]
  simp [lsmul_apply]

lemma moll_apply_swap {n : ℕ} (r : ℝ) (hr : 0 < r) (f : E n → ℝ) (x : E n) :
    moll r hr f x = ∫ t : E n, (bump r hr).normed volume t * f (x - t) := by
  unfold moll
  rw [convolution_def]
  simp [lsmul_apply]

lemma moll_contDiff {n : ℕ} (r : ℝ) (hr : 0 < r) {f : E n → ℝ}
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (moll r hr f) := by
  rw [moll_eq_right]
  exact (bump r hr).hasCompactSupport_normed.contDiff_convolution_right (lsmul ℝ ℝ) hf
    (bump r hr).contDiff_normed

lemma pd_moll {n : ℕ} (i : Fin n) (r : ℝ) (hr : 0 < r) {f : E n → ℝ}
    (hf : LocallyIntegrable f volume) (x : E n) :
    pd i (moll r hr f) x = ∫ t : E n, f t * pd i ((bump r hr).normed volume) (x - t) := by
  rw [moll_eq_right]
  have hfd := ((bump (n := n) r hr).hasCompactSupport_normed (μ := volume)).hasFDerivAt_convolution_right
    (lsmul ℝ ℝ) hf ((bump (n := n) r hr).contDiff_normed (μ := volume) (n := 1)) x
  have h1 : pd i (f ⋆[lsmul ℝ ℝ, volume] (bump (n := n) r hr).normed volume) x =
      ((f ⋆[(lsmul ℝ ℝ).precompR (E n), volume] fderiv ℝ ((bump (n := n) r hr).normed volume)) x) (basisVec i) := by
    simp [pd, hfd.fderiv]
  rw [h1]
  rw [convolution_precompR_apply (lsmul ℝ ℝ) hf
    (((bump (n := n) r hr).hasCompactSupport_normed (μ := volume)).fderiv ℝ)
    (((bump (n := n) r hr).contDiff_normed (μ := volume) (n := 1)).continuous_fderiv one_ne_zero)]
  rw [convolution_def]
  simp [lsmul_apply, pd]

lemma moll_sub {n : ℕ} (r : ℝ) (hr : 0 < r) {f g : E n → ℝ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) :
    moll r hr (f - g) = moll r hr f - moll r hr g := by
  ext x
  simp only [Pi.sub_apply, moll_apply]
  have h1 : Integrable (fun t => f t * (bump r hr).normed volume (x - t)) volume := by
    simpa only [ConvolutionExistsAt, lsmul_apply, smul_eq_mul] using
      (bump (n := n) r hr).hasCompactSupport_normed.convolutionExists_right (lsmul ℝ ℝ) hf
        (bump (n := n) r hr).continuous_normed x
  have h2 : Integrable (fun t => g t * (bump r hr).normed volume (x - t)) volume := by
    simpa only [ConvolutionExistsAt, lsmul_apply, smul_eq_mul] using
      (bump (n := n) r hr).hasCompactSupport_normed.convolutionExists_right (lsmul ℝ ℝ) hg
        (bump (n := n) r hr).continuous_normed x
  simp_rw [sub_mul]
  exact integral_sub h1 h2

lemma eLpNorm_moll_le {n : ℕ} (r : ℝ) (hr : 0 < r) {f : E n → ℝ}
    (hf : MemLp f 2 volume) :
    eLpNorm (moll r hr f) 2 volume ≤ eLpNorm f 2 volume := by
  set ρ := (bump (n := n) r hr).normed volume
  have hρ_nonneg : ∀ t, 0 ≤ ρ t := (bump (n := n) r hr).nonneg_normed
  have hρ_int : Integrable ρ volume := (bump (n := n) r hr).integrable_normed
  have hρ_lint : ∫⁻ t : E n, ‖ρ t‖ₑ = 1 := by
    have h1 : ∫⁻ t : E n, ENNReal.ofReal (ρ t) = ENNReal.ofReal (∫ t : E n, ρ t) :=
      (ofReal_integral_eq_lintegral_ofReal hρ_int (Eventually.of_forall hρ_nonneg)).symm
    rw [(bump (n := n) r hr).integral_normed, ENNReal.ofReal_one] at h1
    convert h1 using 1
    refine lintegral_congr fun t => ?_
    rw [Real.enorm_eq_ofReal (hρ_nonneg t)]
  have hpt : ∀ x : E n, ‖moll r hr f x‖ₑ ^ (2 : ℝ) ≤ ∫⁻ t : E n, ‖ρ t‖ₑ * ‖f (x - t)‖ₑ ^ (2 : ℝ) := by
    intro x
    have hle1 : ‖moll r hr f x‖ₑ ≤ ∫⁻ t : E n, ‖ρ t‖ₑ * ‖f (x - t)‖ₑ := by
      rw [moll_apply_swap]
      refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
      refine lintegral_congr fun t => ?_
      rw [enorm_mul]
    have hsplit : ∀ t : E n, ‖ρ t‖ₑ * ‖f (x - t)‖ₑ =
        (‖ρ t‖ₑ ^ ((1 : ℝ) / 2)) * (‖ρ t‖ₑ ^ ((1 : ℝ) / 2) * ‖f (x - t)‖ₑ) := by
      intro t
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (x := ‖ρ t‖ₑ) (y := (1 : ℝ) / 2)
        (z := (1 : ℝ) / 2) (by norm_num) (by norm_num)]
      norm_num
    have hm1 : AEMeasurable (fun t : E n => ‖ρ t‖ₑ ^ ((1 : ℝ) / 2)) volume :=
      (bump (n := n) r hr).continuous_normed.aemeasurable.enorm.pow_const _
    have hm2 : AEMeasurable (fun t : E n => ‖ρ t‖ₑ ^ ((1 : ℝ) / 2) * ‖f (x - t)‖ₑ) volume := by
      refine hm1.mul ?_
      have hmp : MeasurePreserving (fun t : E n => x - t) volume volume :=
        volume.measurePreserving_sub_left x
      exact (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).enorm
    have hcs0 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hm1 hm2
    have hcs : ∫⁻ t : E n, ‖ρ t‖ₑ * ‖f (x - t)‖ₑ ≤
        (∫⁻ t : E n, (‖ρ t‖ₑ ^ ((1 : ℝ) / 2)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
          (∫⁻ t : E n, (‖ρ t‖ₑ ^ ((1 : ℝ) / 2) * ‖f (x - t)‖ₑ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
      convert hcs0 using 1
      refine lintegral_congr fun t => ?_
      simpa only [Pi.mul_apply] using hsplit t
    have hsimp1 : (∫⁻ t : E n, (‖ρ t‖ₑ ^ ((1 : ℝ) / 2)) ^ (2 : ℝ)) = 1 := by
      convert hρ_lint using 1
      refine lintegral_congr fun t => ?_
      rw [← ENNReal.rpow_mul]; norm_num
    have hsimp2 : (∫⁻ t : E n, (‖ρ t‖ₑ ^ ((1 : ℝ) / 2) * ‖f (x - t)‖ₑ) ^ (2 : ℝ)) =
        ∫⁻ t : E n, ‖ρ t‖ₑ * ‖f (x - t)‖ₑ ^ (2 : ℝ) := by
      refine lintegral_congr fun t => ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
      norm_num
    rw [hsimp1, ENNReal.one_rpow, one_mul, hsimp2] at hcs
    have hle2 := hle1.trans hcs
    have hpow := ENNReal.rpow_le_rpow hle2 (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hpow
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  calc ∫⁻ x : E n, ‖moll r hr f x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x : E n, ∫⁻ t : E n, ‖ρ t‖ₑ * ‖f (x - t)‖ₑ ^ (2 : ℝ) := lintegral_mono hpt
    _ = ∫⁻ t : E n, ∫⁻ x : E n, ‖ρ t‖ₑ * ‖f (x - t)‖ₑ ^ (2 : ℝ) := by
        refine lintegral_lintegral_swap ?_
        have h1 : AEMeasurable (fun p : E n × E n => ‖ρ p.2‖ₑ) (volume.prod volume) :=
          ((bump (n := n) r hr).continuous_normed.comp continuous_snd).aemeasurable.enorm
        have h2 : AEMeasurable (fun p : E n × E n => ‖f (p.1 - p.2)‖ₑ ^ (2 : ℝ))
            (volume.prod volume) := by
          have hsub : MeasurePreserving (fun p : E n × E n => (p.1 - p.2, p.2))
              (volume.prod volume) (volume.prod volume) :=
            measurePreserving_sub_prod (μ := (volume : Measure (E n)))
              (ν := (volume : Measure (E n)))
          exact ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).comp_quasiMeasurePreserving
            hsub.quasiMeasurePreserving).enorm.pow_const _
        exact h1.mul h2
    _ = ∫⁻ t : E n, ‖ρ t‖ₑ * ∫⁻ x : E n, ‖f (x - t)‖ₑ ^ (2 : ℝ) := by
        refine lintegral_congr fun t => lintegral_const_mul' _ _ (by simp)
    _ = (∫⁻ t : E n, ‖ρ t‖ₑ) * ∫⁻ x : E n, ‖f x‖ₑ ^ (2 : ℝ) := by
        have hsub_t : ∀ t : E n, ∫⁻ x : E n, ‖f (x - t)‖ₑ ^ (2 : ℝ) = ∫⁻ x : E n, ‖f x‖ₑ ^ (2 : ℝ) := by
          intro t
          have h1 := (measurePreserving_add_right (volume : Measure (E n)) (-t)).lintegral_comp_emb
            (MeasurableEquiv.addRight (-t)).measurableEmbedding (fun x => ‖f x‖ₑ ^ (2 : ℝ))
          simpa [sub_eq_add_neg] using h1
        simp_rw [hsub_t]
        rw [lintegral_mul_const' _ _]
        have hlt := hf.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top] at hlt
        simp only [ENNReal.toReal_ofNat] at hlt
        intro htop
        rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
        exact lt_irrefl _ hlt
    _ = ∫⁻ x : E n, ‖f x‖ₑ ^ (2 : ℝ) := by rw [hρ_lint, one_mul]

lemma memLp_moll {n : ℕ} (r : ℝ) (hr : 0 < r) {f : E n → ℝ} (hf : MemLp f 2 volume) :
    MemLp (moll r hr f) 2 volume := by
  refine ⟨(moll_contDiff r hr (hf.locallyIntegrable one_le_two)).continuous.aestronglyMeasurable, ?_⟩
  exact (eLpNorm_moll_le r hr hf).trans_lt hf.eLpNorm_lt_top

lemma tendsto_eLpNorm_moll_sub {n : ℕ} {f : E n → ℝ} (hf : MemLp f 2 volume)
    {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hr0 : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (moll (r k) (hr k) f - f) 2 volume) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hε3 : ε / 3 ≠ 0 := by
    intro h0
    have h := ENNReal.div_eq_zero_iff.mp h0
    rcases h with rfl | htop
    · exact hε.ne' rfl
    · exact ENNReal.ofNat_ne_top htop
  obtain ⟨g, hcs_g, hfg, hcont_g, hg_mem⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top hε3
  have hg_uc : UniformContinuous g := hcs_g.uniformContinuous_of_continuous hcont_g
  set K := tsupport g + closedBall (0 : E n) 1
  have hK_comp : IsCompact K := hcs_g.isCompact.add (isCompact_closedBall 0 1)
  have hK_fin : volume K < ⊤ := hK_comp.measure_lt_top
  set M : ℝ≥0∞ := (volume K) ^ ((1 : ℝ) / 2)
  have hM_ne_top : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK_fin.ne
  obtain ⟨η, hη_pos, hη_le⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η * M ≤ ε / 3 := by
    by_cases hM0 : M = 0
    · refine ⟨1, zero_lt_one, ?_⟩
      simp [hM0]
    · have hdiv_pos : 0 < (ε / 3) / M := ENNReal.div_pos hε3 hM_ne_top
      obtain ⟨c, hc0, hcle⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hdiv_pos
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (ENNReal.coe_pos.1 hc0)
      refine ⟨(c : ℝ), hc_pos, ?_⟩
      rw [ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.le_div_iff_mul_le (Or.inl hM0) (Or.inl hM_ne_top)).mp hcle.le
  rw [Metric.uniformContinuous_iff] at hg_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hg_uc η hη_pos
  have hev1 : ∀ᶠ k in atTop, r k < min δ 1 :=
    hr0.eventually (Iio_mem_nhds (lt_min hδ_pos zero_lt_one))
  rw [eventually_atTop] at hev1
  obtain ⟨N, hN⟩ := hev1
  refine ⟨N, fun k hk => ?_⟩
  have hr_lt_δ : r k < δ := lt_of_lt_of_le (hN k hk) (min_le_left _ _)
  have hr_le_1 : r k ≤ 1 := le_of_lt (lt_of_lt_of_le (hN k hk) (min_le_right _ _))
  have hmoll_g_dist : ∀ x : E n, ‖moll (r k) (hr k) g x - g x‖ ≤ η := by
    intro x
    rw [← dist_eq_norm]
    refine (bump (r k) (hr k)).dist_normed_convolution_le hcont_g.aestronglyMeasurable ?_
    intro y hy
    have hdist : dist y x < δ := by
      have : dist y x < r k := by simpa [bump] using hy
      exact this.trans hr_lt_δ
    exact (hδ hdist).le
  have hsupp_sub : Function.support (moll (r k) (hr k) g - g) ⊆ K := by
    intro x hx
    simp only [Function.mem_support, Pi.sub_apply, ne_eq] at hx
    by_cases hgx : g x ≠ 0
    · exact ⟨x, subset_tsupport g hgx, 0, mem_closedBall_self zero_le_one, add_zero x⟩
    · push_neg at hgx
      have hmgx : moll (r k) (hr k) g x ≠ 0 := by rwa [hgx, sub_zero] at hx
      have hmem : x ∈ Function.support (moll (r k) (hr k) g) := hmgx
      have hsub := support_convolution_subset_swap (f := (bump (r k) (hr k)).normed volume)
        (g := g) (L := lsmul ℝ ℝ) (μ := volume)
      have hmem2 := hsub hmem
      rcases hmem2 with ⟨a, ha, b, hb, rfl⟩
      refine ⟨a, subset_tsupport g ha, b, ?_, rfl⟩
      rw [(bump (r k) (hr k)).support_normed_eq] at hb
      simp only [mem_ball, mem_closedBall, bump] at hb ⊢
      exact hb.le.trans hr_le_1
  have hmg_eLp : eLpNorm (moll (r k) (hr k) g - g) 2 volume ≤ ε / 3 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat]
    have hbound : ∀ x : E n, ‖(moll (r k) (hr k) g - g) x‖ₑ ^ (2 : ℝ) ≤
        K.indicator (fun _ => (ENNReal.ofReal η) ^ (2 : ℝ)) x := by
      intro x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [Real.enorm_eq_ofReal_abs, ← Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (hmoll_g_dist x)
      · rw [indicator_of_notMem hx]
        have h0 : (moll (r k) (hr k) g - g) x = 0 := by
          by_contra hne
          exact hx (hsupp_sub hne)
        simp [h0]
    calc (∫⁻ x : E n, ‖(moll (r k) (hr k) g - g) x‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
        ≤ (∫⁻ x : E n, K.indicator (fun _ => (ENNReal.ofReal η) ^ (2 : ℝ)) x) ^ ((1 : ℝ) / 2) :=
          ENNReal.rpow_le_rpow (lintegral_mono hbound) (by norm_num)
      _ = ((ENNReal.ofReal η) ^ (2 : ℝ) * volume K) ^ ((1 : ℝ) / 2) := by
          rw [lintegral_indicator hK_comp.measurableSet, lintegral_const,
            Measure.restrict_apply_univ]
      _ = ENNReal.ofReal η * M := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
      _ ≤ ε / 3 := hη_le
  have hdecomp : moll (r k) (hr k) f - f =
      (moll (r k) (hr k) (f - g) + (moll (r k) (hr k) g - g)) + (g - f) := by
    rw [moll_sub (r k) (hr k) (hf.locallyIntegrable one_le_two) (hg_mem.locallyIntegrable one_le_two)]
    ext x; simp
  have h1 : eLpNorm (moll (r k) (hr k) (f - g)) 2 volume ≤ ε / 3 :=
    (eLpNorm_moll_le (r k) (hr k) (hf.sub hg_mem)).trans hfg
  have h2 : eLpNorm (g - f) 2 volume ≤ ε / 3 := by
    have : g - f = -(f - g) := by ext x; simp
    rw [this, eLpNorm_neg]
    exact hfg
  have hm1 := (memLp_moll (r k) (hr k) (hf.sub hg_mem)).aestronglyMeasurable
  have hm2 := ((memLp_moll (r k) (hr k) hg_mem).sub hg_mem).aestronglyMeasurable
  have hm3 := (hg_mem.sub hf).aestronglyMeasurable
  calc eLpNorm (moll (r k) (hr k) f - f) 2 volume
      = eLpNorm ((moll (r k) (hr k) (f - g) + (moll (r k) (hr k) g - g)) + (g - f)) 2 volume := by
        rw [hdecomp]
    _ ≤ eLpNorm (moll (r k) (hr k) (f - g) + (moll (r k) (hr k) g - g)) 2 volume +
        eLpNorm (g - f) 2 volume :=
        eLpNorm_add_le (hm1.add hm2) hm3 (by norm_num)
    _ ≤ (eLpNorm (moll (r k) (hr k) (f - g)) 2 volume +
        eLpNorm (moll (r k) (hr k) g - g) 2 volume) + eLpNorm (g - f) 2 volume := by
        gcongr
        exact eLpNorm_add_le hm1 hm2 (by norm_num)
    _ ≤ (ε / 3 + ε / 3) + ε / 3 := add_le_add (add_le_add h1 hmg_eLp) h2
    _ = ε := by
        rw [← ENNReal.add_div, ← ENNReal.add_div]
        have : ε + ε + ε = 3 * ε := by ring
        rw [this, ENNReal.div_eq_inv_mul, ← mul_assoc, mul_comm (3⁻¹ : ℝ≥0∞) 3,
          ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]

lemma tsupport_bump_sub_subset {n : ℕ} {x : E n} {r : ℝ} (hr : 0 < r) :
    tsupport (fun y => (bump r hr).normed volume (x - y)) ⊆ closedBall x r := by
  refine closure_minimal ?_ isClosed_closedBall
  intro y hy
  simp only [Function.mem_support, ne_eq] at hy
  have hmem : x - y ∈ Function.support ((bump r hr).normed volume) := hy
  rw [(bump r hr).support_normed_eq] at hmem
  simp only [mem_ball, dist_zero_right, bump] at hmem
  simp only [mem_closedBall, dist_eq_norm_sub']
  exact hmem.le

lemma isTestFn_bump_sub {n : ℕ} {Ω : Set (E n)} {x₀ x : E n} {R r : ℝ}
    (hΩ : closedBall x₀ (3 * R) ⊆ Ω) (hx : x ∈ ball x₀ (2 * R)) (hr : 0 < r) (hrR : r < R) :
    IsTestFn Ω (fun y => (bump r hr).normed volume (x - y)) := by
  have hsub := tsupport_bump_sub_subset (x := x) hr
  refine ⟨(bump r hr).contDiff_normed.comp (contDiff_const.sub contDiff_id),
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r)
      ((subset_tsupport _).trans hsub),
    hsub.trans ?_⟩
  intro y hy
  apply hΩ
  simp only [mem_closedBall] at hy ⊢
  simp only [mem_ball] at hx
  have htri := dist_triangle y x x₀
  linarith

lemma eLpNorm_mul_le_of_bdd {n : ℕ} {b f : E n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖b x‖ ≤ C) (_hbm : AEStronglyMeasurable b volume)
    (_hfm : AEStronglyMeasurable f volume) :
    eLpNorm (fun x => b x * f x) 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 volume := by
  have h1 : ∀ x, ‖b x * f x‖ₑ ≤ ENNReal.ofReal C * ‖f x‖ₑ := by
    intro x
    rw [enorm_mul]
    refine mul_le_mul_of_nonneg_right ?_ bot_le
    rw [Real.enorm_eq_ofReal_abs, ← Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hb x)
  calc eLpNorm (fun x => b x * f x) 2 volume
      ≤ eLpNorm (fun x => C * ‖f x‖) 2 volume := by
        refine eLpNorm_mono_enorm fun x => ?_
        calc ‖b x * f x‖ₑ ≤ ENNReal.ofReal C * ‖f x‖ₑ := h1 x
          _ = ‖C * ‖f x‖‖ₑ := by
              rw [enorm_mul, Real.enorm_eq_ofReal hC, enorm_norm]
    _ = ENNReal.ofReal C * eLpNorm (fun x => ‖f x‖) 2 volume := by
        change eLpNorm (C • fun x => ‖f x‖) 2 volume = _
        rw [eLpNorm_const_smul (c := C) (f := fun x => ‖f x‖)]
        simp [Real.enorm_eq_ofReal hC]
    _ = ENNReal.ofReal C * eLpNorm f 2 volume := by
        rw [eLpNorm_norm]

lemma eLpNorm_sq_eq_integral {n : ℕ} {f : E n → ℝ} (hf : MemLp f 2 volume) :
    (eLpNorm f 2 volume) ^ (2 : ℝ) = ENNReal.ofReal (∫ x : E n, (f x) ^ 2) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  have hint : Integrable (fun x : E n => (f x) ^ 2) volume := by
    have := hf.integrable_sq
    simpa [Real.norm_eq_abs, sq_abs] using this
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => sq_nonneg (f x))]
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]

lemma stampacchia_on_ball {n : ℕ} {x₀ : E n} {R : ℝ} (hR : 0 < R)
    {g h : E n → ℝ} {i : Fin n}
    (hg_loc : LocallyIntegrable g volume) (hh : MemLp h 2 volume)
    (r : ℕ → ℝ) (hr : ∀ k, 0 < r k) (hr0 : Tendsto r atTop (𝓝 0))
    (hpd_lim : Tendsto (fun k => eLpNorm (pd i (moll (r k) (hr k) g) - h) 2
      (volume.restrict (ball x₀ R))) atTop (𝓝 0)) :
    ∀ᵐ x ∂(volume.restrict (ball x₀ (R / 2))), g x = 0 → h x = 0 := by
  set U := ball x₀ R
  have hU_open : IsOpen U := isOpen_ball
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hU_fin : volume U < ⊤ := measure_ball_lt_top
  have hae_g : ∀ᵐ x ∂volume, Tendsto (fun k => moll (r k) (hr k) g x) atTop (𝓝 (g x)) := by
    refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := fun k => bump (r k) (hr k)) (K := 2) (by simpa [bump] using hr0) ?_ hg_loc
    refine Eventually.of_forall fun k => ?_
    simp [bump]; linarith
  have hint_zero : ∀ ψ : E n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ x in U, (if g x = 0 then h x else 0) * ψ x = 0 := by
    intro ψ hψ hψ_cs hψ_sub
    obtain ⟨Mψ, hMψ⟩ := hψ_cs.exists_bound_of_continuous hψ.continuous
    have hMψ_nn : 0 ≤ Mψ := (norm_nonneg (ψ x₀)).trans (hMψ x₀)
    have hstep_delta : ∀ δ : ℝ, 0 < δ →
        ∫ x in U, (1 / (1 + (g x / δ) ^ 2)) * h x * ψ x =
          - ∫ x in U, (δ * Real.arctan (g x / δ)) * pd i ψ x := by
      intro δ hδ
      let Φ : ℝ → ℝ := fun s => δ * Real.arctan (s / δ)
      let Φ' : ℝ → ℝ := fun s => 1 / (1 + (s / δ) ^ 2)
      have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ (Φ' s) s := by
        intro s
        have h1 : HasDerivAt (fun t : ℝ => t / δ) (1 / δ) s :=
          (hasDerivAt_id s).div_const δ
        have h2 : HasDerivAt (fun t : ℝ => Real.arctan (t / δ)) ((1 + (s / δ) ^ 2)⁻¹ * (1 / δ)) s :=
          by simpa [Function.comp_def] using (Real.hasDerivAt_arctan (s / δ)).comp s h1
        have h3 : HasDerivAt Φ (δ * ((1 + (s / δ) ^ 2)⁻¹ * (1 / δ))) s := h2.const_mul δ
        have heq : δ * ((1 + (s / δ) ^ 2)⁻¹ * (1 / δ)) = Φ' s := by
          dsimp only [Φ']
          have hpos : (1 + (s / δ) ^ 2) ≠ 0 := by positivity
          field_simp [hδ.ne', hpos]
        rwa [heq] at h3
      have hΦ_contDiff : ContDiff ℝ 1 Φ := by
        rw [contDiff_one_iff_deriv]
        refine ⟨fun s => (hΦ_deriv s).differentiableAt, ?_⟩
        have hdeq : deriv Φ = Φ' := funext fun s => (hΦ_deriv s).deriv
        rw [hdeq]
        refine continuous_const.div ?_ (fun s => by positivity)
        exact continuous_const.add ((continuous_id.div_const δ).pow 2)
      have hΦ_bdd : ∀ s : ℝ, ‖Φ s‖ ≤ δ * (Real.pi / 2) := by
        intro s
        simp only [Φ, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
        exact mul_le_mul_of_nonneg_left
          (le_of_lt (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩))
          hδ.le
      have hΦ'_bdd : ∀ s : ℝ, ‖Φ' s‖ ≤ 1 := by
        intro s
        simp only [Φ', Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (1 + (s / δ) ^ 2))]
        rw [div_le_one (by positivity)]
        linarith [sq_nonneg (s / δ)]
      have hΦ'_cont : Continuous Φ' :=
        continuous_const.div (continuous_const.add ((continuous_id.div_const δ).pow 2))
          (fun s => by positivity)
      have hIBP : ∀ k : ℕ,
          ∫ x in U, Φ' (moll (r k) (hr k) g x) * pd i (moll (r k) (hr k) g) x * ψ x =
            - ∫ x in U, Φ (moll (r k) (hr k) g x) * pd i ψ x := by
        intro k
        set gk := moll (r k) (hr k) g
        have hgk_cd : ContDiff ℝ 1 gk := (moll_contDiff (r k) (hr k) hg_loc).of_le (by simp)
        have hcomp_cd : ContDiff ℝ 1 (Φ ∘ gk) := hΦ_contDiff.comp hgk_cd
        have hpd_comp : ∀ x : E n, pd i (Φ ∘ gk) x = Φ' (gk x) * pd i gk x := by
          intro x
          have h1 := (hΦ_deriv (gk x)).hasFDerivAt.comp x
            (hgk_cd.differentiable one_ne_zero x).hasFDerivAt
          have h2 : fderiv ℝ (Φ ∘ gk) x =
              ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Φ' (gk x))).comp (fderiv ℝ gk x)) :=
            h1.fderiv
          simp [pd, h2, mul_comm]
        have hglobal := integral_pd_mul_right i hcomp_cd (hψ.of_le (by simp)) hψ_cs
        simp_rw [hpd_comp] at hglobal
        have hL : ∫ x in U, Φ' (gk x) * pd i gk x * ψ x =
            ∫ x : E n, Φ' (gk x) * pd i gk x * ψ x := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
          have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (hψ_sub hm))
          simp [hψ0]
        have hR : ∫ x in U, Φ (gk x) * pd i ψ x =
            ∫ x : E n, Φ (gk x) * pd i ψ x := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
          have hψ0 : pd i ψ x = 0 := image_eq_zero_of_notMem_tsupport
            (fun hm => hx (hψ_sub (pd_tsupport_subset i ψ hm)))
          simp [hψ0]
        rw [hL, hR]
        exact hglobal
      have hRHS_lim : Tendsto (fun k => - ∫ x in U, Φ (moll (r k) (hr k) g x) * pd i ψ x)
          atTop (𝓝 (- ∫ x in U, Φ (g x) * pd i ψ x)) := by
        refine Tendsto.neg ?_
        have hbound_int : Integrable (fun x : E n => (δ * (Real.pi / 2)) * ‖pd i ψ x‖)
            (volume.restrict U) := by
          have hpdψ_int : Integrable (pd i ψ) volume :=
            (pd_contDiff_infty i hψ).continuous.integrable_of_hasCompactSupport
              (pd_hasCompactSupport i hψ_cs)
          exact (hpdψ_int.norm.const_mul _).integrableOn
        refine tendsto_integral_of_dominated_convergence
          (fun x => (δ * (Real.pi / 2)) * ‖pd i ψ x‖) ?_ hbound_int ?_ ?_
        · intro k
          exact ((hΦ_contDiff.continuous.comp
            (moll_contDiff (r k) (hr k) hg_loc).continuous).mul
            (pd_contDiff_infty i hψ).continuous).aestronglyMeasurable
        · intro k
          refine Eventually.of_forall fun x => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hΦ_bdd _) (norm_nonneg _)
        · filter_upwards [ae_restrict_of_ae hae_g] with x hx
          exact ((hΦ_contDiff.continuous.tendsto (g x)).comp hx).mul_const (pd i ψ x)
      have hLHS_lim : Tendsto
          (fun k => ∫ x in U, Φ' (moll (r k) (hr k) g x) * pd i (moll (r k) (hr k) g) x * ψ x)
          atTop (𝓝 (∫ x in U, Φ' (g x) * h x * ψ x)) := by
        have hterm2 : Tendsto (fun k => ∫ x in U, Φ' (moll (r k) (hr k) g x) * h x * ψ x)
            atTop (𝓝 (∫ x in U, Φ' (g x) * h x * ψ x)) := by
          have hh_int : Integrable (fun x => ‖h x‖ * Mψ) (volume.restrict U) := by
            have hh1 : IntegrableOn h U volume := by
              have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hU_fin⟩
              exact (hh.restrict U).integrable one_le_two
            exact hh1.norm.mul_const Mψ
          refine tendsto_integral_of_dominated_convergence (fun x => ‖h x‖ * Mψ) ?_ hh_int ?_ ?_
          · intro k
            exact (((hΦ'_cont.comp (moll_contDiff (r k) (hr k) hg_loc).continuous).aestronglyMeasurable.mul
              hh.aestronglyMeasurable.restrict).mul hψ.continuous.aestronglyMeasurable)
          · intro k
            refine Eventually.of_forall fun x => ?_
            rw [norm_mul, norm_mul]
            calc ‖Φ' (moll (r k) (hr k) g x)‖ * ‖h x‖ * ‖ψ x‖
                ≤ 1 * ‖h x‖ * Mψ := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_right (hΦ'_bdd _) (norm_nonneg _))
                    (hMψ x) (norm_nonneg _) (by positivity)
              _ = ‖h x‖ * Mψ := by rw [one_mul]
          · filter_upwards [ae_restrict_of_ae hae_g] with x hx
            exact (((hΦ'_cont.tendsto (g x)).comp hx).mul_const (h x)).mul_const (ψ x)
        have hdiff0 : Tendsto (fun k =>
            ∫ x in U, Φ' (moll (r k) (hr k) g x) * (pd i (moll (r k) (hr k) g) x - h x) * ψ x)
            atTop (𝓝 0) := by
          have hL1_lim : Tendsto (fun k =>
              ∫ x in U, ‖pd i (moll (r k) (hr k) g) x - h x‖) atTop (𝓝 0) := by
            have hle : ∀ k, (∫ x in U, ‖pd i (moll (r k) (hr k) g) x - h x‖) ≤
                (eLpNorm (pd i (moll (r k) (hr k) g) - h) 2 (volume.restrict U) *
                  (volume U) ^ ((1 : ℝ) / 2)).toReal := by
              intro k
              have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hU_fin⟩
              have hcd : ContDiff ℝ ∞ (pd i (moll (r k) (hr k) g)) :=
                pd_contDiff_infty i (moll_contDiff (r k) (hr k) hg_loc)
              have hmem_k : MemLp (pd i (moll (r k) (hr k) g) - h) 2 (volume.restrict U) := by
                have h1 : MemLp (pd i (moll (r k) (hr k) g)) 2 (volume.restrict U) := by
                  have hbdd_k : ∃ C, ∀ x ∈ closedBall x₀ R, ‖pd i (moll (r k) (hr k) g) x‖ ≤ C := by
                    obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
                      hcd.continuous.continuousOn
                    exact ⟨C, hC⟩
                  obtain ⟨C, hC⟩ := hbdd_k
                  exact MemLp.of_bound hcd.continuous.aestronglyMeasurable C
                    ((ae_restrict_iff' hU_meas).2 (Eventually.of_forall fun x hx =>
                      hC x (ball_subset_closedBall hx)))
                exact h1.sub (hh.restrict U)
              have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict U)
                (f := pd i (moll (r k) (hr k) g) - h) (p := 1) (q := 2)
                one_le_two hmem_k.aestronglyMeasurable
              have hexp : (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
              rw [hexp, Measure.restrict_apply_univ] at hholder
              have hl1 : ∫ x in U, ‖pd i (moll (r k) (hr k) g) x - h x‖ =
                  (eLpNorm (pd i (moll (r k) (hr k) g) - h) 1 (volume.restrict U)).toReal := by
                rw [eLpNorm_one_eq_lintegral_enorm]
                have hint_k : Integrable (fun x => ‖pd i (moll (r k) (hr k) g) x - h x‖)
                    (volume.restrict U) := (hmem_k.integrable one_le_two).norm
                have heq := integral_eq_lintegral_of_nonneg_ae
                  (Eventually.of_forall fun x => norm_nonneg _)
                  hint_k.aestronglyMeasurable
                rw [heq]
                congr 1
                refine lintegral_congr fun x => ?_
                simp [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs]
              rw [hl1]
              have hne_top : eLpNorm (pd i (moll (r k) (hr k) g) - h) 2 (volume.restrict U) *
                  (volume U) ^ ((1 : ℝ) / 2) ≠ ⊤ :=
                ENNReal.mul_ne_top hmem_k.eLpNorm_lt_top.ne
                  (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hU_fin.ne)
              exact ENNReal.toReal_mono hne_top hholder
            have hlim_rhs : Tendsto (fun k =>
                (eLpNorm (pd i (moll (r k) (hr k) g) - h) 2 (volume.restrict U) *
                  (volume U) ^ ((1 : ℝ) / 2)).toReal) atTop (𝓝 0) := by
              have hmul : Tendsto (fun k =>
                  eLpNorm (pd i (moll (r k) (hr k) g) - h) 2 (volume.restrict U) *
                    (volume U) ^ ((1 : ℝ) / 2)) atTop (𝓝 (0 * (volume U) ^ ((1 : ℝ) / 2))) :=
                ENNReal.Tendsto.mul_const hpd_lim
                  (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hU_fin.ne))
              rw [zero_mul] at hmul
              simpa only [Function.comp_def, ENNReal.toReal_zero] using
                (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hmul
            refine squeeze_zero (fun k => integral_nonneg fun x => norm_nonneg _) hle hlim_rhs
          refine squeeze_zero_norm (fun k => ?_) (by simpa using hL1_lim.const_mul Mψ)
          calc ‖∫ x in U, Φ' (moll (r k) (hr k) g x) *
                (pd i (moll (r k) (hr k) g) x - h x) * ψ x‖
              ≤ ∫ x in U, ‖Φ' (moll (r k) (hr k) g x) *
                (pd i (moll (r k) (hr k) g) x - h x) * ψ x‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ x in U, Mψ * ‖pd i (moll (r k) (hr k) g) x - h x‖ := by
                have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hU_fin⟩
                have hcd : ContDiff ℝ ∞ (pd i (moll (r k) (hr k) g)) :=
                  pd_contDiff_infty i (moll_contDiff (r k) (hr k) hg_loc)
                have hmem_k : MemLp (pd i (moll (r k) (hr k) g) - h) 2 (volume.restrict U) := by
                  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
                    hcd.continuous.continuousOn
                  have h1 : MemLp (pd i (moll (r k) (hr k) g)) 2 (volume.restrict U) :=
                    MemLp.of_bound hcd.continuous.aestronglyMeasurable C
                      ((ae_restrict_iff' hU_meas).2 (Eventually.of_forall fun x hx =>
                        hC x (ball_subset_closedBall hx)))
                  exact h1.sub (hh.restrict U)
                have hint_r : Integrable (fun x => Mψ * ‖pd i (moll (r k) (hr k) g) x - h x‖)
                    (volume.restrict U) := ((hmem_k.integrable one_le_two).norm).const_mul Mψ
                have hint_l : Integrable (fun x => ‖Φ' (moll (r k) (hr k) g x) *
                    (pd i (moll (r k) (hr k) g) x - h x) * ψ x‖) (volume.restrict U) := by
                  refine hint_r.mono' ?_ (Eventually.of_forall fun x => ?_)
                  · exact ((((hΦ'_cont.comp
                      (moll_contDiff (r k) (hr k) hg_loc).continuous).aestronglyMeasurable.mul
                      hmem_k.aestronglyMeasurable).mul
                      hψ.continuous.aestronglyMeasurable)).norm
                  · simp only [norm_norm, norm_mul]
                    calc ‖Φ' (moll (r k) (hr k) g x)‖ *
                          ‖pd i (moll (r k) (hr k) g) x - h x‖ * ‖ψ x‖
                        ≤ 1 * ‖pd i (moll (r k) (hr k) g) x - h x‖ * Mψ := by
                          refine mul_le_mul (mul_le_mul_of_nonneg_right (hΦ'_bdd _) (norm_nonneg _))
                            (hMψ x) (norm_nonneg _) (by positivity)
                      _ = Mψ * ‖pd i (moll (r k) (hr k) g) x - h x‖ := by ring
                refine integral_mono hint_l hint_r fun x => ?_
                rw [norm_mul, norm_mul]
                calc ‖Φ' (moll (r k) (hr k) g x)‖ *
                      ‖pd i (moll (r k) (hr k) g) x - h x‖ * ‖ψ x‖
                    ≤ 1 * ‖pd i (moll (r k) (hr k) g) x - h x‖ * Mψ := by
                      refine mul_le_mul (mul_le_mul_of_nonneg_right (hΦ'_bdd _) (norm_nonneg _))
                        (hMψ x) (norm_nonneg _) (by positivity)
                  _ = Mψ * ‖pd i (moll (r k) (hr k) g) x - h x‖ := by ring
            _ = Mψ * ∫ x in U, ‖pd i (moll (r k) (hr k) g) x - h x‖ := integral_const_mul _ _
        have hsum_eq : ∀ k,
            ∫ x in U, Φ' (moll (r k) (hr k) g x) * pd i (moll (r k) (hr k) g) x * ψ x =
              (∫ x in U, Φ' (moll (r k) (hr k) g x) * (pd i (moll (r k) (hr k) g) x - h x) * ψ x) +
              (∫ x in U, Φ' (moll (r k) (hr k) g x) * h x * ψ x) := by
          intro k
          have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hU_fin⟩
          have hcd : ContDiff ℝ ∞ (pd i (moll (r k) (hr k) g)) :=
            pd_contDiff_infty i (moll_contDiff (r k) (hr k) hg_loc)
          obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
            hcd.continuous.continuousOn
          have h1 : MemLp (pd i (moll (r k) (hr k) g)) 2 (volume.restrict U) :=
            MemLp.of_bound hcd.continuous.aestronglyMeasurable C
              ((ae_restrict_iff' hU_meas).2 (Eventually.of_forall fun x hx =>
                hC x (ball_subset_closedBall hx)))
          have hmem_k := h1.sub (hh.restrict U)
          have hint1 : Integrable (fun x => Φ' (moll (r k) (hr k) g x) *
              (pd i (moll (r k) (hr k) g) x - h x) * ψ x) (volume.restrict U) := by
            refine (((hmem_k.integrable one_le_two).norm).const_mul Mψ).mono' ?_
              (Eventually.of_forall fun x => ?_)
            · exact (((hΦ'_cont.comp
                (moll_contDiff (r k) (hr k) hg_loc).continuous).aestronglyMeasurable.mul
                hmem_k.aestronglyMeasurable).mul hψ.continuous.aestronglyMeasurable)
            · rw [norm_mul, norm_mul]
              calc ‖Φ' (moll (r k) (hr k) g x)‖ *
                    ‖pd i (moll (r k) (hr k) g) x - h x‖ * ‖ψ x‖
                  ≤ 1 * ‖pd i (moll (r k) (hr k) g) x - h x‖ * Mψ := by
                    refine mul_le_mul (mul_le_mul_of_nonneg_right (hΦ'_bdd _) (norm_nonneg _))
                      (hMψ x) (norm_nonneg _) (by positivity)
                _ = Mψ * ‖pd i (moll (r k) (hr k) g) x - h x‖ := by ring
          have hint2 : Integrable (fun x => Φ' (moll (r k) (hr k) g x) * h x * ψ x)
              (volume.restrict U) := by
            refine ((((hh.restrict U).integrable one_le_two).norm).const_mul Mψ).mono' ?_
              (Eventually.of_forall fun x => ?_)
            · exact (((hΦ'_cont.comp
                (moll_contDiff (r k) (hr k) hg_loc).continuous).aestronglyMeasurable.mul
                (hh.restrict U).aestronglyMeasurable).mul hψ.continuous.aestronglyMeasurable)
            · rw [norm_mul, norm_mul]
              calc ‖Φ' (moll (r k) (hr k) g x)‖ * ‖h x‖ * ‖ψ x‖
                  ≤ 1 * ‖h x‖ * Mψ := by
                    refine mul_le_mul (mul_le_mul_of_nonneg_right (hΦ'_bdd _) (norm_nonneg _))
                      (hMψ x) (norm_nonneg _) (by positivity)
                _ = Mψ * ‖h x‖ := by ring
          rw [← integral_add hint1 hint2]
          congr 1; ext x; ring
        simp_rw [hsum_eq]
        simpa using hdiff0.add hterm2
      have hLHS_lim' : Tendsto (fun k => - ∫ x in U, Φ (moll (r k) (hr k) g x) * pd i ψ x)
          atTop (𝓝 (∫ x in U, Φ' (g x) * h x * ψ x)) := by
        simpa [hIBP] using hLHS_lim
      exact tendsto_nhds_unique hLHS_lim' hRHS_lim
    -- Now send δ = 1 / (m + 1) → 0
    let δ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
    have hδ_pos : ∀ m, 0 < δ m := fun m => by positivity
    have hδ_lim : Tendsto δ atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hLHS_m : Tendsto (fun m => ∫ x in U, (1 / (1 + (g x / δ m) ^ 2)) * h x * ψ x)
        atTop (𝓝 (∫ x in U, (if g x = 0 then h x else 0) * ψ x)) := by
      have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hU_fin⟩
      have hbound : Integrable (fun x => ‖h x‖ * Mψ) (volume.restrict U) :=
        (((hh.restrict U).integrable one_le_two).norm).mul_const Mψ
      refine tendsto_integral_of_dominated_convergence (fun x => ‖h x‖ * Mψ) ?_ hbound ?_ ?_
      · intro m
        have hcont_m : Continuous (fun s : ℝ => 1 / (1 + (s / δ m) ^ 2)) :=
          continuous_const.div (continuous_const.add ((continuous_id.div_const (δ m)).pow 2))
            (fun s => by positivity)
        exact ((hcont_m.comp_aestronglyMeasurable hg_loc.aestronglyMeasurable.restrict).mul
          (hh.restrict U).aestronglyMeasurable).mul hψ.continuous.aestronglyMeasurable
      · intro m
        refine Eventually.of_forall fun x => ?_
        rw [norm_mul, norm_mul]
        have h1 : ‖1 / (1 + (g x / δ m) ^ 2)‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
          rw [div_le_one (by positivity)]
          linarith [sq_nonneg (g x / δ m)]
        calc ‖1 / (1 + (g x / δ m) ^ 2)‖ * ‖h x‖ * ‖ψ x‖
            ≤ 1 * ‖h x‖ * Mψ := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
                (hMψ x) (norm_nonneg _) (by positivity)
          _ = ‖h x‖ * Mψ := by rw [one_mul]
      · refine Eventually.of_forall fun x => ?_
        by_cases hgx : g x = 0
        · simp [hgx]
        · simp only [hgx, ↓reduceIte, zero_mul]
          have h1 : Tendsto (fun m : ℕ => 1 / (1 + (g x / δ m) ^ 2)) atTop (𝓝 0) := by
            have hsq : Tendsto (fun m : ℕ => (1 + (g x / δ m) ^ 2)) atTop atTop := by
              have hdiv : ∀ m : ℕ, g x / δ m = ((m : ℝ) + 1) * g x := fun m => by
                simp only [δ]; field_simp
              simp_rw [hdiv]
              have hpos : 0 < (g x) ^ 2 := sq_pos_of_ne_zero hgx
              have hmul : Tendsto (fun m : ℕ => (((m : ℝ) + 1) ^ 2) * (g x) ^ 2) atTop atTop := by
                have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)) atTop atTop :=
                  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
                have h2 : Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ 2) atTop atTop := by
                  simpa [sq] using h1.atTop_mul_atTop₀ h1
                exact h2.atTop_mul_const hpos
              have heq : (fun m : ℕ => 1 + (((m : ℝ) + 1) * g x) ^ 2) =
                  fun m : ℕ => 1 + (((m : ℝ) + 1) ^ 2) * (g x) ^ 2 := by
                ext m; ring
              rw [heq]
              exact tendsto_atTop_add_const_left atTop 1 hmul
            exact (tendsto_inv_atTop_zero.comp hsq).congr (fun m => by simp [one_div])
          simpa using (h1.mul_const (h x)).mul_const (ψ x)
    have hRHS_m : Tendsto (fun m => - ∫ x in U, (δ m * Real.arctan (g x / δ m)) * pd i ψ x)
        atTop (𝓝 0) := by
      have hpdψ_int : Integrable (fun x => ‖pd i ψ x‖) (volume.restrict U) :=
        ((pd_contDiff_infty i hψ).continuous.integrable_of_hasCompactSupport
          (pd_hasCompactSupport i hψ_cs)).norm.integrableOn
      have h0 : Tendsto (fun m => ∫ x in U, (δ m * Real.arctan (g x / δ m)) * pd i ψ x)
          atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun m => ?_)
          (by simpa using (hδ_lim.mul_const (Real.pi / 2)).mul_const (∫ x in U, ‖pd i ψ x‖))
        calc ‖∫ x in U, (δ m * Real.arctan (g x / δ m)) * pd i ψ x‖
            ≤ ∫ x in U, ‖(δ m * Real.arctan (g x / δ m)) * pd i ψ x‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x in U, (δ m * (Real.pi / 2)) * ‖pd i ψ x‖ := by
              have hint_r : Integrable (fun x => (δ m * (Real.pi / 2)) * ‖pd i ψ x‖)
                  (volume.restrict U) := hpdψ_int.const_mul _
              have hint_l : Integrable (fun x => ‖(δ m * Real.arctan (g x / δ m)) * pd i ψ x‖)
                  (volume.restrict U) := by
                refine hint_r.mono' ?_ (Eventually.of_forall fun x => ?_)
                · have hcm : Continuous (fun s : ℝ => δ m * Real.arctan (s / δ m)) :=
                    continuous_const.mul (Real.continuous_arctan.comp (continuous_id.div_const _))
                  exact ((hcm.comp_aestronglyMeasurable hg_loc.aestronglyMeasurable.restrict).mul
                    (pd_contDiff_infty i hψ).continuous.aestronglyMeasurable).norm
                · simp only [norm_mul, Real.norm_eq_abs, abs_abs,
                    abs_of_pos (hδ_pos m)]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left
                      (le_of_lt (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩))
                      (hδ_pos m).le) (abs_nonneg _)
              refine integral_mono hint_l hint_r fun x => ?_
              simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (hδ_pos m)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (le_of_lt (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩))
                  (hδ_pos m).le) (abs_nonneg _)
          _ = (δ m * (Real.pi / 2)) * ∫ x in U, ‖pd i ψ x‖ := integral_const_mul _ _
      simpa using h0.neg
    have hRHS_m' : Tendsto (fun m => ∫ x in U, (1 / (1 + (g x / δ m) ^ 2)) * h x * ψ x)
        atTop (𝓝 0) :=
      hRHS_m.congr fun m => (hstep_delta (δ m) (hδ_pos m)).symm
    exact tendsto_nhds_unique hLHS_m hRHS_m'
  -- Now mollify f = U.indicator (fun x => if gm x = 0 then h x else 0)
  let gm : E n → ℝ := hg_loc.aestronglyMeasurable.mk g
  have hgm_meas : MeasurableSet {x : E n | gm x = 0} :=
    hg_loc.aestronglyMeasurable.stronglyMeasurable_mk.measurable (measurableSet_singleton 0)
  have hgm_ae : g =ᵐ[volume] gm := hg_loc.aestronglyMeasurable.ae_eq_mk
  let f : E n → ℝ := U.indicator (fun x => if gm x = 0 then h x else 0)
  have hf_int : Integrable f volume := by
    have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hU_fin⟩
    rw [integrable_indicator_iff hU_meas]
    refine ((hh.restrict U).integrable one_le_two).norm.mono' ?_ (Eventually.of_forall fun x => ?_)
    · have heq : (fun x => if gm x = 0 then h x else 0) = ({x | gm x = 0}).indicator h := by
        ext x; simp [Set.indicator]
      rw [heq]
      exact (hh.restrict U).aestronglyMeasurable.indicator hgm_meas
    · split_ifs <;> simp
  have hf_loc : LocallyIntegrable f volume := hf_int.locallyIntegrable
  let ρr : ℕ → ℝ := fun k => (R / 2) / ((k : ℝ) + 2)
  have hρr_pos : ∀ k, 0 < ρr k := fun k => by positivity
  have hρr_lt : ∀ k, ρr k < R / 2 := fun k => by
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith
    exact div_lt_self (half_pos hR) hk
  have hρr_lim : Tendsto ρr atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h.congr fun k => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    simpa [ρr, div_eq_mul_inv] using h1.const_mul (R / 2)
  have hmoll_f_zero : ∀ k, ∀ x ∈ ball x₀ (R / 2), moll (ρr k) (hρr_pos k) f x = 0 := by
    intro k x hx
    rw [moll_apply]
    let ψ : E n → ℝ := fun y => (bump (ρr k) (hρr_pos k)).normed volume (x - y)
    have hψ_cd : ContDiff ℝ ∞ ψ :=
      (bump (ρr k) (hρr_pos k)).contDiff_normed.comp (contDiff_const.sub contDiff_id)
    have hψ_sub_ball : tsupport ψ ⊆ closedBall x (ρr k) :=
      tsupport_bump_sub_subset (x := x) (hρr_pos k)
    have hψ_cs : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (ρr k))
        ((subset_tsupport _).trans hψ_sub_ball)
    have hψ_sub_U : tsupport ψ ⊆ U := by
      intro y hy
      have hy1 := hψ_sub_ball hy
      simp only [mem_closedBall] at hy1
      simp only [U, mem_ball] at hx ⊢
      have htri := dist_triangle y x x₀
      linarith [hρr_lt k]
    have h1 : ∫ t : E n, f t * ψ t = ∫ t in U, (if gm t = 0 then h t else 0) * ψ t := by
      rw [← integral_indicator hU_meas]
      congr 1; ext t
      by_cases ht : t ∈ U <;> simp [f, ht]
    rw [h1]
    have h2 : ∫ t in U, (if gm t = 0 then h t else 0) * ψ t =
        ∫ t in U, (if g t = 0 then h t else 0) * ψ t := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hgm_ae] with t ht
      simp [ht]
    rw [h2]
    exact hint_zero ψ hψ_cd hψ_cs hψ_sub_U
  have hae_f : ∀ᵐ x ∂volume, Tendsto (fun k => moll (ρr k) (hρr_pos k) f x) atTop (𝓝 (f x)) := by
    refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := fun k => bump (ρr k) (hρr_pos k)) (K := 2) (by simpa [bump] using hρr_lim) ?_ hf_loc
    exact Eventually.of_forall fun k => by simp [bump]; linarith
  filter_upwards [ae_restrict_of_ae hae_f, ae_restrict_of_ae hgm_ae,
    ae_restrict_mem measurableSet_ball] with x hx_lim hx_gm hx_ball hg0
  have hf0 : f x = 0 := by
    have hlim0 : Tendsto (fun k => moll (ρr k) (hρr_pos k) f x) atTop (𝓝 0) := by
      simp [hmoll_f_zero _ x hx_ball]
    exact tendsto_nhds_unique hx_lim hlim0
  have hxU : x ∈ U := by
    simp only [U, mem_ball] at hx_ball ⊢
    linarith
  have hgm0 : gm x = 0 := by rw [← hx_gm, hg0]
  simp only [f, indicator_of_mem hxU, hgm0, ↓reduceIte] at hf0
  exact hf0

set_option maxHeartbeats 800000 in
lemma local_zero_on_ball {n : ℕ} {Ω : Set (E n)} (hΩ_open : IsOpen Ω)
    {u : E n → ℝ} {Du : E n → E n} {ũ : E n → ℝ}
    (hu : MemH01 Ω u Du) (hũ : MemLp ũ 2 (volume.restrict Ω))
    (hpde : ∀ v, IsTestFn Ω v → ∫ x in Ω, ⟪Du x, gradient v x⟫ = ∫ x in Ω, ũ x * v x)
    {Γ : Set (E n)} (hΓ_meas : MeasurableSet Γ) (hΓ_sub : Γ ⊆ Ω)
    (hDu_zero : ∀ᵐ x ∂(volume.restrict Γ), Du x = 0)
    {x₀ : E n} {R : ℝ} (hR : 0 < R) (hball : closedBall x₀ (3 * R) ⊆ Ω) :
    ∀ᵐ x ∂(volume.restrict (Γ ∩ ball x₀ (R / 2))), ũ x = 0 := by
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  let u0 : E n → ℝ := Ω.indicator u
  let Du0 : Fin n → E n → ℝ := fun i => Ω.indicator (fun x => Du x i)
  let ut0 : E n → ℝ := Ω.indicator ũ
  have hu0_mem : MemLp u0 2 volume := (memLp_indicator_iff_restrict hΩ_meas).2 hu.1
  have hDu0_mem : ∀ i : Fin n, MemLp (Du0 i) 2 volume := fun i => by
    rw [memLp_indicator_iff_restrict hΩ_meas]
    have hcomp : MemLp (fun x => Du x i) 2 (volume.restrict Ω) := by
      have hproj : Continuous (fun v : E n => v i) := EuclideanSpace.proj i |>.continuous
      refine ⟨hproj.comp_aestronglyMeasurable hu.2.1.aestronglyMeasurable, ?_⟩
      refine (eLpNorm_mono fun x => ?_).trans_lt hu.2.1.eLpNorm_lt_top
      exact PiLp.norm_apply_le (Du x) i
    exact hcomp
  have hut0_mem : MemLp ut0 2 volume := (memLp_indicator_iff_restrict hΩ_meas).2 hũ
  -- Mollification identities on ball x₀ (2 * R)
  let r : ℕ → ℝ := fun k => R / ((k : ℝ) + 2)
  have hr_pos : ∀ k, 0 < r k := fun k => by positivity
  have hr_lt : ∀ k, r k < R := fun k => div_lt_self hR (by linarith)
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h.congr fun k => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    simpa [r, div_eq_mul_inv] using h1.const_mul R
  let uk : ℕ → E n → ℝ := fun k => moll (r k) (hr_pos k) u0
  let Duk : ℕ → Fin n → E n → ℝ := fun k i => moll (r k) (hr_pos k) (Du0 i)
  let utk : ℕ → E n → ℝ := fun k => moll (r k) (hr_pos k) ut0
  have hpd_uk : ∀ k i, ∀ x ∈ ball x₀ (2 * R), pd i (uk k) x = Duk k i x := by
    intro k i x hx
    rw [pd_moll i (r k) (hr_pos k) (hu0_mem.locallyIntegrable one_le_two) x]
    let vx : E n → ℝ := fun y => (bump (r k) (hr_pos k)).normed volume (x - y)
    have hvx : IsTestFn Ω vx := isTestFn_bump_sub hball hx (hr_pos k) (hr_lt k)
    have hweak := hu.2.2.1 vx hvx i
    have hpd_vx : ∀ y : E n, fderiv ℝ vx y (basisVec i) =
        - pd i ((bump (r k) (hr_pos k)).normed volume) (x - y) := fun y =>
      pd_comp_sub i ((bump (r k) (hr_pos k)).contDiff_normed (n := 1)) x y
    simp_rw [hpd_vx, mul_neg, integral_neg, neg_inj] at hweak
    have hL : ∫ t : E n, u0 t * pd i ((bump (r k) (hr_pos k)).normed volume) (x - t) =
        ∫ t in Ω, u t * pd i ((bump (r k) (hr_pos k)).normed volume) (x - t) := by
      rw [← integral_indicator hΩ_meas]
      congr 1; ext t; by_cases ht : t ∈ Ω <;> simp [u0, ht]
    have hR' : Duk k i x = ∫ t in Ω, Du t i * vx t := by
      dsimp only [Duk]
      rw [moll_apply, ← integral_indicator hΩ_meas]
      congr 1; ext t; by_cases ht : t ∈ Ω <;> simp [Du0, vx, ht]
    rw [hL, hweak, hR']
  have hlap_uk : ∀ k, ∀ x ∈ ball x₀ (2 * R), ∑ i : Fin n, pd i (pd i (uk k)) x = - utk k x := by
    intro k x hx
    have hpd2 : ∀ i : Fin n, pd i (pd i (uk k)) x = pd i (Duk k i) x := by
      intro i
      refine pd_eq_of_eventuallyEq i ?_
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact hpd_uk k i y hy
    simp_rw [hpd2]
    let vx : E n → ℝ := fun y => (bump (r k) (hr_pos k)).normed volume (x - y)
    have hvx : IsTestFn Ω vx := isTestFn_bump_sub hball hx (hr_pos k) (hr_lt k)
    have hpd_Duk : ∀ i : Fin n, pd i (Duk k i) x =
        - ∫ y in Ω, Du y i * pd i vx y := by
      intro i
      rw [pd_moll i (r k) (hr_pos k) ((hDu0_mem i).locallyIntegrable one_le_two) x]
      have hpd_vx : ∀ y : E n, pd i vx y =
          - pd i ((bump (r k) (hr_pos k)).normed volume) (x - y) := fun y =>
        pd_comp_sub i ((bump (r k) (hr_pos k)).contDiff_normed (n := 1)) x y
      simp_rw [hpd_vx, mul_neg, integral_neg, neg_neg]
      rw [← integral_indicator hΩ_meas]
      congr 1; ext y; by_cases hy : y ∈ Ω <;> simp [Du0, hy]
    simp_rw [hpd_Duk]
    rw [Finset.sum_neg_distrib]
    have hint_i : ∀ i : Fin n, IntegrableOn (fun y => Du y i * pd i vx y) Ω volume := by
      intro i
      have h1 : Integrable (fun y => Du0 i y * pd i vx y) volume := by
        have hpdvx_cs : HasCompactSupport (pd i vx) := pd_hasCompactSupport i hvx.2.1
        obtain ⟨C, hC⟩ := hpdvx_cs.exists_bound_of_continuous (pd_contDiff_infty i hvx.1).continuous
        have hmem_pd : MemLp (pd i vx) 2 volume :=
          (pd_contDiff_infty i hvx.1).continuous.memLp_of_hasCompactSupport hpdvx_cs
        exact (hDu0_mem i).integrable_mul hmem_pd
      rw [← integrable_indicator_iff hΩ_meas]
      refine h1.congr (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ Ω <;> simp [Du0, hy]
    rw [← integral_finsetSum _ (fun i _ => hint_i i)]
    have hsum_eq : (fun y => ∑ i : Fin n, Du y i * pd i vx y) =
        fun y => ⟪Du y, gradient vx y⟫ := by
      ext y; exact (inner_gradient_eq_sum (Du y) vx y).symm
    rw [hsum_eq, hpde vx hvx]
    congr 1
    dsimp only [utk]
    rw [moll_apply, ← integral_indicator hΩ_meas]
    congr 1; ext y; by_cases hy : y ∈ Ω <;> simp [ut0, vx, hy]
  -- Smooth cutoff η with η = 1 on closedBall x₀ R, tsupport η = closedBall x₀ (3R/2) ⊂ ball x₀ (2R)
  let η : ContDiffBump x₀ := ⟨R, 3 * R / 2, hR, by linarith⟩
  have hη_cd : ContDiff ℝ ∞ (η : E n → ℝ) := η.contDiff
  have hη_cs : HasCompactSupport (η : E n → ℝ) := η.hasCompactSupport
  have hη_sub : tsupport (η : E n → ℝ) ⊆ ball x₀ (2 * R) := by
    rw [η.tsupport_eq]
    intro y hy
    simp only [mem_closedBall, mem_ball, η] at hy ⊢
    linarith
  let wk : ℕ → E n → ℝ := fun k x => η x * uk k x
  have hwk_cd : ∀ k, ContDiff ℝ ∞ (wk k) := fun k =>
    hη_cd.mul (moll_contDiff (r k) (hr_pos k) (hu0_mem.locallyIntegrable one_le_two))
  have hwk_cs : ∀ k, HasCompactSupport (wk k) := fun k => hη_cs.mul_right
  -- Explicit formula for Δ(wk k) on ALL of E n
  let lapW : ℕ → E n → ℝ := fun k x => ∑ i : Fin n, pd i (pd i (wk k)) x
  let lapLim : E n → ℝ := fun x =>
    (∑ i : Fin n, pd i (pd i η) x) * u0 x +
      2 * (∑ i : Fin n, pd i η x * Du0 i x) - η x * ut0 x
  have hlapW_eq : ∀ k x, lapW k x =
      (∑ i : Fin n, pd i (pd i η) x) * uk k x +
        2 * (∑ i : Fin n, pd i η x * Duk k i x) - η x * utk k x := by
    intro k x
    by_cases hx : x ∈ ball x₀ (2 * R)
    · have huk_cd := moll_contDiff (r k) (hr_pos k) (hu0_mem.locallyIntegrable one_le_two)
      have hterm : ∀ i : Fin n, pd i (pd i (wk k)) x =
          pd i (pd i η) x * uk k x + 2 * (pd i η x * Duk k i x) +
            η x * pd i (pd i (uk k)) x := by
        intro i
        have hpd1 : pd i (wk k) = fun y => pd i η y * uk k y + η y * pd i (uk k) y := by
          ext y
          exact pd_mul i (hη_cd.differentiable (by simp) y) (huk_cd.differentiable (by simp) y)
        rw [hpd1]
        have hda : DifferentiableAt ℝ (fun y => pd i η y * uk k y) x :=
          ((pd_contDiff_infty i hη_cd).differentiable (by simp) x).mul
            (huk_cd.differentiable (by simp) x)
        have hdb : DifferentiableAt ℝ (fun y => η y * pd i (uk k) y) x :=
          (hη_cd.differentiable (by simp) x).mul
            ((pd_contDiff_infty i huk_cd).differentiable (by simp) x)
        rw [pd_add i hda hdb,
          pd_mul i ((pd_contDiff_infty i hη_cd).differentiable (by simp) x)
            (huk_cd.differentiable (by simp) x),
          pd_mul i (hη_cd.differentiable (by simp) x)
            ((pd_contDiff_infty i huk_cd).differentiable (by simp) x),
          hpd_uk k i x hx]
        ring
      simp only [lapW, hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hlap_uk k x hx]
      ring
    · have hnot : x ∉ tsupport (η : E n → ℝ) := fun hm => hx (hη_sub hm)
      have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hpdη0 : ∀ i : Fin n, pd i η x = 0 := fun i =>
        image_eq_zero_of_notMem_tsupport (fun hm => hnot (pd_tsupport_subset i η hm))
      have hpd2η0 : ∀ i : Fin n, pd i (pd i η) x = 0 := fun i =>
        image_eq_zero_of_notMem_tsupport
          (fun hm => hnot (pd_tsupport_subset i η (pd_tsupport_subset i (pd i η) hm)))
      have hwk0 : ∀ i : Fin n, pd i (pd i (wk k)) x = 0 := fun i => by
        have hsub_w : tsupport (wk k) ⊆ tsupport (η : E n → ℝ) := by
          refine closure_minimal ?_ isClosed_closure
          intro y hy
          simp only [Function.mem_support, ne_eq, wk, mul_eq_zero, not_or] at hy
          exact subset_tsupport _ hy.1
        exact image_eq_zero_of_notMem_tsupport
          (fun hm => hnot (hsub_w (pd_tsupport_subset i (wk k) (pd_tsupport_subset i (pd i (wk k)) hm))))
      simp [lapW, hwk0, hη0, hpdη0, hpd2η0]
  -- Show eLpNorm (lapW k - lapLim) 2 volume → 0
  have hlapW_lim : Tendsto (fun k => eLpNorm (lapW k - lapLim) 2 volume) atTop (𝓝 0) := by
    have hmul_tendsto : ∀ (b : E n → ℝ) (f : E n → ℝ),
        Continuous b → HasCompactSupport b → MemLp f 2 volume →
        Tendsto (fun k => eLpNorm (fun x => b x * (moll (r k) (hr_pos k) f x - f x)) 2 volume)
          atTop (𝓝 0) := by
      intro b f hb_cont hb_cs hf_mem
      obtain ⟨C, hC⟩ := hb_cs.exists_bound_of_continuous hb_cont
      have hC_nn : 0 ≤ C := (norm_nonneg (b x₀)).trans (hC x₀)
      have hlim_f := tendsto_eLpNorm_moll_sub hf_mem hr_pos hr_lim
      have hmul_lim : Tendsto (fun k => ENNReal.ofReal C * eLpNorm (moll (r k) (hr_pos k) f - f) 2 volume)
          atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul hlim_f (Or.inr ENNReal.ofReal_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul_lim
        (fun _ => bot_le) (fun k => ?_)
      exact eLpNorm_mul_le_of_bdd hC_nn hC hb_cont.aestronglyMeasurable
        ((memLp_moll (r k) (hr_pos k) hf_mem).sub hf_mem).aestronglyMeasurable
    have h1 := hmul_tendsto (fun x => ∑ i : Fin n, pd i (pd i η) x) u0
      (continuous_finsetSum _ fun i _ => (pd_contDiff_infty i (pd_contDiff_infty i hη_cd)).continuous)
      (by
        have hfun : (fun x => ∑ i : Fin n, pd i (pd i η) x) = ∑ i : Fin n, pd i (pd i η) := by
          ext x; simp [Finset.sum_apply]
        rw [hfun]
        exact HasCompactSupport.finset_sum (s := (Finset.univ : Finset (Fin n)))
          (f := fun i => pd i (pd i η))
          (fun i _ => pd_hasCompactSupport i (pd_hasCompactSupport i hη_cs)))
      hu0_mem
    have h2 : ∀ i : Fin n, Tendsto (fun k =>
        eLpNorm (fun x => (2 * pd i η x) * (Duk k i x - Du0 i x)) 2 volume) atTop (𝓝 0) := fun i =>
      hmul_tendsto (fun x => 2 * pd i η x) (Du0 i)
        (continuous_const.mul (pd_contDiff_infty i hη_cd).continuous)
        ((pd_hasCompactSupport i hη_cs).mul_left) (hDu0_mem i)
    have h3 := hmul_tendsto (η : E n → ℝ) ut0 hη_cd.continuous hη_cs hut0_mem
    -- Bound eLpNorm (lapW k - lapLim) by sum of these terms
    have hsum_lim : Tendsto (fun k =>
        eLpNorm (fun x => (∑ i : Fin n, pd i (pd i η) x) * (uk k x - u0 x)) 2 volume +
        (∑ i : Fin n, eLpNorm (fun x => (2 * pd i η x) * (Duk k i x - Du0 i x)) 2 volume) +
        eLpNorm (fun x => η x * (utk k x - ut0 x)) 2 volume) atTop (𝓝 0) := by
      have h2sum : Tendsto (fun k =>
          ∑ i : Fin n, eLpNorm (fun x => (2 * pd i η x) * (Duk k i x - Du0 i x)) 2 volume)
          atTop (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.univ : Finset (Fin n)) (fun i _ => h2 i)
      simpa using (h1.add h2sum).add h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun _ => bot_le) (fun k => ?_)
    have hdiff_eq : lapW k - lapLim =
        ((fun x => (∑ i : Fin n, pd i (pd i η) x) * (uk k x - u0 x)) +
         (fun x => ∑ i : Fin n, (2 * pd i η x) * (Duk k i x - Du0 i x))) -
        (fun x => η x * (utk k x - ut0 x)) := by
      ext x
      simp only [Pi.sub_apply, Pi.add_apply, hlapW_eq, lapLim]
      have hsum2 : ∑ i : Fin n, 2 * pd i η x * (Duk k i x - Du0 i x) =
          2 * (∑ i : Fin n, pd i η x * Duk k i x) - 2 * (∑ i : Fin n, pd i η x * Du0 i x) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    rw [hdiff_eq]
    have hm1 : AEStronglyMeasurable (fun x => (∑ i : Fin n, pd i (pd i η) x) * (uk k x - u0 x)) volume :=
      (continuous_finsetSum _ fun i _ =>
        (pd_contDiff_infty i (pd_contDiff_infty i hη_cd)).continuous).aestronglyMeasurable.mul
        ((memLp_moll (r k) (hr_pos k) hu0_mem).sub hu0_mem).aestronglyMeasurable
    have hm2i : ∀ i : Fin n, AEStronglyMeasurable
        (fun x => (2 * pd i η x) * (Duk k i x - Du0 i x)) volume := fun i =>
      (continuous_const.mul (pd_contDiff_infty i hη_cd).continuous).aestronglyMeasurable.mul
        ((memLp_moll (r k) (hr_pos k) (hDu0_mem i)).sub (hDu0_mem i)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable
        (fun x => ∑ i : Fin n, (2 * pd i η x) * (Duk k i x - Du0 i x)) volume :=
      Finset.aestronglyMeasurable_fun_sum _ (fun i _ => hm2i i)
    have hm3 : AEStronglyMeasurable (fun x => η x * (utk k x - ut0 x)) volume :=
      hη_cd.continuous.aestronglyMeasurable.mul
        ((memLp_moll (r k) (hr_pos k) hut0_mem).sub hut0_mem).aestronglyMeasurable
    calc eLpNorm (((fun x => (∑ i : Fin n, pd i (pd i η) x) * (uk k x - u0 x)) +
            (fun x => ∑ i : Fin n, (2 * pd i η x) * (Duk k i x - Du0 i x))) -
            (fun x => η x * (utk k x - ut0 x))) 2 volume
        ≤ eLpNorm ((fun x => (∑ i : Fin n, pd i (pd i η) x) * (uk k x - u0 x)) +
            (fun x => ∑ i : Fin n, (2 * pd i η x) * (Duk k i x - Du0 i x))) 2 volume +
          eLpNorm (fun x => η x * (utk k x - ut0 x)) 2 volume :=
          eLpNorm_sub_le (hm1.add hm2) hm3 (by norm_num)
      _ ≤ (eLpNorm (fun x => (∑ i : Fin n, pd i (pd i η) x) * (uk k x - u0 x)) 2 volume +
            eLpNorm (fun x => ∑ i : Fin n, (2 * pd i η x) * (Duk k i x - Du0 i x)) 2 volume) +
          eLpNorm (fun x => η x * (utk k x - ut0 x)) 2 volume := by
          gcongr
          exact eLpNorm_add_le hm1 hm2 (by norm_num)
      _ ≤ (eLpNorm (fun x => (∑ i : Fin n, pd i (pd i η) x) * (uk k x - u0 x)) 2 volume +
            ∑ i : Fin n, eLpNorm (fun x => (2 * pd i η x) * (Duk k i x - Du0 i x)) 2 volume) +
          eLpNorm (fun x => η x * (utk k x - ut0 x)) 2 volume := by
          gcongr
          have hsum_fn : (fun x => ∑ i : Fin n, (2 * pd i η x) * (Duk k i x - Du0 i x)) =
              ∑ i : Fin n, (fun x => (2 * pd i η x) * (Duk k i x - Du0 i x)) := by
            ext x; simp [Finset.sum_apply]
          rw [hsum_fn]
          exact eLpNorm_sum_le (fun i _ => hm2i i) (by norm_num)
  -- For each i, pd i (pd i (wk k)) is Cauchy in Lp ℝ 2 volume, hence converges to some H i
  have hH_exists : ∀ i : Fin n, ∃ H : E n → ℝ, MemLp H 2 volume ∧
      Tendsto (fun k => eLpNorm (pd i (pd i (wk k)) - H) 2 volume) atTop (𝓝 0) := by
    intro i
    have hmem_k : ∀ k, MemLp (pd i (pd i (wk k))) 2 volume := fun k =>
      (pd_contDiff_infty i (pd_contDiff_infty i (hwk_cd k))).continuous.memLp_of_hasCompactSupport
        (pd_hasCompactSupport i (pd_hasCompactSupport i (hwk_cs k)))
    let seq : ℕ → Lp ℝ 2 volume := fun k => (hmem_k k).toLp (pd i (pd i (wk k)))
    have hcauchy : CauchySeq seq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hε3 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 3) := ENNReal.ofReal_pos.2 (by positivity)
      have hev := (ENNReal.tendsto_atTop_zero.1 hlapW_lim) (ENNReal.ofReal (ε / 3)) hε3
      obtain ⟨N, hN⟩ := hev
      refine ⟨N, fun k hk m hm => ?_⟩
      have hdist : dist (seq k) (seq m) =
          (eLpNorm (pd i (pd i (wk k)) - pd i (pd i (wk m))) 2 volume).toReal := by
        rw [Lp.dist_edist, edist_eq_enorm_sub, Lp.enorm_def]
        congr 1
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (seq k) (seq m), (hmem_k k).coeFn_toLp,
          (hmem_k m).coeFn_toLp] with x hx1 hx2 hx3
        rw [hx1]
        simp only [Pi.sub_apply]
        dsimp only [seq]
        rw [hx2, hx3]
      rw [hdist]
      have hpd_diff_eq : pd i (pd i (wk k)) - pd i (pd i (wk m)) =
          pd i (pd i (wk k - wk m)) := by
        ext x
        have h1 : pd i (wk k - wk m) = pd i (wk k) - pd i (wk m) := by
          ext y
          exact pd_sub i ((hwk_cd k).differentiable (by simp) y)
            ((hwk_cd m).differentiable (by simp) y)
        rw [h1]
        exact (pd_sub i ((pd_contDiff_infty i (hwk_cd k)).differentiable (by simp) x)
          ((pd_contDiff_infty i (hwk_cd m)).differentiable (by simp) x)).symm
      have hlap_diff_eq : lapW k - lapW m = fun x => ∑ j : Fin n, pd j (pd j (wk k - wk m)) x := by
        ext x
        simp only [Pi.sub_apply, lapW, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : pd j (wk k - wk m) = pd j (wk k) - pd j (wk m) := by
          ext y
          exact pd_sub j ((hwk_cd k).differentiable (by simp) y)
            ((hwk_cd m).differentiable (by simp) y)
        rw [h1]
        exact (pd_sub j ((pd_contDiff_infty j (hwk_cd k)).differentiable (by simp) x)
          ((pd_contDiff_infty j (hwk_cd m)).differentiable (by simp) x)).symm
      have hhess := integral_hessian_eq_integral_laplacian (w := wk k - wk m)
        ((hwk_cd k).sub (hwk_cd m)) ((hwk_cs k).sub (hwk_cs m))
      have hle_int : ∫ x : E n, (pd i (pd i (wk k - wk m)) x) ^ 2 ≤
          ∫ x : E n, (∑ j : Fin n, pd j (pd j (wk k - wk m)) x) ^ 2 := by
        rw [← hhess]
        have hnonneg : ∀ a b : Fin n, 0 ≤ ∫ x : E n, (pd a (pd b (wk k - wk m)) x) ^ 2 :=
          fun a b => integral_nonneg fun x => sq_nonneg _
        have h1 : ∫ x : E n, (pd i (pd i (wk k - wk m)) x) ^ 2 ≤
            ∑ b : Fin n, ∫ x : E n, (pd i (pd b (wk k - wk m)) x) ^ 2 :=
          Finset.single_le_sum (fun b _ => hnonneg i b) (Finset.mem_univ i)
        have h2 : ∑ b : Fin n, ∫ x : E n, (pd i (pd b (wk k - wk m)) x) ^ 2 ≤
            ∑ a : Fin n, ∑ b : Fin n, ∫ x : E n, (pd a (pd b (wk k - wk m)) x) ^ 2 :=
          Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hnonneg a b) (Finset.mem_univ i)
        exact h1.trans h2
      have hle_eLp : eLpNorm (pd i (pd i (wk k)) - pd i (pd i (wk m))) 2 volume ≤
          eLpNorm (lapW k - lapW m) 2 volume := by
        have hmem_lap : MemLp (lapW k - lapW m) 2 volume := by
          have hlap_m : ∀ j, MemLp (lapW j) 2 volume := fun j =>
            (continuous_finsetSum _ fun a _ =>
              (pd_contDiff_infty a (pd_contDiff_infty a (hwk_cd j))).continuous).memLp_of_hasCompactSupport
              (by
                have hfun : (fun x => ∑ a : Fin n, pd a (pd a (wk j)) x) =
                    ∑ a : Fin n, pd a (pd a (wk j)) := by ext x; simp [Finset.sum_apply]
                rw [hfun]
                exact HasCompactSupport.finset_sum (s := (Finset.univ : Finset (Fin n)))
                  (f := fun a => pd a (pd a (wk j)))
                  (fun a _ => pd_hasCompactSupport a (pd_hasCompactSupport a (hwk_cs j))))
          exact (hlap_m k).sub (hlap_m m)
        have hsq1 := eLpNorm_sq_eq_integral ((hmem_k k).sub (hmem_k m))
        have hsq2 := eLpNorm_sq_eq_integral hmem_lap
        have hsq_le : (eLpNorm (pd i (pd i (wk k)) - pd i (pd i (wk m))) 2 volume) ^ (2 : ℝ) ≤
            (eLpNorm (lapW k - lapW m) 2 volume) ^ (2 : ℝ) := by
          rw [hsq1, hsq2, hpd_diff_eq, hlap_diff_eq]
          exact ENNReal.ofReal_le_ofReal hle_int
        have hpow := ENNReal.rpow_le_rpow hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
          ENNReal.rpow_one, ENNReal.rpow_one] at hpow
        exact hpow
      have htri : eLpNorm (lapW k - lapW m) 2 volume ≤ ENNReal.ofReal (2 * ε / 3) := by
        have hdecomp : lapW k - lapW m = (lapW k - lapLim) - (lapW m - lapLim) := by
          ext x; simp
        rw [hdecomp]
        have hlapLim_meas : AEStronglyMeasurable lapLim volume := by
          refine ((continuous_finsetSum _ fun a _ =>
            (pd_contDiff_infty a (pd_contDiff_infty a hη_cd)).continuous).aestronglyMeasurable.mul
            hu0_mem.aestronglyMeasurable).add ?_ |>.sub
            (hη_cd.continuous.aestronglyMeasurable.mul hut0_mem.aestronglyMeasurable)
          refine (continuous_const.aestronglyMeasurable).mul ?_
          exact Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
            (pd_contDiff_infty a hη_cd).continuous.aestronglyMeasurable.mul
              (hDu0_mem a).aestronglyMeasurable
        have hlap_meas : ∀ j, AEStronglyMeasurable (lapW j) volume := fun j =>
          (continuous_finsetSum _ fun a _ =>
            (pd_contDiff_infty a (pd_contDiff_infty a (hwk_cd j))).continuous).aestronglyMeasurable
        calc eLpNorm ((lapW k - lapLim) - (lapW m - lapLim)) 2 volume
            ≤ eLpNorm (lapW k - lapLim) 2 volume + eLpNorm (lapW m - lapLim) 2 volume :=
              eLpNorm_sub_le ((hlap_meas k).sub hlapLim_meas) ((hlap_meas m).sub hlapLim_meas) (by norm_num)
          _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
              add_le_add (hN k hk) (hN m hm)
          _ = ENNReal.ofReal (2 * ε / 3) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      have htot := hle_eLp.trans htri
      have hle_real : (eLpNorm (pd i (pd i (wk k)) - pd i (pd i (wk m))) 2 volume).toReal ≤ 2 * ε / 3 := by
        simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * ε / 3)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
      linarith
    obtain ⟨Hlp, hHlp⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨Hlp, Lp.memLp Hlp, ?_⟩
    have hlim_edist : Tendsto (fun k => edist (seq k) Hlp) atTop (𝓝 0) := by
      have hdist0 : Tendsto (fun k => dist (seq k) Hlp) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.1 hHlp
      have hof : Tendsto (fun k => ENNReal.ofReal (dist (seq k) Hlp)) atTop (𝓝 (ENNReal.ofReal 0)) :=
        ENNReal.continuous_ofReal.tendsto 0 |>.comp hdist0
      simpa [edist_dist] using hof
    refine hlim_edist.congr fun k => ?_
    rw [edist_eq_enorm_sub, Lp.enorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (seq k) Hlp, (hmem_k k).coeFn_toLp] with x hx1 hx2
    rw [hx1]
    simp only [Pi.sub_apply]
    dsimp only [seq]
    rw [hx2]
  choose H hH_mem hH_lim using hH_exists
  -- On U = ball x₀ R, pd i (Duk k i) = pd i (pd i (wk k)), so pd i (Duk k i) → H i in L²(U)
  have hpd_Duk_lim : ∀ i : Fin n, Tendsto (fun k =>
      eLpNorm (pd i (Duk k i) - H i) 2 (volume.restrict (ball x₀ R))) atTop (𝓝 0) := by
    intro i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hH_lim i)
      (fun _ => bot_le) (fun k => ?_)
    have heq : (pd i (Duk k i) - H i) =ᵐ[volume.restrict (ball x₀ R)] (pd i (pd i (wk k)) - H i) := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      simp only [Pi.sub_apply]
      congr 1
      have h1 : pd i (Duk k i) x = pd i (pd i (uk k)) x := by
        refine pd_eq_of_eventuallyEq i ?_
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        have hy2 : y ∈ ball x₀ (2 * R) := by
          simp only [mem_ball] at hy ⊢; linarith
        exact (hpd_uk k i y hy2).symm
      have h2 : pd i (pd i (wk k)) x = pd i (pd i (uk k)) x := by
        refine pd_eq_of_eventuallyEq i ?_
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        refine pd_eq_of_eventuallyEq i ?_
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        simp [wk, η.one_of_mem_closedBall (ball_subset_closedBall hz)]
      rw [h1, h2]
    rw [eLpNorm_congr_ae heq]
    exact eLpNorm_restrict_le _ _ _ _
  -- Apply Stampacchia on ball x₀ R for each i
  have hH_zero : ∀ i : Fin n, ∀ᵐ x ∂(volume.restrict (ball x₀ (R / 2))), Du0 i x = 0 → H i x = 0 :=
    fun i => stampacchia_on_ball hR ((hDu0_mem i).locallyIntegrable one_le_two) (hH_mem i) r hr_pos hr_lim
      (hpd_Duk_lim i)
  -- Show ut0 = - ∑ i, H i a.e. on ball x₀ R
  have hut_eq_sum : ut0 =ᵐ[volume.restrict (ball x₀ R)] (fun x => - ∑ i : Fin n, H i x) := by
    have hlim1 : Tendsto (fun k => eLpNorm (utk k - ut0) 2 (volume.restrict (ball x₀ R))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_eLpNorm_moll_sub hut0_mem hr_pos hr_lim) (fun _ => bot_le)
        (fun k => eLpNorm_restrict_le _ _ _ _)
    have hlim2 : Tendsto (fun k => eLpNorm (utk k - (fun x => - ∑ i : Fin n, H i x)) 2
        (volume.restrict (ball x₀ R))) atTop (𝓝 0) := by
      have hsum_lim : Tendsto (fun k => ∑ i : Fin n,
          eLpNorm (pd i (Duk k i) - H i) 2 (volume.restrict (ball x₀ R))) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.univ : Finset (Fin n)) (fun i _ => hpd_Duk_lim i)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
        (fun _ => bot_le) (fun k => ?_)
      have hae : (utk k - fun x => - ∑ i : Fin n, H i x) =ᵐ[volume.restrict (ball x₀ R)]
          fun x => - ∑ i : Fin n, (pd i (Duk k i) x - H i x) := by
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
        have hx2 : x ∈ ball x₀ (2 * R) := by simp only [mem_ball] at hx ⊢; linarith
        have hlap := hlap_uk k x hx2
        have hpd2 : ∀ i : Fin n, pd i (pd i (uk k)) x = pd i (Duk k i) x := fun i => by
          refine pd_eq_of_eventuallyEq i ?_
          filter_upwards [isOpen_ball.mem_nhds hx2] with y hy
          exact hpd_uk k i y hy
        simp_rw [hpd2] at hlap
        simp only [Pi.sub_apply, Finset.sum_sub_distrib]
        linarith
      rw [eLpNorm_congr_ae hae]
      have hsum_fun : (fun x => - ∑ i : Fin n, (pd i (Duk k i) x - H i x)) =
          -(∑ i : Fin n, (pd i (Duk k i) - H i)) := by
        ext x; simp [Finset.sum_apply]
      rw [hsum_fun, eLpNorm_neg]
      refine eLpNorm_sum_le (f := fun i => pd i (Duk k i) - H i) (fun i _ => ?_) (by norm_num)
      exact ((pd_contDiff_infty i (moll_contDiff (r k) (hr_pos k) ((hDu0_mem i).locallyIntegrable one_le_two))).continuous.aestronglyMeasurable.sub
        (hH_mem i).aestronglyMeasurable.restrict)
    have h0 : eLpNorm (ut0 - fun x => - ∑ i : Fin n, H i x) 2 (volume.restrict (ball x₀ R)) = 0 := by
      have hle : ∀ k, eLpNorm (ut0 - fun x => - ∑ i : Fin n, H i x) 2 (volume.restrict (ball x₀ R)) ≤
          eLpNorm (utk k - ut0) 2 (volume.restrict (ball x₀ R)) +
          eLpNorm (utk k - fun x => - ∑ i : Fin n, H i x) 2 (volume.restrict (ball x₀ R)) := by
        intro k
        have heq : (ut0 - fun x => - ∑ i : Fin n, H i x) =
            -(utk k - ut0) + (utk k - fun x => - ∑ i : Fin n, H i x) := by
          ext x; simp; ring
        rw [heq]
        have hm1 : AEStronglyMeasurable (-(utk k - ut0)) (volume.restrict (ball x₀ R)) :=
          ((memLp_moll (r k) (hr_pos k) hut0_mem).sub hut0_mem).aestronglyMeasurable.restrict.neg
        have hm2 : AEStronglyMeasurable (utk k - fun x => - ∑ i : Fin n, H i x)
            (volume.restrict (ball x₀ R)) :=
          (memLp_moll (r k) (hr_pos k) hut0_mem).aestronglyMeasurable.restrict.sub
            (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
              (hH_mem i).aestronglyMeasurable.restrict).neg
        calc eLpNorm (-(utk k - ut0) + (utk k - fun x => - ∑ i : Fin n, H i x)) 2
              (volume.restrict (ball x₀ R))
            ≤ eLpNorm (-(utk k - ut0)) 2 (volume.restrict (ball x₀ R)) +
              eLpNorm (utk k - fun x => - ∑ i : Fin n, H i x) 2 (volume.restrict (ball x₀ R)) :=
              eLpNorm_add_le hm1 hm2 (by norm_num)
          _ = eLpNorm (utk k - ut0) 2 (volume.restrict (ball x₀ R)) +
              eLpNorm (utk k - fun x => - ∑ i : Fin n, H i x) 2 (volume.restrict (ball x₀ R)) := by
              rw [eLpNorm_neg]
      have hlim_sum : Tendsto (fun k =>
          eLpNorm (utk k - ut0) 2 (volume.restrict (ball x₀ R)) +
          eLpNorm (utk k - fun x => - ∑ i : Fin n, H i x) 2 (volume.restrict (ball x₀ R)))
          atTop (𝓝 0) := by simpa using hlim1.add hlim2
      exact le_antisymm (ge_of_tendsto' hlim_sum hle) bot_le
    have hmeas_diff : AEStronglyMeasurable (ut0 - fun x => - ∑ i : Fin n, H i x)
        (volume.restrict (ball x₀ R)) :=
      hut0_mem.aestronglyMeasurable.restrict.sub
        (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
          (hH_mem i).aestronglyMeasurable.restrict).neg
    have hae0 := (eLpNorm_eq_zero_iff hmeas_diff (by norm_num)).1 h0
    filter_upwards [hae0] with x hx
    exact sub_eq_zero.1 hx
  -- Combine on Γ ∩ ball x₀ (R / 2)
  have hsub1 : Γ ∩ ball x₀ (R / 2) ⊆ ball x₀ (R / 2) := inter_subset_right
  have hsub2 : Γ ∩ ball x₀ (R / 2) ⊆ ball x₀ R :=
    hsub1.trans (ball_subset_ball (by linarith))
  have hsub3 : Γ ∩ ball x₀ (R / 2) ⊆ Γ := inter_subset_left
  have hae_all_H : ∀ᵐ x ∂(volume.restrict (Γ ∩ ball x₀ (R / 2))),
      ∀ i : Fin n, Du0 i x = 0 → H i x = 0 := by
    rw [ae_all_iff]
    intro i
    exact ae_restrict_of_ae_restrict_of_subset hsub1 (hH_zero i)
  have hae_ut := ae_restrict_of_ae_restrict_of_subset hsub2 hut_eq_sum
  have hae_Du := ae_restrict_of_ae_restrict_of_subset hsub3 hDu_zero
  filter_upwards [hae_all_H, hae_ut, hae_Du,
    ae_restrict_mem (hΓ_meas.inter isOpen_ball.measurableSet)] with x hxH hxut hxDu hxmem
  have hxΩ : x ∈ Ω := hΓ_sub hxmem.1
  have hDu0_zero : ∀ i : Fin n, Du0 i x = 0 := fun i => by
    simp [Du0, indicator_of_mem hxΩ, hxDu]
  have hH_all0 : ∀ i : Fin n, H i x = 0 := fun i => hxH i (hDu0_zero i)
  simp only [ut0, indicator_of_mem hxΩ, hH_all0, Finset.sum_const_zero, neg_zero] at hxut
  exact hxut

end OMA.P_mo_110710

theorem OMA.solution : type_of% @OMA.S_mo_110710.main := by
  intro n Ω hΩ_open _hΩ_conn _hΩ_bdd u Du ũ hu hũ hpde Γ hΓ_meas hΓ_sub _hΓ_pos hDu_zero
  have hex_R : ∀ x : Ω, ∃ R : ℝ, 0 < R ∧ closedBall (x : OMA.P_mo_110710.E n) (3 * R) ⊆ Ω := by
    intro x
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ_open x.1 x.2
    refine ⟨ε / 4, by positivity, ?_⟩
    refine (closedBall_subset_ball (by linarith)).trans hball
  choose R hR_pos hR_sub using hex_R
  obtain ⟨T, hT_count, hT_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : Ω => ball (x : OMA.P_mo_110710.E n) (R x / 2))
      (fun _ => isOpen_ball)
  have hΩ_eq : (⋃ x : Ω, ball (x : OMA.P_mo_110710.E n) (R x / 2)) = Ω := by
    ext y
    simp only [mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨x, hx, hy⟩
      exact hR_sub ⟨x, hx⟩ (ball_subset_closedBall (ball_subset_ball (by linarith [hR_pos ⟨x, hx⟩]) hy))
    · intro hy
      exact ⟨y, hy, mem_ball_self (half_pos (hR_pos ⟨y, hy⟩))⟩
  rw [hΩ_eq] at hT_cov
  have hΓ_eq : Γ = ⋃ x ∈ T, (Γ ∩ ball (x : OMA.P_mo_110710.E n) (R x / 2)) := by
    rw [← inter_iUnion₂, hT_cov, inter_eq_left.2 hΓ_sub]
  rw [hΓ_eq, ae_restrict_biUnion_iff _ hT_count]
  intro x _
  exact OMA.P_mo_110710.local_zero_on_ball hΩ_open hu hũ hpde hΓ_meas hΓ_sub hDu_zero
    (hR_pos x) (hR_sub x)

