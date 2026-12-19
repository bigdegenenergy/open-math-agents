import OMAStatements.S_wpc_thomas_yau_conjecture
import Mathlib

open OMA.S_wpc_thomas_yau_conjecture

namespace OMA.P_wpc_thomas_yau_conjecture

open Filter Set
open scoped ContDiff Manifold Topology

universe u v

noncomputable def toC : Model (2 * 1) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

noncomputable def toCL : Model (2 * 1) →L[ℝ] ℂ :=
  toC.toContinuousLinearEquiv.toContinuousLinearMap

noncomputable def JCLM : Model (2 * 1) →L[ℝ] Model (2 * 1) :=
  (toC.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((Complex.I • ContinuousLinearMap.id ℝ ℂ).comp toCL)

lemma toC_JCLM (v : Model (2 * 1)) : toC (JCLM v) = Complex.I * toC v := by
  simp [JCLM, toCL]

lemma JCLM_sq (v : Model (2 * 1)) : JCLM (JCLM v) = -v := by
  apply toC.injective
  rw [toC_JCLM, toC_JCLM, ← mul_assoc, Complex.I_mul_I]
  simp

lemma inner_toC (u v : Model (2 * 1)) :
    inner ℝ u v = (toC u).re * (toC v).re + (toC u).im * (toC v).im := by
  rw [← toC.inner_map_map u v, Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma inner_JCLM_left (u v : Model (2 * 1)) :
    inner ℝ (JCLM u) v = (toC u).re * (toC v).im - (toC u).im * (toC v).re := by
  simp only [inner_toC, toC_JCLM, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

-- The conformal factor: finitely many values, continuous along no moving curve.

noncomputable def ind (r : ℝ) : ℝ := Set.indicator {x : ℝ | Irrational x} (fun _ => (1 : ℝ)) r

lemma ind_irr {r : ℝ} (h : Irrational r) : ind r = 1 := Set.indicator_of_mem h _

lemma ind_rat {r : ℝ} (h : ¬ Irrational r) : ind r = 0 := Set.indicator_of_notMem h _

lemma ind_cases (r : ℝ) : ind r = 0 ∨ ind r = 1 := by
  by_cases h : Irrational r
  · exact Or.inr (ind_irr h)
  · exact Or.inl (ind_rat h)

lemma ind_eq_iff {r s : ℝ} (h : ind r = ind s) : (Irrational r ↔ Irrational s) := by
  by_cases h1 : Irrational r <;> by_cases h2 : Irrational s
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · rw [ind_irr h1, ind_rat h2] at h
    norm_num at h
  · rw [ind_rat h1, ind_irr h2] at h
    norm_num at h
  · exact ⟨fun h' => (h1 h').elim, fun h' => (h2 h').elim⟩

noncomputable def cfun (y : Model (2 * 1)) : ℝ := 1 + ind (toC y).re + 2 * ind (toC y).im

lemma cfun_pos (y : Model (2 * 1)) : 0 < cfun y := by
  unfold cfun
  rcases ind_cases (toC y).re with a | a <;> rcases ind_cases (toC y).im with b | b <;>
    rw [a, b] <;> norm_num

lemma cfun_close {y z : Model (2 * 1)} (h : |cfun y - cfun z| < 1) :
    ind (toC y).re = ind (toC z).re ∧ ind (toC y).im = ind (toC z).im := by
  unfold cfun at h
  rw [abs_lt] at h
  rcases ind_cases (toC y).re with a | a <;> rcases ind_cases (toC y).im with b | b <;>
    rcases ind_cases (toC z).re with a' | a' <;> rcases ind_cases (toC z).im with b' | b' <;>
    rw [a, b, a', b'] at h ⊢ <;> constructor <;> linarith [h.1, h.2]

lemma irr_const_false (f : ℝ → ℝ) (hf : Continuous f) (d s₀ ε : ℝ) (hd : HasDerivAt f d s₀)
    (hd0 : d ≠ 0) (hε : 0 < ε)
    (H : ∀ s, |s - s₀| < ε → (Irrational (f s) ↔ Irrational (f s₀))) : False := by
  have h1 : ∃ s₁, |s₁ - s₀| < ε ∧ f s₁ ≠ f s₀ := by
    by_contra hcon
    push_neg at hcon
    have hev : f =ᶠ[𝓝 s₀] fun _ => f s₀ := by
      filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
      exact hcon s (by rwa [Metric.mem_ball, Real.dist_eq] at hs)
    have h0 : HasDerivAt f 0 s₀ := (hasDerivAt_const s₀ (f s₀)).congr_of_eventuallyEq hev
    exact hd0 (hd.unique h0)
  obtain ⟨s₁, hs₁, hne⟩ := h1
  have hsub : ∀ s ∈ Set.uIcc s₀ s₁, |s - s₀| < ε := fun s hs =>
    lt_of_le_of_lt (Set.abs_sub_left_of_mem_uIcc hs) hs₁
  have hivt := intermediate_value_uIcc (a := s₀) (b := s₁) hf.continuousOn
  have key : ∀ y ∈ Set.uIcc (f s₀) (f s₁), (Irrational y ↔ Irrational (f s₀)) := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := hivt hy
    exact H s (hsub s hs)
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    obtain ⟨r, hr, hr1, hr2⟩ := exists_irrational_btwn h
    have kq := key q (Set.mem_uIcc.2 (Or.inr ⟨hq1.le, hq2.le⟩))
    have kr := key r (Set.mem_uIcc.2 (Or.inr ⟨hr1.le, hr2.le⟩))
    exact (Rat.not_irrational q) (kq.2 (kr.1 hr))
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    obtain ⟨r, hr, hr1, hr2⟩ := exists_irrational_btwn h
    have kq := key q (Set.mem_uIcc.2 (Or.inl ⟨hq1.le, hq2.le⟩))
    have kr := key r (Set.mem_uIcc.2 (Or.inl ⟨hr1.le, hr2.le⟩))
    exact (Rat.not_irrational q) (kq.2 (kr.1 hr))

lemma cfun_not_cont (γ : ℝ → Model (2 * 1)) (hγ : Continuous γ) (w : Model (2 * 1)) (s₀ : ℝ)
    (hd : HasDerivAt γ w s₀) (hw : w ≠ 0) (hc : ContinuousAt (fun s => cfun (γ s)) s₀) :
    False := by
  have hev : ∀ᶠ s in 𝓝 s₀, |cfun (γ s) - cfun (γ s₀)| < 1 := by
    have h := hc.eventually (Metric.ball_mem_nhds (cfun (γ s₀)) one_pos)
    filter_upwards [h] with s hs
    rwa [Real.dist_eq] at hs
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hw' : (toC w).re ≠ 0 ∨ (toC w).im ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hw
    apply toC.injective
    rw [map_zero]
    exact Complex.ext hcon.1 hcon.2
  rcases hw' with h | h
  · refine irr_const_false (fun s => (toC (γ s)).re) ?_ _ s₀ ε ?_ h hε ?_
    · exact Complex.continuous_re.comp (toC.continuous.comp hγ)
    · exact (Complex.reCLM.comp toCL).hasFDerivAt.comp_hasDerivAt s₀ hd
    · intro s hs
      exact ind_eq_iff (cfun_close (hball (by rwa [Real.dist_eq]))).1
  · refine irr_const_false (fun s => (toC (γ s)).im) ?_ _ s₀ ε ?_ h hε ?_
    · exact Complex.continuous_im.comp (toC.continuous.comp hγ)
    · exact (Complex.imCLM.comp toCL).hasFDerivAt.comp_hasDerivAt s₀ hd
    · intro s hs
      exact ind_eq_iff (cfun_close (hball (by rwa [Real.dist_eq]))).2

lemma fderiv_cfun_mul (r : ℝ) (y : Model (2 * 1)) :
    fderiv ℝ (fun z : Model (2 * 1) => cfun z * r) y = 0 := by
  by_cases hr : r = 0
  · subst hr
    simp
  · apply fderiv_zero_of_not_differentiableAt
    intro hdiff
    have hc : ContinuousAt cfun y := by
      have h2 : ContinuousAt (fun z => cfun z * r * r⁻¹) y :=
        hdiff.continuousAt.mul continuousAt_const
      refine h2.congr (Eventually.of_forall fun z => ?_)
      field_simp
    have ha : toC.symm 1 ≠ 0 := by
      intro h
      have h' := congrArg toC h
      simp at h'
    refine cfun_not_cont (fun s : ℝ => y + s • toC.symm 1) (by fun_prop) (toC.symm 1) 0 ?_ ha ?_
    · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (toC.symm 1)).const_add y
    · have h3 : ContinuousAt (fun s : ℝ => y + s • toC.symm 1) 0 := by fun_prop
      have h4 : ContinuousAt cfun ((fun s : ℝ => y + s • toC.symm 1) 0) := by simpa using hc
      exact ContinuousAt.comp (g := cfun) (f := fun s : ℝ => y + s • toC.symm 1) h4 h3

-- Universe lifts of the model spaces as manifolds with one chart.

section UL

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma isOpenEmbedding_down : Topology.IsOpenEmbedding (ULift.down : ULift.{u} E → E) :=
  Homeomorph.ulift.isOpenEmbedding

noncomputable instance instChartedSpaceULift : ChartedSpace E (ULift.{u} E) :=
  isOpenEmbedding_down.singletonChartedSpace

instance instIsManifoldULift : IsManifold 𝓘(ℝ, E) ∞ (ULift.{u} E) :=
  isOpenEmbedding_down.isManifold_singleton

lemma chart_coe (x : ULift.{u} E) : ⇑(chartAt E x) = ULift.down :=
  isOpenEmbedding_down.singletonChartedSpace_chartAt_eq

lemma chart_target (x : ULift.{u} E) : (chartAt E x).target = Set.univ := by
  have h : (chartAt E x).target = Set.range (ULift.down : ULift.{u} E → E) := by
    change (isOpenEmbedding_down.toOpenPartialHomeomorph ULift.down).target = _
    simp
  rw [h]
  exact ULift.down_surjective.range_eq

lemma chart_symm_coe (x : ULift.{u} E) : ⇑(chartAt E x).symm = ULift.up := by
  funext y
  apply ULift.ext
  have h := (chartAt E x).right_inv (x := y) (by rw [chart_target]; trivial)
  rwa [chart_coe] at h

lemma extChart_coe (x : ULift.{u} E) : ⇑(extChartAt 𝓘(ℝ, E) x) = ULift.down := by
  simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  exact chart_coe x

lemma extChart_symm_coe (x : ULift.{u} E) : ⇑(extChartAt 𝓘(ℝ, E) x).symm = ULift.up := by
  simp only [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id]
  exact chart_symm_coe x

lemma mfderiv_chart (x x' : ULift.{u} E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) x' = ContinuousLinearMap.id ℝ E := by
  have e : (extChartAt 𝓘(ℝ, E) x' : ULift.{u} E → E) = chartAt E x := by
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
    rfl
  rw [← e]
  exact mfderiv_extChartAt_self

lemma mfderiv_extChart_symm (x : ULift.{u} E) (y : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm y = ContinuousLinearMap.id ℝ E := by
  have hy' : y ∈ (extChartAt 𝓘(ℝ, E) x).target := by
    simp [chart_target]
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) hy'
  have e2 : (extChartAt 𝓘(ℝ, E) x : ULift.{u} E → E) = chartAt E x := by
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  rw [e2, mfderiv_chart] at h
  simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
  exact (ContinuousLinearMap.id_comp _).symm.trans h

lemma contMDiff_ulift {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (f₀ : E → E')
    (hf : ContDiff ℝ ∞ f₀) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (fun x : ULift.{v} E => (⟨f₀ x.down⟩ : ULift.{u} E')) := by
  rw [contMDiff_iff]
  refine ⟨continuous_uliftUp.comp (hf.continuous.comp continuous_uliftDown), fun x y => ?_⟩
  rw [extChart_coe, extChart_symm_coe]
  exact hf.contDiffOn

end UL

-- The ambient Calabi–Yau data.

abbrev XS : Type u := ULift.{u} (Model (2 * 1))

abbrev LS : Type v := ULift.{v} (Model 1)

noncomputable def innerR : Model (2 * 1) →L[ℝ] Model (2 * 1) →L[ℝ] ℝ := innerSL ℝ

noncomputable def gX (x : XS.{u}) :
    TangentSpace (𝓡 (2 * 1)) x →L[ℝ] TangentSpace (𝓡 (2 * 1)) x →L[ℝ] ℝ :=
  cfun x.down • innerR

lemma gX_apply (x : XS.{u}) (a b : Model (2 * 1)) : gX x a b = cfun x.down * inner ℝ a b := rfl

lemma gX_symm (x : XS.{u}) (a b : Model (2 * 1)) : gX x a b = gX x b a := by
  rw [gX_apply, gX_apply, real_inner_comm]

lemma gX_pos (x : XS.{u}) (a : Model (2 * 1)) (ha : a ≠ 0) : 0 < gX x a a := by
  rw [gX_apply]
  exact mul_pos (cfun_pos _) (real_inner_self_pos.mpr ha)

noncomputable def sympX (x : XS.{u}) :
    TangentSpace (𝓡 (2 * 1)) x →L[ℝ] TangentSpace (𝓡 (2 * 1)) x →L[ℝ] ℝ :=
  cfun x.down • (innerR.comp JCLM)

lemma sympX_apply (x : XS.{u}) (a b : Model (2 * 1)) :
    sympX x a b = cfun x.down * inner ℝ (JCLM a) b := rfl

lemma sympX_skew (x : XS.{u}) (a b : Model (2 * 1)) : sympX x a b = -sympX x b a := by
  rw [sympX_apply, sympX_apply, inner_JCLM_left, inner_JCLM_left]
  ring

lemma sympX_nondeg (x : XS.{u}) (a : Model (2 * 1))
    (h : ∀ b : Model (2 * 1), sympX x a b = 0) : a = 0 := by
  have h1 := h (JCLM a)
  rw [sympX_apply] at h1
  have h2 : inner ℝ (JCLM a) (JCLM a) = 0 := by
    rcases mul_eq_zero.1 h1 with h3 | h3
    · exact ((cfun_pos _).ne' h3).elim
    · exact h3
  have h3 : JCLM a = 0 := inner_self_eq_zero.1 h2
  have h4 := JCLM_sq a
  rw [h3, map_zero] at h4
  exact neg_eq_zero.1 h4.symm

noncomputable def OmX (x : XS.{u}) : (TangentSpace (𝓡 (2 * 1)) x) [⋀^Fin 1]→ₗ[ℝ] ℂ :=
  AlternatingMap.ofSubsingleton ℝ (Model (2 * 1)) ℂ (0 : Fin 1)
    (Real.sqrt (cfun x.down) • toCL.toLinearMap)

lemma OmX_apply (x : XS.{u}) (v : Fin 1 → Model (2 * 1)) :
    OmX x v = Real.sqrt (cfun x.down) • toC (v 0) := rfl

lemma OmX_type (x : XS.{u}) (v : Fin 1 → Model (2 * 1)) :
    OmX x (fun i => JCLM (v i)) = Complex.I ^ 1 * OmX x v := by
  simp only [OmX_apply, toC_JCLM, pow_one, Complex.real_smul]
  ring

lemma OmX_unit (x : XS.{u}) (v : Fin 1 → Model (2 * 1)) (h : gX x (v 0) (v 0) = 1) :
    ‖OmX x v‖ = 1 := by
  rw [gX_apply, real_inner_self_eq_norm_sq] at h
  rw [OmX_apply, norm_smul, toC.norm_map, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h2 : (Real.sqrt (cfun x.down) * ‖v 0‖) ^ 2 = 1 := by
    rw [mul_pow, Real.sq_sqrt (cfun_pos _).le]
    exact h
  have h3 : 0 ≤ Real.sqrt (cfun x.down) * ‖v 0‖ := by positivity
  exact (pow_eq_one_iff_of_nonneg h3 two_ne_zero).mp h2

lemma chartDeriv_eq (p : XS.{u}) (y : Model (2 * 1)) :
    chartDeriv (n := 1) p y = ContinuousLinearMap.id ℝ (Model (2 * 1)) :=
  mfderiv_extChart_symm p y

lemma coordMetric_eq (p : XS.{u}) (y a b : Model (2 * 1)) :
    coordMetric (n := 1) gX p y a b = cfun y * inner ℝ a b := by
  unfold coordMetric
  rw [chartDeriv_eq, extChart_symm_coe]
  rfl

lemma twoFormComp_eq (p : XS.{u}) (j k : Fin (2 * 1)) :
    twoFormComp (n := 1) sympX p j k =
      fun y => cfun y * inner ℝ (JCLM (basisVec j)) (basisVec k) := by
  funext y
  unfold twoFormComp
  rw [chartDeriv_eq, extChart_symm_coe]
  rfl

noncomputable def cyData : CalabiYau 1 XS.{u} where
  g := gX
  g_symm := fun x v w => gX_symm x v w
  g_pos := fun x v hv => gX_pos x v hv
  symp := sympX
  symp_skew := fun x v w => sympX_skew x v w
  symp_nondegenerate := fun x v h => sympX_nondeg x v h
  symp_closed := fun p i j k y => by
    simp only [twoFormComp_eq, partDeriv, fderiv_cfun_mul]
    simp
  J := fun _ => JCLM
  J_sq := fun _ v => JCLM_sq v
  symp_eq_g_J := fun _ _ _ => rfl
  Ω := OmX
  Ω_type := fun x v => OmX_type x v
  Ω_unit := fun x v h => OmX_unit x v ((h 0 0).trans (if_pos rfl))
  calabiYau := True

-- The initial Lagrangian: a parabola.

noncomputable def e1 : Model 1 := basisVec (0 : Fin 1)

noncomputable def pr : Model 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)

lemma pr_e1 : pr e1 = 1 := by simp [pr, e1, basisVec]

lemma pr_smul (w : Model 1) : pr w • e1 = w := by
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp [pr, e1, basisVec]

noncomputable def aV : Model (2 * 1) := toC.symm 1

noncomputable def bV : Model (2 * 1) := toC.symm Complex.I

noncomputable def S₀ (w : Model 1) : Model (2 * 1) := pr w • aV + (pr w * pr w) • bV

lemma hasFDerivAt_S₀ (w : Model 1) :
    HasFDerivAt S₀ (pr.smulRight aV + (pr w • pr + pr w • pr).smulRight bV) w :=
  (pr.hasFDerivAt.smul_const aV).add ((pr.hasFDerivAt.mul pr.hasFDerivAt).smul_const bV)

lemma fderiv_S₀ (w : Model 1) : fderiv ℝ S₀ w e1 = aV + (2 * pr w) • bV := by
  rw [(hasFDerivAt_S₀ w).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, pr_e1, smul_eq_mul, mul_one, one_smul]
  rw [← two_mul]

lemma contDiff_S₀ : ContDiff ℝ ∞ S₀ := by
  show ContDiff ℝ ∞ (fun w : Model 1 => pr w • aV + (pr w * pr w) • bV)
  exact (pr.contDiff.smul contDiff_const).add ((pr.contDiff.mul pr.contDiff).smul contDiff_const)

lemma fderiv2_S₀ (w : Model 1) :
    fderiv ℝ (fun w' => fderiv ℝ S₀ w' e1) w e1 = (2 : ℝ) • bV := by
  have e : (fun w' => fderiv ℝ S₀ w' e1) = fun w' => aV + (2 * pr w') • bV := funext fderiv_S₀
  rw [e]
  have h : HasFDerivAt (fun w' : Model 1 => aV + (2 * pr w') • bV)
      (((2 : ℝ) • pr).smulRight bV) w :=
    ((pr.hasFDerivAt.const_mul 2).smul_const bV).const_add aV
  rw [h.fderiv]
  simp [pr_e1]

lemma toC_S₀ (w : Model 1) :
    toC (S₀ w) = (pr w : ℂ) + ((pr w * pr w : ℝ) : ℂ) * Complex.I := by
  simp [S₀, aV, bV, Complex.real_smul]

noncomputable def Sfun (x : LS.{v}) : XS.{u} := ⟨S₀ x.down⟩

noncomputable def Rfun (x : XS.{u}) : LS.{v} := ⟨(toC x.down).re • e1⟩

lemma Rfun_Sfun (x : LS.{v}) : Rfun.{u, v} (Sfun.{u, v} x) = x := by
  apply ULift.ext
  show (toC (S₀ x.down)).re • e1 = x.down
  rw [toC_S₀]
  simp [pr_smul]

lemma Sfun_smooth : ContMDiff (𝓡 1) (𝓡 (2 * 1)) ∞ Sfun.{u, v} := contMDiff_ulift S₀ contDiff_S₀

lemma Sfun_embedding : Topology.IsEmbedding Sfun.{u, v} :=
  Topology.IsEmbedding.of_leftInverse (f := Rfun.{u, v}) Rfun_Sfun
    (continuous_uliftUp.comp
      ((Complex.continuous_re.comp (toC.continuous.comp continuous_uliftDown)).smul
        continuous_const))
    (continuous_uliftUp.comp (contDiff_S₀.continuous.comp continuous_uliftDown))

lemma symp_line (c : ℝ) (D : Model 1 →L[ℝ] Model (2 * 1)) (v w : Model 1) :
    c * inner ℝ (JCLM (D v)) (D w) = 0 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℝ, v = a • e1 := ⟨pr v, (pr_smul v).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℝ, w = b • e1 := ⟨pr w, (pr_smul w).symm⟩
  rw [map_smul, map_smul, map_smul, inner_smul_left, inner_smul_right, inner_JCLM_left]
  simp only [conj_trivial]
  ring

lemma phase_vac (c : ℝ) (hc : 0 ≤ c) (D : Model 1 →L[ℝ] Model (2 * 1)) (w : Model 1)
    (h1 : c * inner ℝ (D w) (D w) = 1)
    (h2 : 2 * (1 + c * inner ℝ (D e1) (D e1)) * pr w = 1) : False := by
  have hw : D w = pr w • D e1 := by rw [← map_smul, pr_smul]
  rw [hw, inner_smul_left, inner_smul_right] at h1
  simp only [conj_trivial] at h1
  have hβ : 0 ≤ c * inner ℝ (D e1) (D e1) := mul_nonneg hc real_inner_self_nonneg
  have h1' : pr w * pr w * (c * inner ℝ (D e1) (D e1)) = 1 := by
    rw [← h1]
    ring
  generalize c * inner ℝ (D e1) (D e1) = β at h1' h2 hβ
  generalize pr w = s at h1' h2
  have h3 : (2 * (1 + β) * s) ^ 2 = 4 * s ^ 2 + 8 * (s * s * β) + 4 * (s * s * β) * β := by ring
  rw [h2, h1'] at h3
  nlinarith [sq_nonneg s]

noncomputable def DS (x : LS.{v}) : Model 1 →L[ℝ] Model (2 * 1) :=
  mfderiv (𝓡 1) (𝓡 (2 * 1)) Sfun.{u, v} x

noncomputable def betaS (x : LS.{v}) : ℝ :=
  cfun (S₀ x.down) * inner ℝ (DS.{u, v} x e1) (DS.{u, v} x e1)

lemma betaS_nonneg (x : LS.{v}) : 0 ≤ betaS.{u, v} x :=
  mul_nonneg (cfun_pos _).le real_inner_self_nonneg

noncomputable def volS (x : LS.{v}) : (TangentSpace (𝓡 1) x) [⋀^Fin 1]→ₗ[ℝ] ℝ :=
  AlternatingMap.ofSubsingleton ℝ (Model 1) ℝ (0 : Fin 1)
    ((2 * (1 + betaS.{u, v} x)) • pr.toLinearMap)

noncomputable def GS : GradedLagrangian 1 XS.{u} cyData LS.{v} where
  toFun := Sfun
  smooth := Sfun_smooth
  isEmbedding := Sfun_embedding
  lagrangian := fun x v w => symp_line (cfun (S₀ x.down)) (DS.{u, v} x) v w
  vol := volS.{u, v}
  vol_ne_zero := fun x => ⟨fun _ => e1, by
    show 2 * (1 + betaS.{u, v} x) * pr e1 ≠ 0
    rw [pr_e1, mul_one]
    have h := betaS_nonneg.{u, v} x
    positivity⟩
  phase := fun _ => 0
  phase_continuous := continuous_const
  phase_spec := fun x v h1 h2 =>
    (phase_vac (cfun (S₀ x.down)) (cfun_pos _).le (DS.{u, v} x) (v 0)
      ((h1 0 0).trans (if_pos rfl)) h2).elim

noncomputable def SG : StableGradedLagrangian 1 XS.{u} cyData LS.{v} where
  toGraded := GS
  almostCalibrated := ⟨0, fun x => by
    have hp := Real.pi_pos
    change -(Real.pi / 2) < (0 : ℝ) - ((0 : ℤ) : ℝ) * Real.pi ∧
      (0 : ℝ) - ((0 : ℤ) : ℝ) * Real.pi < Real.pi / 2
    rw [Int.cast_zero]
    constructor <;> linarith⟩
  isThomasYauStable := True

-- Any flow in this metric is stationary.

noncomputable def Fj (F : ℝ → LagrangianEmbedding 1 XS.{u} cyData LS.{v}) (p : ℝ × Model 1) :
    Model (2 * 1) := ((F p.1).toFun ⟨p.2⟩).down

noncomputable def sig (F : ℝ → LagrangianEmbedding 1 XS.{u} cyData LS.{v}) (t : ℝ) :
    Model 1 → Model (2 * 1) := fun w => Fj F (t, w)

noncomputable def Vf (σ : Model 1 → Model (2 * 1)) (w : Model 1) : Model (2 * 1) :=
  fderiv ℝ σ w e1

noncomputable def Af (σ : Model 1 → Model (2 * 1)) (w : Model 1) : Model (2 * 1) :=
  fderiv ℝ (fun w' => fderiv ℝ σ w' e1) w e1

noncomputable def Kfun (σ : Model 1 → Model (2 * 1)) (w : Model 1) : Model (2 * 1) :=
  (inner ℝ (Vf σ w) (Vf σ w))⁻¹ •
    (Af σ w - ((inner ℝ (Vf σ w) (Vf σ w))⁻¹ * inner ℝ (Af σ w) (Vf σ w)) • Vf σ w)

lemma immersionCurve_eq (F : ℝ → LagrangianEmbedding 1 XS.{u} cyData LS.{v}) (t : ℝ)
    (x : LS.{v}) : immersionCurve F t x = sig F t := by
  funext w
  unfold immersionCurve
  rw [extChart_coe, extChart_symm_coe]
  rfl

lemma frameField_eq (F : ℝ → LagrangianEmbedding 1 XS.{u} cyData LS.{v}) (t : ℝ)
    (x : LS.{v}) (j : Fin 1) :
    frameField F t x j = fun w => fderiv ℝ (sig F t) w e1 := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  unfold frameField
  rw [immersionCurve_eq]
  rfl

lemma frameVec_eq (F : ℝ → LagrangianEmbedding 1 XS.{u} cyData LS.{v}) (t : ℝ)
    (x : LS.{v}) (i : Fin 1) : frameVec F t x i = Vf (sig F t) x.down := by
  unfold frameVec
  rw [frameField_eq, extChart_coe]
  rfl

lemma inv11 (M : Matrix (Fin 1) (Fin 1) ℝ) (i j : Fin 1) : M⁻¹ i j = (M 0 0)⁻¹ := by
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  rw [Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one, Ring.inverse_eq_inv']
  simp

lemma mc_alg (c n m : ℝ) (hc : c ≠ 0) (W V : Model (2 * 1)) :
    (c * n)⁻¹ • (W - ((c * n)⁻¹ * (c * m)) • V) = c⁻¹ • (n⁻¹ • (W - (n⁻¹ * m) • V)) := by
  have e : (c * n)⁻¹ * (c * m) = n⁻¹ * m := by
    rw [mul_inv]
    calc c⁻¹ * n⁻¹ * (c * m) = c⁻¹ * c * (n⁻¹ * m) := by ring
      _ = n⁻¹ * m := by rw [inv_mul_cancel₀ hc, one_mul]
  rw [e, mul_inv, mul_smul]

lemma gammaApp_eq (p : XS.{u}) (y a b : Model (2 * 1)) :
    gammaApp (n := 1) (cyData.{u}).g p y a b = 0 := by
  unfold gammaApp coordChristoffel
  have e : ∀ (a' b' : Model (2 * 1)),
      (fun z => coordMetric (n := 1) (cyData.{u}).g p z a' b') = fun z => cfun z * inner ℝ a' b' :=
    fun a' b' => funext fun z => coordMetric_eq p z a' b'
  simp only [partDeriv, e, fderiv_cfun_mul]
  simp

lemma coordMetric_cy (p : XS.{u}) (y a b : Model (2 * 1)) :
    coordMetric (n := 1) (cyData.{u}).g p y a b = cfun y * inner ℝ a b :=
  coordMetric_eq p y a b

lemma meanCurv_eq (F : ℝ → LagrangianEmbedding 1 XS.{u} cyData LS.{v}) (t : ℝ) (x : LS.{v}) :
    meanCurvatureCoord F t x =
      (cfun (sig F t x.down))⁻¹ • Kfun (sig F t) x.down := by
  unfold meanCurvatureCoord
  simp only [frameVec_eq, frameField_eq, immersionCurve_eq, extChart_coe, gammaApp_eq, add_zero,
    inv11, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, coordMetric_cy,
    Fin.default_eq_zero]
  exact mc_alg _ _ _ (cfun_pos _).ne' _ _

lemma velocity_eq (F : ℝ → LagrangianEmbedding 1 XS.{u} cyData LS.{v}) (t : ℝ) (x : LS.{v}) :
    velocityCoord F t x = fderiv ℝ (fun s : ℝ => Fj F (s, x.down)) t 1 := by
  unfold velocityCoord
  simp only [extChart_coe]
  rfl

lemma contDiffAt_Fj (F : ℝ → LagrangianEmbedding 1 XS.{u} cyData LS.{v})
    (hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 (2 * 1)) ∞
      (fun P : ℝ × LS.{v} => (F P.1).toFun P.2) (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    {p : ℝ × Model 1} (hp : 0 < p.1) : ContDiffAt ℝ ∞ (Fj F) p := by
  have h1 := hsm (p.1, ⟨p.2⟩) ⟨hp.le, trivial⟩
  rw [contMDiffWithinAt_iff] at h1
  have h2 := h1.2
  have e1 : ∀ q : ℝ × Model 1,
      (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 1)) ((p.1, ⟨p.2⟩) : ℝ × LS.{v})).symm q = (q.1, ⟨q.2⟩) := by
    intro q
    rw [extChartAt_prod, PartialEquiv.prod_coe_symm, extChart_symm_coe]
    rfl
  have e2 : extChartAt (𝓘(ℝ, ℝ).prod (𝓡 1)) ((p.1, ⟨p.2⟩) : ℝ × LS.{v}) (p.1, ⟨p.2⟩) = p := by
    rw [extChartAt_prod, PartialEquiv.prod_coe, extChart_coe]
    rfl
  rw [e2] at h2
  have hpt : ∀ q : ℝ × Model 1, Fj F q = (extChartAt (𝓡 (2 * 1)) ((F p.1).toFun ⟨p.2⟩) ∘
      (fun P : ℝ × LS.{v} => (F P.1).toFun P.2) ∘
      (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 1)) ((p.1, ⟨p.2⟩) : ℝ × LS.{v})).symm) q := by
    intro q
    simp only [Function.comp_apply, e1, extChart_coe]
    rfl
  have h3 := h2.congr (fun q _ => hpt q) (hpt p)
  refine h3.contDiffAt ?_
  refine Filter.mem_of_superset ((isOpen_Ioi.prod isOpen_univ).mem_nhds
    (show p ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Model 1)) from ⟨hp, trivial⟩)) ?_
  intro q hq
  refine ⟨?_, ?_⟩
  · show (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 1)) ((p.1, ⟨p.2⟩) : ℝ × LS.{v})).symm q ∈
      Set.Ici (0 : ℝ) ×ˢ Set.univ
    rw [e1]
    exact ⟨Set.mem_Ici.2 (le_of_lt (Set.mem_Ioi.1 hq.1)), trivial⟩
  · exact ⟨q, rfl⟩

lemma vel_fderiv (F : ℝ → LagrangianEmbedding 1 XS.{u} cyData LS.{v})
    (hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 (2 * 1)) ∞
      (fun P : ℝ × LS.{v} => (F P.1).toFun P.2) (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (x : LS.{v}) :
    velocityCoord F t x = fderiv ℝ (Fj F) (t, x.down) (1, 0) := by
  rw [velocity_eq]
  have hd : HasFDerivAt (Fj F) (fderiv ℝ (Fj F) (t, x.down)) (t, x.down) :=
    ((contDiffAt_Fj F hsm (p := (t, x.down)) ht).differentiableAt (by simp)).hasFDerivAt
  have h := hd.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x.down)
  have e : (fun s : ℝ => Fj F (s, x.down)) = Fj F ∘ fun s : ℝ => (s, x.down) := rfl
  rw [e, h.fderiv]
  simp

lemma vel_zero (F : ℝ → LagrangianEmbedding 1 XS.{u} cyData LS.{v})
    (hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 (2 * 1)) ∞
      (fun P : ℝ × LS.{v} => (F P.1).toFun P.2) (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (heq : ∀ (t : ℝ), 0 ≤ t → ∀ x : LS.{v}, velocityCoord F t x = meanCurvatureCoord F t x)
    {t : ℝ} (ht : 0 < t) (x : LS.{v}) : velocityCoord F t x = 0 := by
  by_contra hne
  have hσ : ContDiff ℝ ∞ (sig F t) := contDiff_iff_contDiffAt.2 fun w =>
    (contDiffAt_Fj F hsm (p := (t, w)) ht).comp w (contDiffAt_const.prodMk contDiffAt_id)
  have hUc : Continuous (fun w : Model 1 => fderiv ℝ (Fj F) (t, w) (1, 0)) := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    have h1 : ContinuousAt (fderiv ℝ (Fj F)) (t, w) :=
      (contDiffAt_Fj F hsm (p := (t, w)) ht).continuousAt_fderiv (by simp)
    have h2 : ContinuousAt (fun w' : Model 1 => fderiv ℝ (Fj F) (t, w')) w :=
      ContinuousAt.comp (g := fderiv ℝ (Fj F)) (f := fun w' : Model 1 => (t, w')) h1
        (by fun_prop)
    exact h2.clm_apply continuousAt_const
  have hU : ∀ w : Model 1, fderiv ℝ (Fj F) (t, w) (1, 0) =
      (cfun (sig F t w))⁻¹ • Kfun (sig F t) w := by
    intro w
    have h := heq t ht.le ⟨w⟩
    rw [vel_fderiv F hsm ht, meanCurv_eq] at h
    exact h
  have hx : fderiv ℝ (Fj F) (t, x.down) (1, 0) ≠ 0 := by
    intro h0
    apply hne
    rw [vel_fderiv F hsm ht]
    exact h0
  have hK : Kfun (sig F t) x.down ≠ 0 := by
    intro h0
    apply hx
    rw [hU, h0, smul_zero]
  have hn : inner ℝ (Vf (sig F t) x.down) (Vf (sig F t) x.down) ≠ 0 := by
    intro h0
    apply hK
    unfold Kfun
    rw [h0, inv_zero, zero_smul]
  have hV0 : Vf (sig F t) x.down ≠ 0 := by
    intro h0
    apply hn
    rw [h0, inner_zero_left]
  have hVc : Continuous (Vf (sig F t)) :=
    (hσ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hσ1 : ContDiff ℝ ∞ (fun w' => fderiv ℝ (sig F t) w' e1) :=
    (hσ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hAc : Continuous (Af (sig F t)) :=
    (hσ1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hninv : ContinuousAt
      (fun w => (inner ℝ (Vf (sig F t) w) (Vf (sig F t) w))⁻¹) x.down :=
    ((hVc.inner hVc).continuousAt).inv₀ hn
  have hKc : ContinuousAt (Kfun (sig F t)) x.down :=
    hninv.smul (hAc.continuousAt.sub
      ((hninv.mul (hAc.inner hVc).continuousAt).smul hVc.continuousAt))
  have hcc : ContinuousAt (fun w => cfun (sig F t w)) x.down := by
    have hev : ∀ᶠ w in 𝓝 x.down, fderiv ℝ (Fj F) (t, w) (1, 0) ≠ 0 :=
      hUc.continuousAt.eventually_ne hx
    have hq : ContinuousAt
        (fun w => ‖Kfun (sig F t) w‖ / ‖fderiv ℝ (Fj F) (t, w) (1, 0)‖) x.down :=
      hKc.norm.div hUc.continuousAt.norm (norm_ne_zero_iff.2 hx)
    refine hq.congr ?_
    filter_upwards [hev] with w hw
    have h3 := cfun_pos (sig F t w)
    have h1 : ‖fderiv ℝ (Fj F) (t, w) (1, 0)‖ = (cfun (sig F t w))⁻¹ * ‖Kfun (sig F t) w‖ := by
      rw [hU w, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h3)]
    have hk : ‖Kfun (sig F t) w‖ ≠ 0 := by
      intro h0
      apply norm_ne_zero_iff.2 hw
      rw [h1, h0, mul_zero]
    rw [h1]
    field_simp
  have hl : HasDerivAt (fun s : ℝ => x.down + s • e1) e1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e1).const_add x.down
  have h0e : x.down + (0 : ℝ) • e1 = x.down := by simp
  refine cfun_not_cont (fun s : ℝ => sig F t (x.down + s • e1))
    (hσ.continuous.comp (by fun_prop)) (Vf (sig F t) x.down) 0 ?_ hV0 ?_
  · have hd : HasFDerivAt (sig F t) (fderiv ℝ (sig F t) (x.down + (0 : ℝ) • e1))
        (x.down + (0 : ℝ) • e1) :=
      ((hσ.differentiable (by simp)) _).hasFDerivAt
    have h := hd.comp_hasDerivAt (0 : ℝ) hl
    rw [h0e] at h
    exact h
  · have h3 : ContinuousAt (fun s : ℝ => x.down + s • e1) 0 := by fun_prop
    have h4 : ContinuousAt (fun w => cfun (sig F t w)) ((fun s : ℝ => x.down + s • e1) 0) := by
      show ContinuousAt (fun w => cfun (sig F t w)) (x.down + (0 : ℝ) • e1)
      rw [h0e]
      exact hcc
    exact ContinuousAt.comp (g := fun w => cfun (sig F t w))
      (f := fun s : ℝ => x.down + s • e1) h4 h3

lemma Fj_const (F : ℝ → LagrangianEmbedding 1 XS.{u} cyData LS.{v})
    (hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 (2 * 1)) ∞
      (fun P : ℝ × LS.{v} => (F P.1).toFun P.2) (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (heq : ∀ (t : ℝ), 0 ≤ t → ∀ x : LS.{v}, velocityCoord F t x = meanCurvatureCoord F t x)
    (w : Model 1) {t : ℝ} (ht : 0 < t) : Fj F (t, w) = Fj F (1, w) := by
  have hd : DifferentiableOn ℝ (fun s : ℝ => Fj F (s, w)) (Set.Ioi 0) := fun s hs =>
    (DifferentiableAt.comp (g := Fj F) (f := fun s : ℝ => (s, w)) s
      ((contDiffAt_Fj F hsm (p := (s, w)) hs).differentiableAt (by simp))
      (by fun_prop)).differentiableWithinAt
  have hz : Set.EqOn (fderiv ℝ (fun s : ℝ => Fj F (s, w))) 0 (Set.Ioi 0) := by
    intro s hs
    have h := vel_zero F hsm heq hs ⟨w⟩
    rw [velocity_eq] at h
    exact ContinuousLinearMap.ext_ring (by simpa using h)
  exact isOpen_Ioi.is_const_of_fderiv_eq_zero isPreconnected_Ioi hd hz
    (Set.mem_Ioi.2 ht) (Set.mem_Ioi.2 one_pos)

lemma Fj_zero (F : ℝ → LagrangianEmbedding 1 XS.{u} cyData LS.{v})
    (hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 (2 * 1)) ∞
      (fun P : ℝ × LS.{v} => (F P.1).toFun P.2) (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (heq : ∀ (t : ℝ), 0 ≤ t → ∀ x : LS.{v}, velocityCoord F t x = meanCurvatureCoord F t x)
    (w : Model 1) : Fj F (0, w) = Fj F (1, w) := by
  have hc : ContinuousWithinAt (fun s : ℝ => Fj F (s, w)) (Set.Ici 0) 0 := by
    have h1 : ContinuousWithinAt (fun P : ℝ × LS.{v} => (F P.1).toFun P.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.univ) (0, ⟨w⟩) :=
      hsm.continuousOn (0, ⟨w⟩) ⟨Set.mem_Ici.2 le_rfl, trivial⟩
    have h2 : ContinuousWithinAt (fun s : ℝ => ((s, ⟨w⟩) : ℝ × LS.{v})) (Set.Ici 0) 0 :=
      (by fun_prop : Continuous fun s : ℝ => ((s, ⟨w⟩) : ℝ × LS.{v})).continuousWithinAt
    have h3 : ContinuousWithinAt ((fun P : ℝ × LS.{v} => (F P.1).toFun P.2) ∘
        (fun s : ℝ => ((s, ⟨w⟩) : ℝ × LS.{v}))) (Set.Ici 0) 0 :=
      ContinuousWithinAt.comp (g := fun P : ℝ × LS.{v} => (F P.1).toFun P.2)
        (f := fun s : ℝ => ((s, ⟨w⟩) : ℝ × LS.{v})) (t := Set.Ici (0 : ℝ) ×ˢ Set.univ) h1 h2
        (fun s hs => ⟨hs, trivial⟩)
    exact ContinuousAt.comp_continuousWithinAt (g := ULift.down)
      continuous_uliftDown.continuousAt h3
  have ht1 : Tendsto (fun s : ℝ => Fj F (s, w)) (𝓝[>] 0) (𝓝 (Fj F (0, w))) :=
    hc.tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have ht2 : Tendsto (fun s : ℝ => Fj F (s, w)) (𝓝[>] 0) (𝓝 (Fj F (1, w))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (Fj_const F hsm heq w hs).symm
  exact tendsto_nhds_unique ht1 ht2

lemma aV_ne : aV ≠ 0 := by
  intro h
  have h' := congrArg toC h
  simp [aV] at h'

lemma mcf_false (F : ℝ → LagrangianEmbedding 1 XS.{u} cyData LS.{v})
    (hF0 : ∀ x : LS.{v}, (F 0).toFun x = Sfun x) (hMCF : IsLagrangianMCF F) : False := by
  obtain ⟨hsm, heq⟩ := hMCF
  have hσ : sig F 1 = S₀ := by
    funext w
    show Fj F (1, w) = S₀ w
    rw [← Fj_zero F hsm heq w]
    show ((F 0).toFun ⟨w⟩).down = S₀ w
    rw [hF0]
    rfl
  have h1 := heq 1 zero_le_one ⟨0⟩
  rw [vel_zero F hsm heq one_pos, meanCurv_eq, hσ] at h1
  have hK : Kfun S₀ 0 = 0 := by
    rcases smul_eq_zero.1 h1.symm with h | h
    · exact ((inv_ne_zero (cfun_pos _).ne') h).elim
    · exact h
  have hV : Vf S₀ 0 = aV := by
    unfold Vf
    rw [fderiv_S₀]
    simp
  have hA : Af S₀ 0 = (2 : ℝ) • bV := fderiv2_S₀ 0
  unfold Kfun at hK
  rw [hV, hA] at hK
  rcases smul_eq_zero.1 hK with h | h
  · exact (inv_ne_zero (real_inner_self_pos.2 aV_ne).ne') h
  · have h2 := congrArg toC h
    rw [map_sub, map_smul, map_smul, map_zero] at h2
    simp only [aV, bV, LinearIsometryEquiv.apply_symm_apply] at h2
    have h3 := congrArg Complex.im h2
    simp at h3

end OMA.P_wpc_thomas_yau_conjecture

theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_thomas_yau_conjecture.main) := by
  intro hmain
  obtain ⟨F, G, hF0, hMCF, -, -, -⟩ :=
    hmain 1 one_pos
      OMA.P_wpc_thomas_yau_conjecture.XS
      OMA.P_wpc_thomas_yau_conjecture.cyData
      OMA.P_wpc_thomas_yau_conjecture.LS
      OMA.P_wpc_thomas_yau_conjecture.SG
      trivial
  exact OMA.P_wpc_thomas_yau_conjecture.mcf_false F hF0 hMCF
