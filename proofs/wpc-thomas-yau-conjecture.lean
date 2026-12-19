import OMAStatements.S_wpc_thomas_yau_conjecture

open OMA.S_wpc_thomas_yau_conjecture

namespace OMA.P_wpc_thomas_yau_conjecture

open Bundle Filter MeasureTheory Set Metric
open scoped Bundle ContDiff ENNReal Manifold MeasureTheory NNReal Topology

universe u

noncomputable def toC : Model 1 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

noncomputable def toCL : Model 1 →L[ℝ] ℂ := toC.toContinuousLinearEquiv.toContinuousLinearMap

lemma toCL_apply (v : Model 1) : toCL v = toC v := rfl

noncomputable def JCLM : Model 1 →L[ℝ] Model 1 :=
  (toC.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((Complex.I • ContinuousLinearMap.id ℝ ℂ).comp toCL)

lemma toC_JCLM (v : Model 1) : toC (JCLM v) = Complex.I * toC v := by
  simp [JCLM, toCL]

lemma JCLM_sq (v : Model 1) : JCLM (JCLM v) = -v := by
  apply toC.injective
  rw [toC_JCLM, toC_JCLM, ← mul_assoc, Complex.I_mul_I]
  simp

lemma inner_toC (u v : Model 1) :
    inner ℝ u v = (toC u).re * (toC v).re + (toC u).im * (toC v).im := by
  rw [← toC.inner_map_map u v, Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma inner_JCLM_JCLM (u v : Model 1) : inner ℝ (JCLM u) (JCLM v) = inner ℝ u v := by
  simp only [inner_toC, toC_JCLM, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

lemma inner_JCLM_left (u v : Model 1) :
    inner ℝ (JCLM u) v = (toC u).re * (toC v).im - (toC u).im * (toC v).re := by
  simp only [inner_toC, toC_JCLM, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

noncomputable def hC (z : ℂ) : ℂ := Complex.exp z * (z - 1) / z ^ 2

noncomputable def WC (z : ℂ) : ℂ := Complex.exp z / z

lemma hC_ne_zero {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : hC z ≠ 0 := by
  unfold hC
  exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.mpr h1)) (pow_ne_zero _ h0)

lemma hasDerivAt_WC {z : ℂ} (h0 : z ≠ 0) : HasDerivAt WC (hC z) z := by
  have h := (Complex.hasDerivAt_exp z).div (hasDerivAt_id z) h0
  have e : hC z = (Complex.exp z * id z - Complex.exp z * 1) / id z ^ 2 := by
    simp only [hC, id]
    ring
  rw [e]
  exact h

lemma differentiableAt_hC {z : ℂ} (h0 : z ≠ 0) : DifferentiableAt ℂ hC z := by
  unfold hC
  exact ((Complex.differentiable_exp.differentiableAt).mul
    (differentiableAt_id.sub_const 1)).div (differentiableAt_id.pow 2) (pow_ne_zero 2 h0)

lemma contDiffAt_hC {z : ℂ} (h0 : z ≠ 0) : ContDiffAt ℝ ∞ hC z := by
  have h : ContDiffAt ℂ ∞ hC z := by
    unfold hC
    exact (Complex.contDiff_exp.contDiffAt.mul (contDiffAt_id.sub contDiffAt_const)).div
      (contDiffAt_id.pow 2) (pow_ne_zero 2 h0)
  exact h.restrict_scalars ℝ

def U : Set (Model 1) := {z | toC z ≠ 0 ∧ toC z ≠ 1}

lemma isOpen_U : IsOpen U :=
  (isOpen_ne.preimage toC.continuous).inter (isOpen_ne.preimage toC.continuous)

lemma U_eq : U = ({toC.symm 0, toC.symm 1} : Set (Model 1))ᶜ := by
  ext z
  simp only [U, mem_setOf_eq, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨fun h => h0 (by rw [h]; simp), fun h => h1 (by rw [h]; simp)⟩
  · rintro ⟨h0, h1⟩
    exact ⟨fun h => h0 (by rw [← h]; simp), fun h => h1 (by rw [← h]; simp)⟩

lemma isPreconnected_U : IsPreconnected U := by
  rw [U_eq]
  have hr : 1 < Module.rank ℝ (Model 1) := by
    have h2 : ((1 : ℕ) : Cardinal) < Module.rank ℝ (Model 1) :=
      Module.lt_rank_of_lt_finrank (by simp)
    simpa using h2
  exact ((Set.toFinite _).countable.isPathConnected_compl_of_one_lt_rank hr).isConnected.isPreconnected

noncomputable def rhoM (z : Model 1) : ℝ := ‖hC (toC z)‖ ^ 2

lemma rhoM_pos {z : Model 1} (hz : z ∈ U) : 0 < rhoM z :=
  pow_pos (norm_pos_iff.mpr (hC_ne_zero hz.1 hz.2)) 2

lemma contDiffAt_rhoM {z : Model 1} (hz : z ∈ U) : ContDiffAt ℝ ∞ rhoM z := by
  have h1 : ContDiffAt ℝ ∞ (fun w : Model 1 => hC (toC w)) z :=
    (contDiffAt_hC hz.1).comp z toC.contDiff.contDiffAt
  exact h1.norm_sq ℝ

structure XSpace : Type u where
  val : Model 1
  mem : val ∈ U

namespace XSpace

lemma val_injective : Function.Injective (val : XSpace.{u} → Model 1) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ (h : a = b)
  subst h
  rfl

lemma range_val : Set.range (val : XSpace.{u} → Model 1) = U := by
  ext z
  exact ⟨fun ⟨x, hx⟩ => hx ▸ x.mem, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩

lemma sqrt_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

noncomputable instance instMetricSpace : MetricSpace XSpace.{u} :=
  letI : TopologicalSpace XSpace.{u} := TopologicalSpace.induced val inferInstance
  MetricSpace.ofDistTopology (fun x y => Real.sqrt (dist x.val y.val))
    (fun x => by simp)
    (fun x y => by simp [dist_comm])
    (fun x y z =>
      (Real.sqrt_le_sqrt (dist_triangle x.val y.val z.val)).trans
        (sqrt_add_le _ _ dist_nonneg dist_nonneg))
    (fun s => by
      rw [isOpen_iff_mem_nhds]
      refine forall₂_congr fun x _ => ?_
      rw [nhds_induced, (Metric.nhds_basis_ball.comap val).mem_iff]
      constructor
      · rintro ⟨ε, hε, h⟩
        refine ⟨Real.sqrt ε, Real.sqrt_pos.mpr hε, fun y hy => h ?_⟩
        rw [mem_preimage, Metric.mem_ball, dist_comm]
        exact (Real.sqrt_lt_sqrt_iff dist_nonneg).mp hy
      · rintro ⟨ε, hε, h⟩
        refine ⟨ε ^ 2, by positivity, fun y hy => h y ?_⟩
        rw [mem_preimage, Metric.mem_ball, dist_comm] at hy
        calc Real.sqrt (dist x.val y.val) < Real.sqrt (ε ^ 2) :=
              Real.sqrt_lt_sqrt dist_nonneg hy
          _ = ε := Real.sqrt_sq hε.le)
    (fun x y h => val_injective (dist_eq_zero.mp ((Real.sqrt_eq_zero dist_nonneg).mp h)))

lemma dist_eq (x y : XSpace.{u}) : dist x y = Real.sqrt (dist x.val y.val) := rfl

lemma isInducing_val : Topology.IsInducing (val : XSpace.{u} → Model 1) := ⟨rfl⟩

lemma isOpenEmbedding_val : Topology.IsOpenEmbedding (val : XSpace.{u} → Model 1) :=
  ⟨⟨isInducing_val, val_injective⟩, by rw [range_val]; exact isOpen_U⟩

noncomputable instance instMeasurableSpace : MeasurableSpace XSpace.{u} := borel XSpace.{u}

instance instBorelSpace : BorelSpace XSpace.{u} := ⟨rfl⟩

instance instSecondCountableTopology : SecondCountableTopology XSpace.{u} :=
  isInducing_val.secondCountableTopology

lemma two_mem_U : toC.symm 2 ∈ U := by
  refine ⟨?_, ?_⟩ <;> simp

instance instNonempty : Nonempty XSpace.{u} := ⟨⟨toC.symm 2, two_mem_U⟩⟩

instance instConnectedSpace : ConnectedSpace XSpace.{u} where
  isPreconnected_univ := by
    rw [← isInducing_val.isPreconnected_image, image_univ, range_val]
    exact isPreconnected_U
  toNonempty := instNonempty

noncomputable instance instChartedSpace : ChartedSpace (Model 1) XSpace.{u} :=
  isOpenEmbedding_val.singletonChartedSpace

instance instIsManifold : IsManifold 𝓘(ℝ, Model 1) ∞ XSpace.{u} :=
  isOpenEmbedding_val.isManifold_singleton

lemma chart_coe (x : XSpace.{u}) : ⇑(chartAt (Model 1) x) = val :=
  isOpenEmbedding_val.singletonChartedSpace_chartAt_eq

lemma chart_target (x : XSpace.{u}) : (chartAt (Model 1) x).target = U := by
  have h : (chartAt (Model 1) x).target = Set.range (val : XSpace.{u} → Model 1) := by
    change (isOpenEmbedding_val.toOpenPartialHomeomorph val).target = _
    simp
  rw [h, range_val]

lemma chart_source (x : XSpace.{u}) : (chartAt (Model 1) x).source = Set.univ := by
  change (isOpenEmbedding_val.toOpenPartialHomeomorph val).source = _
  simp

lemma val_chart_symm (x : XSpace.{u}) {y : Model 1} (hy : y ∈ U) :
    ((chartAt (Model 1) x).symm y).val = y := by
  have h := (chartAt (Model 1) x).right_inv (by rw [chart_target]; exact hy)
  rwa [chart_coe] at h

lemma contMDiff_val : ContMDiff 𝓘(ℝ, Model 1) 𝓘(ℝ, Model 1) ∞ (val : XSpace.{u} → Model 1) :=
  contMDiff_isOpenEmbedding isOpenEmbedding_val

lemma mfderiv_chart (x x' : XSpace.{u}) :
    mfderiv 𝓘(ℝ, Model 1) 𝓘(ℝ, Model 1) (chartAt (Model 1) x) x' =
      ContinuousLinearMap.id ℝ (Model 1) := by
  have e : (extChartAt 𝓘(ℝ, Model 1) x' : XSpace.{u} → Model 1) = chartAt (Model 1) x := by
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
    rfl
  rw [← e]
  exact mfderiv_extChartAt_self

lemma mfderiv_chart_symm (x : XSpace.{u}) {y : Model 1} (hy : y ∈ U) :
    mfderiv 𝓘(ℝ, Model 1) 𝓘(ℝ, Model 1) (chartAt (Model 1) x).symm y =
      ContinuousLinearMap.id ℝ (Model 1) := by
  have hy' : y ∈ (extChartAt 𝓘(ℝ, Model 1) x).target := by
    simp
    exact ⟨⟨y, hy⟩, rfl⟩
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, Model 1)) hy'
  have e1 : ((extChartAt 𝓘(ℝ, Model 1) x).symm : Model 1 → XSpace.{u}) =
      (chartAt (Model 1) x).symm := by
    ext z
    simp
  have e2 : (extChartAt 𝓘(ℝ, Model 1) x : XSpace.{u} → Model 1) = chartAt (Model 1) x := by
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  rw [e1, e2, mfderiv_chart] at h
  simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
  exact (ContinuousLinearMap.id_comp _).symm.trans h

def toM (x : XSpace.{u}) (a : TangentSpace 𝓘(ℝ, Model 1) x) : Model 1 := a

lemma mfderiv_val_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H' M] (g : M → XSpace.{u}) (y : M)
    (hg : MDifferentiableAt I' 𝓘(ℝ, Model 1) g y) (v : TangentSpace I' y) :
    mfderiv I' 𝓘(ℝ, Model 1) (val ∘ g) y v = toM (g y) (mfderiv I' 𝓘(ℝ, Model 1) g y v) := by
  have hval : MDifferentiableAt 𝓘(ℝ, Model 1) 𝓘(ℝ, Model 1) (val : XSpace.{u} → Model 1) (g y) :=
    (contMDiff_val (g y)).mdifferentiableAt (by simp)
  rw [mfderiv_comp y hval hg]
  have e : mfderiv 𝓘(ℝ, Model 1) 𝓘(ℝ, Model 1) (val : XSpace.{u} → Model 1) (g y) =
      ContinuousLinearMap.id ℝ (Model 1) := by
    have h := mfderiv_chart (g y) (g y)
    rwa [chart_coe] at h
  rw [e]
  rfl

noncomputable def rho (x : XSpace.{u}) : ℝ := rhoM x.val

lemma rho_pos (x : XSpace.{u}) : 0 < rho x := rhoM_pos x.mem

lemma contMDiff_rho : ContMDiff 𝓘(ℝ, Model 1) 𝓘(ℝ, ℝ) ∞ (rho : XSpace.{u} → ℝ) := by
  intro x
  exact (contDiffAt_rhoM x.mem).contMDiffAt.comp x (contMDiff_val x)

noncomputable def innerR : Model 1 →L[ℝ] Model 1 →L[ℝ] ℝ := innerSL ℝ

noncomputable def riemInner (x : XSpace.{u}) :
    TangentSpace 𝓘(ℝ, Model 1) x →L[ℝ] TangentSpace 𝓘(ℝ, Model 1) x →L[ℝ] ℝ :=
  (rho x) • innerR

lemma riemInner_apply (x : XSpace.{u}) (v w : Model 1) :
    riemInner x v w = rho x * inner ℝ v w := rfl

lemma riemInner_symm (x : XSpace.{u}) (v w : Model 1) : riemInner x v w = riemInner x w v := by
  rw [riemInner_apply, riemInner_apply, real_inner_comm]

lemma riemInner_pos (x : XSpace.{u}) (v : Model 1) (hv : v ≠ 0) : 0 < riemInner x v v := by
  rw [riemInner_apply]
  exact mul_pos (rho_pos x) (real_inner_self_pos.mpr hv)

lemma riemInner_bdd (x : XSpace.{u}) :
    Bornology.IsVonNBounded ℝ {v : Model 1 | riemInner x v v < 1} := by
  have ha : 0 < ‖hC (toC x.val)‖ := norm_pos_iff.mpr (hC_ne_zero x.mem.1 x.mem.2)
  refine (NormedSpace.isVonNBounded_ball ℝ (Model 1) (‖hC (toC x.val)‖)⁻¹).subset ?_
  intro v hv
  rw [mem_setOf_eq, riemInner_apply, real_inner_self_eq_norm_sq] at hv
  have hv' : (‖hC (toC x.val)‖ * ‖v‖) ^ 2 < 1 := by
    rw [mul_pow]
    exact hv
  have h1 : ‖hC (toC x.val)‖ * ‖v‖ < 1 := by
    by_contra hcon
    push_neg at hcon
    nlinarith [hcon]
  rw [Metric.mem_ball, dist_zero_right]
  calc ‖v‖ = (‖hC (toC x.val)‖)⁻¹ * (‖hC (toC x.val)‖ * ‖v‖) := by
        field_simp
    _ < (‖hC (toC x.val)‖)⁻¹ * 1 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr ha)
    _ = (‖hC (toC x.val)‖)⁻¹ := mul_one _

lemma triv_apply (x₀ x : XSpace.{u}) (v : Model 1) :
    (trivializationAt (Model 1) (TangentSpace 𝓘(ℝ, Model 1)) x₀
      (⟨x, v⟩ : TangentBundle 𝓘(ℝ, Model 1) XSpace.{u})).2 = v := by
  rw [TangentBundle.trivializationAt_apply]
  have hev : ((chartAt (Model 1) x₀).extend 𝓘(ℝ, Model 1) ∘
      ((chartAt (Model 1) x).extend 𝓘(ℝ, Model 1)).symm) =ᶠ[𝓝 x.val] id := by
    filter_upwards [isOpen_U.mem_nhds x.mem] with z hz
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq, chart_coe]
    exact val_chart_symm x hz
  have hpt : (chartAt (Model 1) x).extend 𝓘(ℝ, Model 1) x = x.val := by
    simp only [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Function.comp_apply,
      id_eq, chart_coe]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rw [hpt, hev.fderiv_eq, fderiv_id]
  rfl

lemma triv_symm (x₀ x : XSpace.{u}) (v : Model 1) :
    (trivializationAt (Model 1) (TangentSpace 𝓘(ℝ, Model 1)) x₀).symm x v = v := by
  have hb : x ∈ (trivializationAt (Model 1) (TangentSpace 𝓘(ℝ, Model 1)) x₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, chart_source]
    exact mem_univ _
  have h := (trivializationAt (Model 1) (TangentSpace 𝓘(ℝ, Model 1)) x₀).symm_apply_apply_mk hb v
  rw [triv_apply] at h
  exact h

lemma hom_triv (x₀ x : XSpace.{u}) :
    (trivializationAt (Model 1 →L[ℝ] Model 1 →L[ℝ] ℝ)
      (fun b : XSpace.{u} => TangentSpace 𝓘(ℝ, Model 1) b →L[ℝ]
        TangentSpace 𝓘(ℝ, Model 1) b →L[ℝ] ℝ) x₀
      ⟨x, riemInner x⟩).2 = rho x • innerR := by
  ext v w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
  rw [triv_symm, triv_symm]
  rfl

noncomputable def riemMetric :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Model 1) ∞ (Model 1)
      (fun x : XSpace.{u} => TangentSpace 𝓘(ℝ, Model 1) x) where
  inner := riemInner
  symm x v w := riemInner_symm x v w
  pos x v hv := riemInner_pos x v hv
  isVonNBounded x := riemInner_bdd x
  contMDiff := by
    intro x₀
    rw [contMDiffAt_section]
    refine ContMDiffAt.congr_of_eventuallyEq
      ((contMDiff_rho x₀).smul
        (contMDiffAt_const (c := innerR)))
      (Eventually.of_forall fun x => ?_)
    exact hom_triv x₀ x

noncomputable instance instRiemannianBundle :
    RiemannianBundle (fun x : XSpace.{u} => TangentSpace 𝓘(ℝ, Model 1) x) :=
  ⟨riemMetric.toRiemannianMetric⟩

instance instIsContMDiffRiemannianBundle :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Model 1) ∞ (Model 1)
      (fun x : XSpace.{u} => TangentSpace 𝓘(ℝ, Model 1) x) :=
  ⟨riemMetric.inner, riemMetric.contMDiff, fun _ _ _ => rfl⟩

lemma inner_X_eq (x : XSpace.{u}) (a b : TangentSpace 𝓘(ℝ, Model 1) x) :
    inner ℝ a b = riemInner x a b := rfl

noncomputable def A1 : Model 1 [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Model 1) ℂ (0 : Fin 1) toCL

lemma A1_apply (v : Fin 1 → Model 1) : A1 v = toC (v 0) := rfl

noncomputable def Jx (x : XSpace.{u}) :
    Tang 1 (X := XSpace.{u}) x →L[ℝ] Tang 1 (X := XSpace.{u}) x := JCLM

noncomputable def omegaForm (x : XSpace.{u}) (a b : Tang 1 (X := XSpace.{u}) x) : ℝ :=
  inner ℝ (Jx x a) b

lemma omegaForm_apply (x : XSpace.{u}) (a b : Model 1) :
    omegaForm x a b = ((toC a).re * (toC b).im - (toC a).im * (toC b).re) * rho x := by
  change riemInner x (JCLM a) b = _
  rw [riemInner_apply, inner_JCLM_left, mul_comm]

noncomputable def OmegaForm (x : XSpace.{u}) : Tang 1 (X := XSpace.{u}) x [⋀^Fin 1]→L[ℝ] ℂ :=
  hC (toC x.val) • A1

lemma OmegaForm_apply (x : XSpace.{u}) (v : Fin 1 → Model 1) :
    OmegaForm x v = hC (toC x.val) * toC (v 0) := rfl

lemma endomInChart_eq (p : XSpace.{u}) {y : Model 1} (hy : y ∈ U) :
    endomInChart XSpace.{u} Jx p y = JCLM := by
  unfold endomInChart
  dsimp only
  rw [mfderiv_chart_symm p hy, mfderiv_chart]
  exact ContinuousLinearMap.ext fun v => rfl

lemma formInChart_eq (x : XSpace.{u}) {y : Model 1} (hy : y ∈ U) :
    formInChart (d := 1) (X := XSpace.{u}) OmegaForm x y = hC (toC y) • A1 := by
  unfold formInChart
  dsimp only
  rw [mfderiv_chart_symm x hy]
  ext v
  change hC (toC ((chartAt (Model 1) x).symm y).val) * toC (v 0) = hC (toC y) * toC (v 0)
  rw [val_chart_symm x hy]

lemma twoForm_eq (x : XSpace.{u}) {z : Model 1} (hz : z ∈ U) (a b : Model 1) :
    twoFormInChart XSpace.{u} omegaForm x z a b =
      ((toC a).re * (toC b).im - (toC a).im * (toC b).re) * rhoM z := by
  have e : twoFormInChart XSpace.{u} omegaForm x z a b =
      omegaForm ((chartAt (Model 1) x).symm z)
        (mfderiv 𝓘(ℝ, Model 1) 𝓘(ℝ, Model 1) (chartAt (Model 1) x).symm z a)
        (mfderiv 𝓘(ℝ, Model 1) 𝓘(ℝ, Model 1) (chartAt (Model 1) x).symm z b) := rfl
  rw [e, mfderiv_chart_symm x hz]
  exact (omegaForm_apply ((chartAt (Model 1) x).symm z) a b).trans
    (by rw [rho, val_chart_symm x hz])

lemma model_decomp (a : Model 1) :
    a = (toC a).re • toC.symm 1 + (toC a).im • toC.symm Complex.I := by
  apply toC.injective
  apply Complex.ext <;> simp

lemma omega_closed_aux : IsClosedTwoForm (d := 1) (X := XSpace.{u}) omegaForm := by
  intro x y hy a b c
  have hyU : y ∈ U := by rwa [chart_target] at hy
  have hl : HasFDerivAt rhoM (fderiv ℝ rhoM y) y :=
    ((contDiffAt_rhoM hyU).differentiableAt (by simp)).hasFDerivAt
  have key : ∀ p q : Model 1,
      fderiv ℝ (fun z => twoFormInChart XSpace.{u} omegaForm x z p q) y =
        ((toC p).re * (toC q).im - (toC p).im * (toC q).re) • fderiv ℝ rhoM y := by
    intro p q
    have h1 : (fun z => twoFormInChart XSpace.{u} omegaForm x z p q) =ᶠ[𝓝 y]
        fun z => ((toC p).re * (toC q).im - (toC p).im * (toC q).re) * rhoM z := by
      filter_upwards [isOpen_U.mem_nhds hyU] with z hz
      exact twoForm_eq x hz p q
    exact ((hl.const_mul _).congr_of_eventuallyEq h1).fderiv
  rw [key b c, key c a, key a b]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hd : ∀ p : Model 1, fderiv ℝ rhoM y p =
      (toC p).re * fderiv ℝ rhoM y (toC.symm 1) +
        (toC p).im * fderiv ℝ rhoM y (toC.symm Complex.I) := by
    intro p
    conv_lhs => rw [model_decomp p]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hd a, hd b, hd c]
  ring

lemma removeIdx_zero : removeIdx (0 : Fin 2) (0 : Fin 1) = 1 := rfl

lemma removeIdx_one : removeIdx (1 : Fin 2) (0 : Fin 1) = 0 := rfl

lemma Omega_closed_aux : IsClosedForm (d := 1) (X := XSpace.{u}) OmegaForm := by
  intro x y hy v
  have hyU : y ∈ U := by rwa [chart_target] at hy
  have hG : HasFDerivAt (fun z : Model 1 => hC (toC z))
      ((((1 : ℂ →L[ℂ] ℂ).smulRight (deriv hC (toC y))).restrictScalars ℝ).comp toCL) y :=
    ((differentiableAt_hC hyU.1).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp y
      toC.toContinuousLinearEquiv.hasFDerivAt
  have key : ∀ (a : Fin 1 → Model 1) (w : Model 1),
      fderiv ℝ (fun z => formInChart (d := 1) (X := XSpace.{u}) OmegaForm x z a) y w =
        toC (a 0) * (toC w * deriv hC (toC y)) := by
    intro a w
    have h1 : (fun z => formInChart (d := 1) (X := XSpace.{u}) OmegaForm x z a) =ᶠ[𝓝 y]
        fun z => hC (toC z) * toC (a 0) := by
      filter_upwards [isOpen_U.mem_nhds hyU] with z hz
      rw [formInChart_eq x hz]
      rfl
    rw [((hG.mul_const (toC (a 0))).congr_of_eventuallyEq h1).fderiv]
    simp [toCL_apply]
  rw [Fin.sum_univ_two, key, key]
  simp only [removeIdx_zero, removeIdx_one]
  simp
  ring

lemma norm_X_sq (x : XSpace.{u}) (a : TangentSpace 𝓘(ℝ, Model 1) x) :
    ‖a‖ ^ 2 = rho x * ‖toM x a‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq a, ← real_inner_self_eq_norm_sq (toM x a)]
  rfl

lemma OmegaForm_toM (x : XSpace.{u}) (v : Fin 1 → Tang 1 (X := XSpace.{u}) x) :
    OmegaForm x v = hC (toC x.val) * toC (toM x (v 0)) := rfl

lemma Omega_unit_aux (x : XSpace.{u}) (v : Fin 1 → Tang 1 (X := XSpace.{u}) x)
    (hv : Orthonormal ℝ v) : ‖OmegaForm x v‖ = 1 := by
  have h1 : ‖v 0‖ = 1 := hv.1 0
  have h2 := norm_X_sq x (v 0)
  rw [h1] at h2
  rw [OmegaForm_toM, norm_mul, toC.norm_map]
  have hnn : 0 ≤ ‖hC (toC x.val)‖ * ‖toM x (v 0)‖ := by positivity
  have hsq : (‖hC (toC x.val)‖ * ‖toM x (v 0)‖) ^ 2 = 1 := by
    rw [mul_pow]
    exact h2.symm.trans (by simp)
  rw [← Real.sqrt_sq hnn, hsq, Real.sqrt_one]

lemma g_J_aux (x : XSpace.{u}) (a b : Model 1) :
    riemInner x (JCLM a) (JCLM b) = riemInner x a b := by
  rw [riemInner_apply, riemInner_apply, inner_JCLM_JCLM]

lemma d0_aux (x : XSpace.{u}) (w : Model 1) :
    hC (toC x.val) * toC (JCLM w) = Complex.I * (hC (toC x.val) * toC w) := by
  rw [toC_JCLM]
  ring

noncomputable def cyData : CalabiYauData (d := 1) XSpace.{u} where
  J := Jx
  J_smooth := fun x i => by
    rw [chart_target]
    refine (contDiffOn_const (c := (JCLM (basisVec i)) i)).congr fun y hy => ?_
    rw [endomInChart_eq x hy]
  g_J := fun x a b => g_J_aux x a b
  J_sq := fun x v => JCLM_sq v
  omega := omegaForm
  omega_def := fun _ _ _ => rfl
  omega_closed := omega_closed_aux
  Omega := OmegaForm
  Omega_smooth := fun x => by
    rw [chart_target]
    have h : ContDiffOn ℝ ∞ (fun y : Model 1 => hC (toC y) • A1) U := fun y hy =>
      (((contDiffAt_hC hy.1).comp y toC.contDiff.contDiffAt).smul
        contDiffAt_const).contDiffWithinAt
    exact h.congr fun y hy => formInChart_eq x hy
  Omega_ne_zero := fun z h => by
    have h1 : OmegaForm z (fun _ => toC.symm 1) = 0 := by
      rw [h]
      rfl
    rw [OmegaForm_apply] at h1
    simp at h1
    exact hC_ne_zero z.mem.1 z.mem.2 h1
  Omega_is_d0 := fun x v i => by
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have hu : Function.update v 0 (Jx x (v 0)) 0 = Jx x (v 0) := Function.update_self _ _ _
    have e : OmegaForm x (Function.update v 0 (Jx x (v 0))) =
        hC (toC x.val) * toC (toM x (Function.update v 0 (Jx x (v 0)) 0)) := rfl
    rw [e, hu]
    exact d0_aux x (v 0)
  Omega_closed := Omega_closed_aux
  Omega_unit := Omega_unit_aux

end XSpace

abbrev EL : Type u := EuclideanSpace ℝ (ULift.{u} (Fin 2))

noncomputable def cE : EL.{u} ≃ₗᵢ[ℝ] ℂ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Equiv.ulift).trans
    Complex.orthonormalBasisOneI.repr.symm

instance instFactEL : Fact (Module.finrank ℝ EL.{u} = 1 + 1) := ⟨by simp⟩

abbrev LSpace : Type u := Metric.sphere (0 : EL.{u}) 1

noncomputable def lpt (c : ℂ) (hc : ‖c‖ = 1) : LSpace.{u} := ⟨cE.symm c, by simp [hc]⟩

noncomputable def cL (y : LSpace.{u}) : ℂ := cE (y : EL.{u})

lemma norm_cL (y : LSpace.{u}) : ‖cL y‖ = 1 := by
  rw [cL, cE.norm_map]
  exact mem_sphere_zero_iff_norm.mp y.2

instance instNonemptyL : Nonempty LSpace.{u} := ⟨lpt 1 (by simp)⟩

lemma rank_EL : 1 < Module.rank ℝ EL.{u} := by
  have h2 : ((1 : ℕ) : Cardinal) < Module.rank ℝ EL.{u} :=
    Module.lt_rank_of_lt_finrank (by simp)
  simpa using h2

instance instConnectedL : ConnectedSpace LSpace.{u} :=
  isConnected_iff_connectedSpace.mp (isConnected_sphere rank_EL 0 zero_le_one)

noncomputable def PhiL : EL.{u} →L[ℝ] Model 1 :=
  (2 : ℝ) • ((toC.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    cE.toContinuousLinearEquiv.toContinuousLinearMap)

lemma toC_PhiL (e : EL.{u}) : toC (PhiL e) = 2 * cE e := by
  simp [PhiL]

lemma PhiL_injective : Function.Injective (PhiL.{u} : EL.{u} → Model 1) := by
  intro e e' h
  have h1 := congrArg toC h
  rw [toC_PhiL, toC_PhiL] at h1
  exact cE.injective (mul_left_cancel₀ two_ne_zero h1)

lemma PhiL_mem (y : LSpace.{u}) : PhiL (y : EL.{u}) ∈ U := by
  have h : toC (PhiL (y : EL.{u})) = 2 * cL y := toC_PhiL _
  have hn : ‖toC (PhiL (y : EL.{u}))‖ = 2 := by
    rw [h, norm_mul, norm_cL]
    simp
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · rw [h0, norm_zero] at hn
    norm_num at hn
  · rw [h1, norm_one] at hn
    norm_num at hn

noncomputable def f₀ (y : LSpace.{u}) : XSpace.{u} := ⟨PhiL (y : EL.{u}), PhiL_mem y⟩

lemma val_f₀ : (XSpace.val ∘ f₀.{u}) =
    (PhiL.{u} : EL.{u} → Model 1) ∘ ((↑) : LSpace.{u} → EL.{u}) := rfl

lemma toC_f₀ (y : LSpace.{u}) : toC (f₀ y).val = 2 * cL y := toC_PhiL _

lemma contMDiff_f₀ : ContMDiff 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) ∞ f₀.{u} := by
  apply ContMDiff.of_comp_isOpenEmbedding XSpace.isOpenEmbedding_val
  rw [val_f₀]
  exact PhiL.contMDiff.comp contMDiff_coe_sphere

lemma f₀_injective : Function.Injective f₀.{u} := by
  intro y y' h
  have h1 : PhiL (y : EL.{u}) = PhiL (y' : EL.{u}) := congrArg XSpace.val h
  exact Subtype.ext (PhiL_injective h1)

lemma mdiff_f₀ (y : LSpace.{u}) : MDifferentiableAt 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) f₀.{u} y :=
  (contMDiff_f₀ y).mdifferentiableAt (by simp)

lemma mdiff_coe (y : LSpace.{u}) :
    MDifferentiableAt 𝓘(ℝ, LModel 1) 𝓘(ℝ, EL.{u}) ((↑) : LSpace.{u} → EL.{u}) y :=
  (contMDiff_coe_sphere (m := ∞) y).mdifferentiableAt (by simp)

lemma mfderiv_f₀ (y : LSpace.{u}) (v : TangentSpace 𝓘(ℝ, LModel 1) y) :
    XSpace.toM (f₀ y) (mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) f₀.{u} y v) =
      PhiL (mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, EL.{u}) ((↑) : LSpace.{u} → EL.{u}) y v) := by
  rw [← XSpace.mfderiv_val_comp f₀ y (mdiff_f₀ y) v, val_f₀,
    mfderiv_comp y ((PhiL.contMDiff (n := ∞)).mdifferentiableAt (by simp)) (mdiff_coe y)]
  simp only [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

lemma tangent_coe (y : LSpace.{u}) (v : TangentSpace 𝓘(ℝ, LModel 1) y) :
    ∃ lam : ℝ, cE (mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, EL.{u}) ((↑) : LSpace.{u} → EL.{u}) y v) =
      lam * Complex.I * cL y := by
  obtain ⟨w, hw⟩ : ∃ w : EL.{u},
      w = mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, EL.{u}) ((↑) : LSpace.{u} → EL.{u}) y v := ⟨_, rfl⟩
  rw [← hw]
  have hmem : w ∈ (Submodule.span ℝ {(y : EL.{u})})ᗮ := by
    rw [← range_mfderiv_coe_sphere (n := 1) y]
    exact ⟨v, hw.symm⟩
  have hin : inner ℝ (y : EL.{u}) w = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem
  have hin2 : inner ℝ (cL y) (cE w) = 0 := by
    rw [cL, cE.inner_map_map]
    exact hin
  rw [Complex.inner] at hin2
  have hcc : (starRingEnd ℂ) (cL y) * cL y = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_cL]
    simp
  refine ⟨(cE w * (starRingEnd ℂ) (cL y)).im, ?_⟩
  have h3 : cE w * (starRingEnd ℂ) (cL y) =
      ((cE w * (starRingEnd ℂ) (cL y)).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hin2]
  calc cE w = cE w * ((starRingEnd ℂ) (cL y) * cL y) := by rw [hcc, mul_one]
    _ = (cE w * (starRingEnd ℂ) (cL y)) * cL y := by ring
    _ = ((cE w * (starRingEnd ℂ) (cL y)).im : ℂ) * Complex.I * cL y :=
        congrArg (fun t => t * cL y) h3

lemma toC_df₀ (y : LSpace.{u}) (v : TangentSpace 𝓘(ℝ, LModel 1) y) :
    ∃ lam : ℝ, toC (XSpace.toM (f₀ y) (mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) f₀.{u} y v)) =
      2 * (lam * Complex.I * cL y) := by
  obtain ⟨lam, hlam⟩ := tangent_coe y v
  exact ⟨lam, (congrArg toC (mfderiv_f₀ y v)).trans
    ((toC_PhiL _).trans (congrArg (fun t => 2 * t) hlam))⟩

lemma f₀_immersion (y : LSpace.{u}) :
    Function.Injective (mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) f₀.{u} y) := by
  intro v v' h
  have h1 := congrArg (XSpace.toM (f₀ y)) h
  rw [mfderiv_f₀, mfderiv_f₀] at h1
  exact mfderiv_coe_sphere_injective y (PhiL_injective h1)

lemma f₀_isotropic (y : LSpace.{u}) (a b : TangentSpace 𝓘(ℝ, LModel 1) y) :
    XSpace.omegaForm (f₀ y) (mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) f₀.{u} y a)
      (mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) f₀.{u} y b) = 0 := by
  obtain ⟨la, ha⟩ := toC_df₀ y a
  obtain ⟨lb, hb⟩ := toC_df₀ y b
  refine (XSpace.omegaForm_apply (f₀ y)
    (XSpace.toM (f₀ y) (mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) f₀.{u} y a))
    (XSpace.toM (f₀ y) (mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) f₀.{u} y b))).trans ?_
  rw [ha, hb]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

noncomputable def thetaC (c : ℂ) : ℝ :=
  (Real.pi / 2 + 2 * c.im + Complex.arg (2 - (starRingEnd ℂ) c)) / (2 * Real.pi)

noncomputable def theta₀ (y : LSpace.{u}) : ℝ := thetaC (cL y)

lemma contDiffAt_thetaC {c : ℂ} (hc : ‖c‖ = 1) : ContDiffAt ℝ ∞ thetaC c := by
  have hre : (2 - (starRingEnd ℂ) c).re = 2 - c.re := by simp
  have hslit : (2 - (starRingEnd ℂ) c) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    rw [hre]
    have h1 := abs_le.mp ((Complex.abs_re_le_norm c).trans hc.le)
    linarith [h1.2]
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => 2 - (starRingEnd ℂ) z) c :=
    contDiffAt_const.sub Complex.conjCLE.contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => Complex.log (2 - (starRingEnd ℂ) z)) c :=
    ContDiffAt.comp (g := Complex.log) c
      ((Complex.contDiffAt_log hslit).restrict_scalars ℝ) h1
  have h3 : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log (2 - (starRingEnd ℂ) z)).im) c :=
    Complex.imCLM.contDiff.contDiffAt.comp c h2
  have h4 : ContDiffAt ℝ ∞ (fun z : ℂ => z.im) c := Complex.imCLM.contDiff.contDiffAt
  have h5 : ContDiffAt ℝ ∞ (fun z : ℂ => (Real.pi / 2 + 2 * z.im +
      (Complex.log (2 - (starRingEnd ℂ) z)).im) / (2 * Real.pi)) c :=
    ((contDiffAt_const.add (contDiffAt_const.mul h4)).add h3).div_const _
  exact h5.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [thetaC, Complex.log_im])

lemma contMDiff_theta₀ : ContMDiff 𝓘(ℝ, LModel 1) 𝓘(ℝ, ℝ) ∞ theta₀.{u} := by
  intro y
  have h1 : ContDiffAt ℝ ∞ (fun e : EL.{u} => thetaC (cE e)) (y : EL.{u}) :=
    ContDiffAt.comp (g := thetaC) (f := (cE : EL.{u} → ℂ)) (y : EL.{u})
      (contDiffAt_thetaC (norm_cL y)) cE.contDiff.contDiffAt
  exact h1.contMDiffAt.comp y (contMDiff_coe_sphere y)

lemma phase_identity (c : ℂ) (hc : ‖c‖ = 1) (lam : ℝ) :
    ∃ r : ℝ, hC (2 * c) * (2 * (lam * Complex.I * c)) =
      Complex.exp (2 * Real.pi * Complex.I * thetaC c) * (r : ℂ) := by
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc
    exact zero_ne_one hc
  have hcc : c * (starRingEnd ℂ) c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d = 2 - (starRingEnd ℂ) c := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, (n : ℂ) * Complex.exp (Complex.arg d * Complex.I) = d :=
    ⟨‖d‖, Complex.norm_mul_exp_arg_mul_I d⟩
  obtain ⟨e1, he1⟩ : ∃ e1 : ℝ,
      Complex.exp (2 * c) = (e1 : ℂ) * Complex.exp (2 * c.im * Complex.I) := by
    refine ⟨Real.exp (2 * c.re), ?_⟩
    have h2c : (2 * c : ℂ) = ((2 * c.re : ℝ) : ℂ) + 2 * c.im * Complex.I := by
      apply Complex.ext <;> simp
    rw [h2c, Complex.exp_add, Complex.ofReal_exp]
  have hE : Complex.exp (2 * Real.pi * Complex.I * thetaC c) =
      Complex.I * Complex.exp (2 * c.im * Complex.I) *
        Complex.exp (Complex.arg d * Complex.I) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h1 : (2 * Real.pi * Complex.I * thetaC c : ℂ) =
        Real.pi / 2 * Complex.I + 2 * c.im * Complex.I + Complex.arg d * Complex.I := by
      rw [hd]
      unfold thetaC
      push_cast
      field_simp
    have h2 : Complex.exp (Real.pi / 2 * Complex.I) = Complex.I := by
      rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      simp
    rw [h1, Complex.exp_add, Complex.exp_add, h2]
  have hh : hC (2 * c) * (2 * (lam * Complex.I * c)) =
      lam * Complex.I * Complex.exp (2 * c) * d / 2 := by
    have h2 : 2 * c - 1 = c * d := by
      rw [hd, mul_sub, hcc]
      ring
    unfold hC
    rw [h2]
    field_simp
  refine ⟨lam / 2 * e1 * n, ?_⟩
  rw [hh, hE, he1]
  push_cast
  linear_combination
    (lam / 2 * Complex.I * e1 * Complex.exp (2 * c.im * Complex.I)) * hn.symm

lemma Q_form (y : LSpace.{u}) (v : Fin 1 → TangentSpace 𝓘(ℝ, LModel 1) y) :
    ∃ r : ℝ, XSpace.OmegaForm (f₀ y)
        (fun i => mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) f₀.{u} y (v i)) =
      Complex.exp (2 * Real.pi * Complex.I * theta₀ y) * (r : ℂ) := by
  obtain ⟨lam, hlam⟩ := toC_df₀ y (v 0)
  obtain ⟨r, hr⟩ := phase_identity (cL y) (norm_cL y) lam
  refine ⟨r, ?_⟩
  have e : XSpace.OmegaForm (f₀ y)
      (fun i => mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) f₀.{u} y (v i)) =
      hC (toC (f₀ y).val) * toC (XSpace.toM (f₀ y)
        (mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) f₀.{u} y (v 0))) := rfl
  rw [e, hlam, toC_f₀]
  exact hr

noncomputable def vol₀ (y : LSpace.{u}) : TangentSpace 𝓘(ℝ, LModel 1) y [⋀^Fin 1]→L[ℝ] ℝ :=
  Complex.reCLM.compContinuousAlternatingMap
    (Complex.exp (-(2 * Real.pi * Complex.I * theta₀ y)) •
      ((XSpace.OmegaForm (f₀ y)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) f₀.{u} y)))

lemma vol₀_eq (y : LSpace.{u}) (v : Fin 1 → TangentSpace 𝓘(ℝ, LModel 1) y) (r : ℝ)
    (hr : XSpace.OmegaForm (f₀ y)
        (fun i => mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) f₀.{u} y (v i)) =
      Complex.exp (2 * Real.pi * Complex.I * theta₀ y) * (r : ℂ)) : vol₀ y v = r := by
  have e : vol₀ y v = (Complex.exp (-(2 * Real.pi * Complex.I * theta₀ y)) *
      XSpace.OmegaForm (f₀ y)
        (fun i => mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) f₀.{u} y (v i))).re := rfl
  rw [e, hr, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul,
    Complex.ofReal_re]

lemma vol₀_ne_zero (y : LSpace.{u}) : vol₀ y ≠ 0 := by
  intro h
  obtain ⟨e, he⟩ := exists_ne (0 : LModel 1)
  obtain ⟨r, hr⟩ := Q_form y (fun _ => e)
  have hv : vol₀ y (fun _ => e) = r := vol₀_eq y _ r hr
  have hr0 : r = 0 := by
    rw [← hv, h]
    rfl
  rw [hr0, Complex.ofReal_zero, mul_zero] at hr
  have e1 : XSpace.OmegaForm (f₀ y)
      (fun _ : Fin 1 => mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) f₀.{u} y e) =
      hC (toC (f₀ y).val) * toC (XSpace.toM (f₀ y)
        (mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) f₀.{u} y e)) := rfl
  rw [e1] at hr
  rcases mul_eq_zero.mp hr with h0 | h0
  · exact hC_ne_zero (f₀ y).mem.1 (f₀ y).mem.2 h0
  · have h1 := toC.injective (h0.trans (map_zero toC).symm)
    have h2 : mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) f₀.{u} y e =
        mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) f₀.{u} y 0 := by
      rw [map_zero]
      exact h1
    exact he (f₀_immersion y h2)

noncomputable def G₀ :
    GradedLagrangian (d := 1) XSpace.{u} XSpace.cyData LSpace.{u} f₀.{u} where
  smooth := contMDiff_f₀
  injective := f₀_injective
  immersion := f₀_immersion
  isotropic := f₀_isotropic
  lagrangian_rank := fun y =>
    (LinearMap.finrank_range_of_inj (f₀_immersion y)).trans finrank_euclideanSpace_fin
  theta := theta₀
  theta_smooth := contMDiff_theta₀
  vol := vol₀
  vol_ne_zero := vol₀_ne_zero
  phase_eq := fun y v => by
    obtain ⟨r, hr⟩ := Q_form y v
    have hv : vol₀ y v = r := vol₀_eq y v r hr
    rw [hv]
    exact hr

lemma mass_top (g : LSpace.{u} → XSpace.{u}) (hg : Continuous g)
    (hinj : Function.Injective g) : mass (d := 1) XSpace.{u} LSpace.{u} g = ⊤ := by
  have hpq : (lpt 1 (by simp) : LSpace.{u}) ≠ lpt (-1) (by simp) := by
    intro h
    have h1 : (1 : ℂ) = -1 := by
      simpa [cL, lpt] using congrArg (fun y : LSpace.{u} => cL y) h
    norm_num at h1
  obtain ⟨a, ha⟩ : ∃ a : XSpace.{u}, a = g (lpt 1 (by simp)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : XSpace.{u}, b = g (lpt (-1) (by simp)) := ⟨_, rfl⟩
  have hab : a.val ≠ b.val := by
    intro h
    have h1 := XSpace.val_injective h
    rw [ha, hb] at h1
    exact hpq (hinj h1)
  have hδ : 0 < dist b.val a.val := dist_pos.mpr (Ne.symm hab)
  have hφc : Continuous (fun x : XSpace.{u} => dist x.val a.val) :=
    (XSpace.isInducing_val.continuous).dist continuous_const
  have hH : HolderOnWith 1 2 (fun x : XSpace.{u} => dist x.val a.val) (Set.range g) := by
    intro x _ y _
    have h1 : dist (dist x.val a.val) (dist y.val a.val) ≤ dist x y ^ 2 := by
      rw [XSpace.dist_eq, Real.sq_sqrt dist_nonneg, Real.dist_eq]
      exact abs_dist_sub_le x.val y.val a.val
    rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simpa using h1
  have himg : Set.Icc 0 (dist b.val a.val) ⊆
      (fun x : XSpace.{u} => dist x.val a.val) '' Set.range g := by
    have hconn : IsPreconnected ((fun x : XSpace.{u} => dist x.val a.val) '' Set.range g) :=
      ((isConnected_range hg).isPreconnected).image _ hφc.continuousOn
    exact hconn.Icc_subset ⟨a, ha ▸ Set.mem_range_self _, dist_self _⟩
      ⟨b, hb ▸ Set.mem_range_self _, rfl⟩
  have h1 : μH[(1 / 2 : ℝ)] (Set.Icc (0 : ℝ) (dist b.val a.val)) = ⊤ := by
    rcases Measure.hausdorffMeasure_zero_or_top (show (1 / 2 : ℝ) < 1 by norm_num)
      (Set.Icc (0 : ℝ) (dist b.val a.val)) with h | h
    · rw [hausdorffMeasure_real, Real.volume_Icc, ENNReal.ofReal_eq_zero] at h
      linarith
    · exact h
  have h2 := hH.hausdorffMeasure_image_le (show (0 : ℝ≥0) < 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have e2 : ((2 : ℝ≥0) : ℝ) * (1 / 2) = 1 := by norm_num
  rw [e2, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h2
  have h3 : μH[(1 : ℝ)] (Set.range g) = ⊤ :=
    top_le_iff.mp (h1.symm.le.trans ((measure_mono himg).trans h2))
  unfold mass
  simpa using h3

lemma theta₀_bounds (y : LSpace.{u}) : theta₀ y ∈ Set.Icc (-1 : ℝ) (3 / 2) := by
  have hpi := Real.pi_gt_three
  have him := abs_le.mp ((Complex.abs_im_le_norm (cL y)).trans (norm_cL y).le)
  have h1 := Complex.neg_pi_lt_arg (2 - (starRingEnd ℂ) (cL y))
  have h2 := Complex.arg_le_pi (2 - (starRingEnd ℂ) (cL y))
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  unfold theta₀ thetaC
  constructor
  · rw [le_div_iff₀ h2pi]
    linarith [him.1]
  · rw [div_le_iff₀ h2pi]
    linarith [him.2]

lemma stable_G₀ :
    IsThomasYauStable (d := 1) (X := XSpace.{u}) (CY := XSpace.cyData) (L := LSpace.{u}) G₀ := by
  refine ⟨-1, 3 / 2, ?_, fun y => theta₀_bounds y, ?_⟩
  · linarith [Real.pi_gt_three]
  · intro g Gg _ _
    rw [mass_top g Gg.smooth.continuous Gg.injective]
    exact le_top

def oneT (t : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)

noncomputable def ellE (t : ℝ) : EL.{u} := cE.symm (Complex.exp (t * Complex.I))

lemma ellE_mem (t : ℝ) : ellE.{u} t ∈ Metric.sphere (0 : EL.{u}) 1 := by
  simp [ellE, Complex.norm_exp_ofReal_mul_I]

noncomputable def ell (t : ℝ) : LSpace.{u} := ⟨ellE t, ellE_mem t⟩

lemma hasDerivAt_ellE (t : ℝ) :
    HasDerivAt ellE.{u} (cE.symm (Complex.exp (t * Complex.I) * Complex.I)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
  have h2 : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
      (Complex.exp (t * Complex.I) * Complex.I) t :=
    HasDerivAt.comp t (Complex.hasDerivAt_exp _) h1
  exact cE.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t h2

lemma contMDiff_ell : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, LModel 1) ∞ ell.{u} := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EL.{u}) ∞ ellE.{u} := by
    rw [contMDiff_iff_contDiff]
    exact cE.symm.contDiff.comp
      (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff).mul contDiff_const))
  exact h.codRestrict_sphere ellE_mem

lemma mdiff_ell (t : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, LModel 1) ell.{u} t :=
  (contMDiff_ell t).mdifferentiableAt (by simp)

lemma ell_deriv_ne (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, LModel 1) ell.{u} t (oneT t) ≠ 0 := by
  intro h0
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EL.{u}) (((↑) : LSpace.{u} → EL.{u}) ∘ ell) t =
      (mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, EL.{u}) ((↑) : LSpace.{u} → EL.{u}) (ell t)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, LModel 1) ell.{u} t) :=
    mfderiv_comp t (mdiff_coe (ell t)) (mdiff_ell t)
  have h2 : (((↑) : LSpace.{u} → EL.{u}) ∘ ell) = ellE := rfl
  rw [h2, mfderiv_eq_fderiv] at h1
  have h3 : fderiv ℝ ellE.{u} t (oneT t) =
      mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, EL.{u}) ((↑) : LSpace.{u} → EL.{u}) (ell t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, LModel 1) ell.{u} t (oneT t)) := by
    rw [h1]
    rfl
  rw [h0, map_zero] at h3
  have h4 : fderiv ℝ ellE.{u} t (1 : ℝ) =
      cE.symm (Complex.exp (t * Complex.I) * Complex.I) := (hasDerivAt_ellE t).deriv
  have h5 : cE.symm (Complex.exp (t * Complex.I) * Complex.I) = 0 := h4.symm.trans h3
  have h6 := cE.symm.injective (h5.trans (map_zero cE.symm).symm)
  exact mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero h6

lemma special_false (g : LSpace.{u} → XSpace.{u})
    (Gg : GradedLagrangian (d := 1) XSpace.{u} XSpace.cyData LSpace.{u} g)
    (hSL : IsSpecialLagrangian (d := 1) XSpace.{u} XSpace.cyData LSpace.{u} Gg) : False := by
  have hθ : ∀ y, Gg.theta y = Gg.theta (ell 0) := fun y =>
    IsLocallyConstant.apply_eq_of_preconnectedSpace hSL y (ell 0)
  have hg : ∀ y, MDifferentiableAt 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) g y := fun y =>
    (Gg.smooth y).mdifferentiableAt (by simp)
  have hσ : ∀ t : ℝ, HasDerivAt (fun s => (g (ell.{u} s)).val)
      (XSpace.toM (g (ell t)) (mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) g (ell t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, LModel 1) ell.{u} t (oneT t)))) t := by
    intro t
    have hgl : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 1) (g ∘ ell) t :=
      (hg (ell t)).comp t (mdiff_ell t)
    have hv : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 1) (XSpace.val ∘ (g ∘ ell)) t :=
      ((XSpace.contMDiff_val (g (ell t))).mdifferentiableAt (by simp)).comp t hgl
    have hd : DifferentiableAt ℝ (XSpace.val ∘ (g ∘ ell)) t :=
      mdifferentiableAt_iff_differentiableAt.mp hv
    have e0 : deriv (XSpace.val ∘ (g ∘ ell)) t =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 1) (XSpace.val ∘ (g ∘ ell)) t (oneT t) := by
      rw [mfderiv_eq_fderiv]
      rfl
    have e : deriv (XSpace.val ∘ (g ∘ ell)) t =
        XSpace.toM (g (ell t)) (mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) g (ell t)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, LModel 1) ell.{u} t (oneT t))) := by
      rw [e0, XSpace.mfderiv_val_comp (g ∘ ell) t hgl (oneT t),
        mfderiv_comp t (hg (ell t)) (mdiff_ell t)]
      rfl
    rw [← e]
    exact hd.hasDerivAt
  have hΓ : ∀ t : ℝ, HasDerivAt (fun s => WC (toC (g (ell.{u} s)).val))
      (hC (toC (g (ell t)).val) * toC (XSpace.toM (g (ell t))
        (mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) g (ell t)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, LModel 1) ell.{u} t (oneT t))))) t := by
    intro t
    have h1 : HasDerivAt (fun s => toC (g (ell.{u} s)).val)
        (toC (XSpace.toM (g (ell t)) (mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) g (ell t)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, LModel 1) ell.{u} t (oneT t))))) t :=
      toC.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t (hσ t)
    exact HasDerivAt.comp t (hasDerivAt_WC (g (ell t)).mem.1) h1
  have hph : ∀ t : ℝ, ∃ r : ℝ, hC (toC (g (ell.{u} t)).val) * toC (XSpace.toM (g (ell t))
        (mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) g (ell t)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, LModel 1) ell.{u} t (oneT t)))) =
      Complex.exp (2 * Real.pi * Complex.I * Gg.theta (ell 0)) * (r : ℂ) := by
    intro t
    refine ⟨Gg.vol (ell t)
      (fun _ => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, LModel 1) ell.{u} t (oneT t)), ?_⟩
    have h := Gg.phase_eq (ell t)
      (fun _ => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, LModel 1) ell.{u} t (oneT t))
    rw [hθ (ell t)] at h
    exact h
  have hφ : ∀ t : ℝ, HasDerivAt (fun s => Complex.reCLM
        (Complex.exp (-(2 * Real.pi * Complex.I * Gg.theta (ell 0))) *
          WC (toC (g (ell.{u} s)).val)))
      (Complex.reCLM (Complex.exp (-(2 * Real.pi * Complex.I * Gg.theta (ell 0))) *
        (hC (toC (g (ell t)).val) * toC (XSpace.toM (g (ell t))
          (mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) g (ell t)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, LModel 1) ell.{u} t (oneT t))))))) t :=
    fun t => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hΓ t).const_mul _)
  have hper : ell.{u} (2 * Real.pi) = ell 0 := by
    apply Subtype.ext
    change cE.symm (Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) =
      cE.symm (Complex.exp (((0 : ℝ) : ℂ) * Complex.I))
    congr 1
    push_cast
    rw [Complex.exp_two_pi_mul_I]
    simp
  obtain ⟨t, _, ht⟩ := exists_deriv_eq_zero
    (f := fun s => Complex.reCLM
        (Complex.exp (-(2 * Real.pi * Complex.I * Gg.theta (ell 0))) *
          WC (toC (g (ell.{u} s)).val)))
    (show (0 : ℝ) < 2 * Real.pi by positivity)
    (continuous_iff_continuousAt.mpr fun s => (hφ s).continuousAt).continuousOn
    (by simp only [hper])
  rw [(hφ t).deriv] at ht
  obtain ⟨r, hr⟩ := hph t
  rw [hr, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul] at ht
  have hr0 : r = 0 := by simpa using ht
  rw [hr0, Complex.ofReal_zero, mul_zero] at hr
  rcases mul_eq_zero.mp hr with h0 | h0
  · exact hC_ne_zero (g (ell t)).mem.1 (g (ell t)).mem.2 h0
  · have h1 := toC.injective (h0.trans (map_zero toC).symm)
    have h2 : mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) g (ell t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, LModel 1) ell.{u} t (oneT t)) =
        mfderiv 𝓘(ℝ, LModel 1) 𝓘(ℝ, Model 1) g (ell t) 0 := by
      rw [map_zero]
      exact h1
    exact ell_deriv_ne t (Gg.immersion (ell t) h2)

end OMA.P_wpc_thomas_yau_conjecture

theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_thomas_yau_conjecture.main) := by
  intro hmain
  obtain ⟨F, g, _, _, _, Gg, hSL⟩ :=
    hmain 1 le_rfl
      OMA.P_wpc_thomas_yau_conjecture.XSpace
      OMA.P_wpc_thomas_yau_conjecture.XSpace.cyData
      OMA.P_wpc_thomas_yau_conjecture.LSpace
      OMA.P_wpc_thomas_yau_conjecture.f₀
      OMA.P_wpc_thomas_yau_conjecture.G₀
      OMA.P_wpc_thomas_yau_conjecture.stable_G₀
  exact OMA.P_wpc_thomas_yau_conjecture.special_false g Gg hSL
