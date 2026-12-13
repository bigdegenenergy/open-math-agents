import OMAStatements.S_mo_234389

open OMA.S_mo_234389
open scoped ContDiff Manifold Topology
open Filter

namespace OMA.P_mo_234389

section Algebra

variable {P₀ P₁ U₀ U₁ : Type*}
variable [AddCommGroup P₀] [Module ℝ P₀] [AddCommGroup P₁] [Module ℝ P₁]
variable [AddCommGroup U₀] [Module ℝ U₀] [AddCommGroup U₁] [Module ℝ U₁]

lemma hasDeformationExactSequence_of_inj (d : P₀ →ₗ[ℝ] P₁) (D : U₀ →ₗ[ℝ] U₁)
    (a : P₀ →ₗ[ℝ] U₀) (b : P₁ →ₗ[ℝ] U₁)
    (hcomm : D.comp a = b.comp d) (hd_inj : Function.Injective d) :
    HasDeformationExactSequence d D a b := by
  refine ⟨hcomm, ?_⟩
  let total := D.comp (LinearMap.fst ℝ U₀ P₁) - b.comp (LinearMap.snd ℝ U₀ P₁)
  let cycles := LinearMap.ker total
  let boundaries := (LinearMap.range (a.prod d)).comap cycles.subtype
  let defCurve := P₁ ⧸ LinearMap.range d
  let defMap := cycles ⧸ boundaries
  let obsFixed := U₁ ⧸ LinearMap.range D
  let obsMap := U₁ ⧸ LinearMap.range total
  have hcomm_apply : ∀ v : P₀, D (a v) = b (d v) := fun v =>
    LinearMap.congr_fun hcomm v
  let i₀ : LinearMap.ker D →ₗ[ℝ] cycles :=
    { toFun := fun s => ⟨(s.val, 0), by
        change total (s.val, 0) = 0
        simp [total, LinearMap.mem_ker.mp s.2]⟩
      map_add' := fun s₁ s₂ => by ext <;> simp
      map_smul' := fun r s => by ext <;> simp }
  let includeFixed : LinearMap.ker D →ₗ[ℝ] defMap := boundaries.mkQ.comp i₀
  let f₀ : cycles →ₗ[ℝ] defCurve :=
    (LinearMap.range d).mkQ.comp ((LinearMap.snd ℝ U₀ P₁).comp cycles.subtype)
  have hf₀_ker : boundaries ≤ LinearMap.ker f₀ := by
    rintro z hz
    rcases hz with ⟨v, hv⟩
    change (LinearMap.range d).mkQ z.val.2 = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨v, congrArg Prod.snd hv⟩
  let forgetMap : defMap →ₗ[ℝ] defCurve := boundaries.liftQ f₀ hf₀_ker
  let c₀ : P₁ →ₗ[ℝ] obsFixed := (LinearMap.range D).mkQ.comp b
  have hc₀_ker : LinearMap.range d ≤ LinearMap.ker c₀ := by
    rintro η ⟨v, rfl⟩
    change (LinearMap.range D).mkQ (b (d v)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← hcomm_apply v]
    exact ⟨a v, rfl⟩
  let connect : defCurve →ₗ[ℝ] obsFixed := (LinearMap.range d).liftQ c₀ hc₀_ker
  let q₀ : U₁ →ₗ[ℝ] obsMap := (LinearMap.range total).mkQ
  have hq₀_ker : LinearMap.range D ≤ LinearMap.ker q₀ := by
    rintro ξ ⟨s, rfl⟩
    change (LinearMap.range total).mkQ (D s) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨(s, 0), ?_⟩
    simp [total]
  let quotientObstructions : obsFixed →ₗ[ℝ] obsMap :=
    (LinearMap.range D).liftQ q₀ hq₀_ker
  refine ⟨includeFixed, forgetMap, connect, quotientObstructions, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    exact ⟨i₀ s, rfl, rfl⟩
  · intro z
    rfl
  · intro η
    rfl
  · intro ξ
    rfl
  · rw [injective_iff_map_eq_zero]
    intro s hs
    change boundaries.mkQ (i₀ s) = 0 at hs
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hs
    rcases hs with ⟨v, hv⟩
    have hv1 : a v = s.val := congrArg Prod.fst hv
    have hv2 : d v = 0 := congrArg Prod.snd hv
    have hv0 : v = 0 := hd_inj (hv2.trans (map_zero d).symm)
    ext
    rw [← hv1, hv0, map_zero]
    rfl
  · intro y
    constructor
    · intro hy
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      change (LinearMap.range d).mkQ z.val.2 = 0 at hy
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
      rcases hy with ⟨v, hv⟩
      have hz_tot : D z.val.1 - b z.val.2 = 0 := by
        simpa only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.snd_apply] using LinearMap.mem_ker.mp z.2
      have hs_ker : z.val.1 - a v ∈ LinearMap.ker D := by
        rw [LinearMap.mem_ker, map_sub, hcomm_apply v, hv, sub_eq_zero.mpr (sub_eq_zero.mp hz_tot)]
      refine ⟨⟨z.val.1 - a v, hs_ker⟩, ?_⟩
      change boundaries.mkQ (i₀ ⟨z.val.1 - a v, hs_ker⟩) = boundaries.mkQ z
      rw [eq_comm, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine ⟨v, ?_⟩
      ext
      · simp [i₀]
      · simp [i₀, hv]
    · rintro ⟨s, rfl⟩
      change (LinearMap.range d).mkQ (0 : P₁) = 0
      simp
  · intro w
    constructor
    · intro hw
      obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      change (LinearMap.range D).mkQ (b η) = 0 at hw
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hw
      rcases hw with ⟨s, hs⟩
      have hz_ker : (s, η) ∈ cycles := by
        change total (s, η) = 0
        simp [total, hs]
      refine ⟨boundaries.mkQ ⟨(s, η), hz_ker⟩, ?_⟩
      rfl
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      change (LinearMap.range D).mkQ (b z.val.2) = 0
      have hz_tot : D z.val.1 - b z.val.2 = 0 := by
        simpa only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.snd_apply] using LinearMap.mem_ker.mp z.2
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨z.val.1, sub_eq_zero.mp hz_tot⟩
  · intro q
    constructor
    · intro hq
      obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change (LinearMap.range total).mkQ ξ = 0 at hq
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
      rcases hq with ⟨⟨s, η⟩, hξ⟩
      refine ⟨(LinearMap.range d).mkQ (-η), ?_⟩
      change (LinearMap.range D).mkQ (b (-η)) = (LinearMap.range D).mkQ ξ
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine ⟨-s, ?_⟩
      have htot : D s - b η = ξ := by simpa [total] using hξ
      rw [← htot, map_neg, map_neg]
      abel
    · rintro ⟨w, rfl⟩
      obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      change (LinearMap.range total).mkQ (b η) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨(0, -η), ?_⟩
      simp [total]
  · intro m
    obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    exact ⟨(LinearMap.range D).mkQ ξ, rfl⟩

end Algebra

section Charts

lemma timesI_apply (z : ℂ) : timesI z = Complex.I * z := by
  apply Complex.ext <;> simp [timesI, Complex.ext_iff] <;> ring

lemma chartChange_contDiffAt {𝕜 V M : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(𝕜, V) ∞ M]
    {a b x : M} (ha : x ∈ (chartAt V a).source) (hb : x ∈ (chartAt V b).source) :
    ContDiffAt 𝕜 ∞ (chartAt V b ∘ (chartAt V a).symm) (chartAt V a x) := by
  let φ := (𝓘(𝕜, V)).extendCoordChange (chartAt V a) (chartAt V b)
  have hφ : ContDiffOn 𝕜 ∞ φ φ.source :=
    ModelWithCorners.contDiffOn_extendCoordChange
      (IsManifold.chart_mem_maximalAtlas a) (IsManifold.chart_mem_maximalAtlas b)
  have hopen : IsOpen φ.source := by
    rw [ModelWithCorners.extendCoordChange_source, ModelWithCorners.image_eq]
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Set.preimage_id_eq, Set.range_id, Set.inter_univ, id_eq]
    exact ((chartAt V a).symm ≫ₕ chartAt V b).open_source
  have hxφ : chartAt V a x ∈ φ.source := by
    rw [ModelWithCorners.extendCoordChange_source, ModelWithCorners.image_eq]
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Set.preimage_id_eq, Set.range_id, Set.inter_univ, id_eq]
    refine ⟨(chartAt V a).map_source ha, ?_⟩
    simp only [Set.mem_preimage, OpenPartialHomeomorph.symm_symm]
    rw [(chartAt V a).left_inv ha]
    exact hb
  exact (hφ _ hxφ).contDiffAt (hopen.mem_nhds hxφ)

lemma chartChange_contDiffAt_real {𝕜 V M : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(𝕜, V) ∞ M]
    {a b x : M} (ha : x ∈ (chartAt V a).source) (hb : x ∈ (chartAt V b).source) :
    ContDiffAt ℝ ∞ (chartAt V b ∘ (chartAt V a).symm) (chartAt V a x) :=
  (chartChange_contDiffAt (𝕜 := 𝕜) ha hb).restrict_scalars ℝ

lemma chart_target_mem_nhds {V M : Type*}
    [TopologicalSpace V] [TopologicalSpace M] [ChartedSpace V M]
    {a x : M} (ha : x ∈ (chartAt V a).source) :
    (chartAt V a).target ∈ 𝓝 (chartAt V a x) :=
  (chartAt V a).open_target.mem_nhds ((chartAt V a).map_source ha)

lemma chart_symm_mem_source_eventually {V M : Type*}
    [TopologicalSpace V] [TopologicalSpace M] [ChartedSpace V M]
    {a b x : M} (ha : x ∈ (chartAt V a).source) (hb : x ∈ (chartAt V b).source) :
    ∀ᶠ ζ in 𝓝 (chartAt V a x), (chartAt V a).symm ζ ∈ (chartAt V b).source := by
  have hcont : ContinuousAt (chartAt V a).symm (chartAt V a x) :=
    (chartAt V a).continuousOn_symm.continuousAt (chart_target_mem_nhds ha)
  have hmem : (chartAt V a).symm (chartAt V a x) ∈ (chartAt V b).source := by
    simpa [(chartAt V a).left_inv ha] using hb
  exact hcont.preimage_mem_nhds ((chartAt V b).open_source.mem_nhds hmem)

lemma chart_right_inv_eventually {V M : Type*}
    [TopologicalSpace V] [TopologicalSpace M] [ChartedSpace V M]
    {a x : M} (ha : x ∈ (chartAt V a).source) :
    ∀ᶠ ζ in 𝓝 (chartAt V a x), chartAt V a ((chartAt V a).symm ζ) = ζ := by
  filter_upwards [chart_target_mem_nhds ha] with ζ hζ
  exact (chartAt V a).right_inv hζ

lemma coordinateChange_self {V M : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [ChartedSpace V M]
    {a x : M} (ha : x ∈ (chartAt V a).source) :
    coordinateChange a a x = ContinuousLinearMap.id ℝ V := by
  have heq : (chartAt V a ∘ (chartAt V a).symm) =ᶠ[𝓝 (chartAt V a x)] id :=
    chart_right_inv_eventually ha
  rw [coordinateChange, heq.fderiv_eq, fderiv_id]

lemma coordinateChange_comp {𝕜 V M : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(𝕜, V) ∞ M]
    {a b c x : M}
    (ha : x ∈ (chartAt V a).source) (hb : x ∈ (chartAt V b).source)
    (hc : x ∈ (chartAt V c).source) :
    (coordinateChange (V := V) b c x).comp (coordinateChange (V := V) a b x) =
      coordinateChange (V := V) a c x := by
  have h1 : ContDiffAt ℝ ∞ (chartAt V b ∘ (chartAt V a).symm) (chartAt V a x) :=
    chartChange_contDiffAt_real (𝕜 := 𝕜) ha hb
  have h2 : ContDiffAt ℝ ∞ (chartAt V c ∘ (chartAt V b).symm) (chartAt V b x) :=
    chartChange_contDiffAt_real (𝕜 := 𝕜) hb hc
  have hd1 : DifferentiableAt ℝ (chartAt V b ∘ (chartAt V a).symm) (chartAt V a x) :=
    h1.differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (chartAt V c ∘ (chartAt V b).symm) (chartAt V b x) :=
    h2.differentiableAt (by simp)
  have hfx : (chartAt V b ∘ (chartAt V a).symm) (chartAt V a x) = chartAt V b x := by
    simp [(chartAt V a).left_inv ha]
  have heq :
      (chartAt V c ∘ (chartAt V a).symm) =ᶠ[𝓝 (chartAt V a x)]
        (chartAt V c ∘ (chartAt V b).symm) ∘ (chartAt V b ∘ (chartAt V a).symm) := by
    filter_upwards [chart_symm_mem_source_eventually ha hb] with ζ hζ
    simp only [Function.comp_apply]
    rw [(chartAt V b).left_inv hζ]
  have hd2' : DifferentiableAt ℝ (chartAt V c ∘ (chartAt V b).symm)
      ((chartAt V b ∘ (chartAt V a).symm) (chartAt V a x)) := by
    rw [hfx]
    exact hd2
  have hchain : HasFDerivAt
      ((chartAt V c ∘ (chartAt V b).symm) ∘ (chartAt V b ∘ (chartAt V a).symm))
      ((fderiv ℝ (chartAt V c ∘ (chartAt V b).symm)
          ((chartAt V b ∘ (chartAt V a).symm) (chartAt V a x))).comp
        (fderiv ℝ (chartAt V b ∘ (chartAt V a).symm) (chartAt V a x)))
      (chartAt V a x) :=
    hd2'.hasFDerivAt.comp (chartAt V a x) hd1.hasFDerivAt
  simp only [coordinateChange]
  rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) heq, hchain.fderiv, hfx]

lemma coordinateChange_comp_inv {𝕜 V M : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(𝕜, V) ∞ M]
    {a b x : M}
    (ha : x ∈ (chartAt V a).source) (hb : x ∈ (chartAt V b).source) :
    (coordinateChange b a x).comp (coordinateChange a b x) = ContinuousLinearMap.id ℝ V := by
  rw [coordinateChange_comp (𝕜 := 𝕜) ha hb ha, coordinateChange_self ha]

lemma coordinateChange_complex_mul {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ, ℂ) ∞ S]
    {a b x : S} (ha : x ∈ (chartAt ℂ a).source) (hb : x ∈ (chartAt ℂ b).source) (v : ℂ) :
    coordinateChange a b x (Complex.I * v) = Complex.I * coordinateChange a b x v := by
  have hc : ContDiffAt ℂ ∞ (chartAt ℂ b ∘ (chartAt ℂ a).symm) (chartAt ℂ a x) :=
    chartChange_contDiffAt ha hb
  have hd : DifferentiableAt ℂ (chartAt ℂ b ∘ (chartAt ℂ a).symm) (chartAt ℂ a x) :=
    hc.differentiableAt (by simp)
  rw [coordinateChange, hd.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [← smul_eq_mul, map_smul, smul_eq_mul]

lemma one_le_infty : (1 : ℕ∞ω) ≤ ∞ := by
  exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)

lemma one_add_one_le_infty : (1 : ℕ∞ω) + 1 ≤ ∞ := by
  rw [← WithTop.coe_one, ← WithTop.coe_add]
  exact WithTop.coe_le_coe.mpr le_top

lemma two_le_infty : (2 : ℕ∞ω) ≤ ∞ := by
  rw [← one_add_one_eq_two]
  exact one_add_one_le_infty

lemma minSmoothness_two_le_infty : minSmoothness ℝ 2 ≤ ∞ := by
  simpa [minSmoothness] using two_le_infty

lemma chartChange_sndDeriv_complex {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ, ℂ) ∞ S]
    {a b x : S} (ha : x ∈ (chartAt ℂ a).source) (hb : x ∈ (chartAt ℂ b).source)
    (h v : ℂ) :
    fderiv ℝ (fderiv ℝ (chartAt ℂ b ∘ (chartAt ℂ a).symm)) (chartAt ℂ a x) (Complex.I * h) v =
      Complex.I * fderiv ℝ (fderiv ℝ (chartAt ℂ b ∘ (chartAt ℂ a).symm)) (chartAt ℂ a x) h v := by
  let Φ := chartAt ℂ b ∘ (chartAt ℂ a).symm
  let z := chartAt ℂ a x
  have hΦ : ContDiffAt ℂ ∞ Φ z := chartChange_contDiffAt ha hb
  have hΦR : ContDiffAt ℝ ∞ Φ z := hΦ.restrict_scalars ℝ
  have hsymm : IsSymmSndFDerivAt ℝ Φ z := hΦR.isSymmSndFDerivAt minSmoothness_two_le_infty
  have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ Φ) z :=
    (hΦR.fderiv_right one_add_one_le_infty).differentiableAt (by simp)
  have hev_lin : ∀ w : ℂ, ∀ᶠ ζ in 𝓝 z, fderiv ℝ Φ ζ (Complex.I * w) = Complex.I * fderiv ℝ Φ ζ w := by
    intro w
    have hdiff : ∀ᶠ ζ in 𝓝 z, DifferentiableAt ℂ Φ ζ :=
      ((hΦ.of_le one_le_infty).eventually (by simp)).mono fun ζ hζ =>
        hζ.differentiableAt (by simp)
    filter_upwards [hdiff] with ζ hζ
    rw [hζ.fderiv_restrictScalars ℝ]
    simp only [ContinuousLinearMap.coe_restrictScalars']
    rw [← smul_eq_mul, map_smul, smul_eq_mul]
  have step1 : ∀ w : ℂ, fderiv ℝ (fderiv ℝ Φ) z v (Complex.I * w) =
      Complex.I * fderiv ℝ (fderiv ℝ Φ) z v w := by
    intro w
    have hL : HasFDerivAt (fun ζ => fderiv ℝ Φ ζ (Complex.I * w))
        ((ContinuousLinearMap.apply ℝ ℂ (Complex.I * w)).comp (fderiv ℝ (fderiv ℝ Φ) z)) z :=
      (ContinuousLinearMap.apply ℝ ℂ (Complex.I * w)).hasFDerivAt.comp z hd_fderiv.hasFDerivAt
    have hR : HasFDerivAt (fun ζ => Complex.I * fderiv ℝ Φ ζ w)
        ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp
          ((ContinuousLinearMap.apply ℝ ℂ w).comp (fderiv ℝ (fderiv ℝ Φ) z))) z :=
      (ContinuousLinearMap.mul ℝ ℂ Complex.I).hasFDerivAt.comp z
        ((ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp z hd_fderiv.hasFDerivAt)
    have hEq : fderiv ℝ (fun ζ => fderiv ℝ Φ ζ (Complex.I * w)) z =
        fderiv ℝ (fun ζ => Complex.I * fderiv ℝ Φ ζ w) z :=
      Filter.EventuallyEq.fderiv_eq (hev_lin w)
    rw [hL.fderiv, hR.fderiv] at hEq
    exact LinearMap.congr_fun (ContinuousLinearMap.coe_inj.mpr hEq) v
  rw [hsymm (Complex.I * h) v, step1 h, ← hsymm v h]

end Charts

section SectionsAndOperators

variable {S X E : Type*}
variable [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ, ℂ) ∞ S]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

lemma contDiffAt_eventually_two {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} {x : F} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y :=
  (hf.of_le two_le_infty).eventually (by simp)

lemma contDiffAt_two_differentiableAt {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} {x : F} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ f x :=
  hf.differentiableAt (by simp)

lemma contDiffAt_two_differentiableAt_fderiv {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} {x : F} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fderiv ℝ f) x :=
  (hf.fderiv_right (le_of_eq one_add_one_eq_two : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by simp)

lemma chart_symm_continuousAt {V M : Type*}
    [TopologicalSpace V] [TopologicalSpace M] [ChartedSpace V M]
    {c x : M} (hx : x ∈ (chartAt V c).source) :
    ContinuousAt (chartAt V c).symm (chartAt V c x) :=
  (chartAt V c).continuousOn_symm.continuousAt (chart_target_mem_nhds hx)

lemma localSection_tangent_eq (v : S → ℂ) {c x : S}
    (hc : x ∈ (chartAt ℂ c).source) :
    ∀ᶠ ζ in 𝓝 (chartAt ℂ c x),
      localSection tangentCoordinates x v ((chartAt ℂ x ∘ (chartAt ℂ c).symm) ζ) =
        fderiv ℝ (chartAt ℂ x ∘ (chartAt ℂ c).symm) ζ (localSection tangentCoordinates c v ζ) := by
  have hmem_x : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  filter_upwards [chart_target_mem_nhds hc,
    chart_symm_mem_source_eventually hc hc,
    chart_symm_mem_source_eventually hc hmem_x] with ζ hζt hζc hζx
  let y := (chartAt ℂ c).symm ζ
  have hyy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have hζ_eq : ζ = chartAt ℂ c y := ((chartAt ℂ c).right_inv hζt).symm
  simp only [localSection, Function.comp_apply, tangentCoordinates]
  rw [(chartAt ℂ x).left_inv hζx, hζ_eq, (chartAt ℂ c).left_inv hζc]
  change coordinateChange y x y (v y) =
    coordinateChange c x y (coordinateChange y c y (v y))
  rw [← ContinuousLinearMap.comp_apply, coordinateChange_comp (𝕜 := ℂ) hyy hζc hζx]

lemma localSection_pullback_eq (u : S → X) (hu_cont : Continuous u) (s : S → E) {c x : S}
    (hc : x ∈ (chartAt ℂ c).source) (huc : u x ∈ (chartAt E (u c)).source) :
    ∀ᶠ ζ in 𝓝 (chartAt ℂ c x),
      localSection (pullbackCoordinates u) x s ((chartAt ℂ x ∘ (chartAt ℂ c).symm) ζ) =
        fderiv ℝ (chartAt E (u x) ∘ (chartAt E (u c)).symm)
          ((chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) ζ)
          (localSection (pullbackCoordinates u) c s ζ) := by
  have hmem_x : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have hmem_ux : u x ∈ (chartAt E (u x)).source := mem_chart_source E (u x)
  have hcont_u : ContinuousAt (u ∘ (chartAt ℂ c).symm) (chartAt ℂ c x) :=
    hu_cont.continuousAt.comp (chart_symm_continuousAt hc)
  have hu_eq : (u ∘ (chartAt ℂ c).symm) (chartAt ℂ c x) = u x := by
    simp [(chartAt ℂ c).left_inv hc]
  have hmem_uc' : u ((chartAt ℂ c).symm (chartAt ℂ c x)) ∈ (chartAt E (u c)).source := by
    rw [(chartAt ℂ c).left_inv hc]
    exact huc
  have hev_uc : ∀ᶠ ζ in 𝓝 (chartAt ℂ c x), u ((chartAt ℂ c).symm ζ) ∈ (chartAt E (u c)).source :=
    hcont_u.preimage_mem_nhds ((chartAt E (u c)).open_source.mem_nhds hmem_uc')
  have hmem_ux' : u ((chartAt ℂ c).symm (chartAt ℂ c x)) ∈ (chartAt E (u x)).source := by
    rw [(chartAt ℂ c).left_inv hc]
    exact hmem_ux
  have hev_ux : ∀ᶠ ζ in 𝓝 (chartAt ℂ c x), u ((chartAt ℂ c).symm ζ) ∈ (chartAt E (u x)).source :=
    hcont_u.preimage_mem_nhds ((chartAt E (u x)).open_source.mem_nhds hmem_ux')
  filter_upwards [chart_target_mem_nhds hc, chart_symm_mem_source_eventually hc hmem_x,
    hev_uc, hev_ux] with ζ hζt hζx hζuc hζux
  let y := (chartAt ℂ c).symm ζ
  have huy : u y ∈ (chartAt E (u y)).source := mem_chart_source E (u y)
  simp only [localSection, Function.comp_apply, pullbackCoordinates]
  rw [(chartAt ℂ x).left_inv hζx]
  change coordinateChange (u y) (u x) (u y) (s y) =
    coordinateChange (u c) (u x) (u y) (coordinateChange (u y) (u c) (u y) (s y))
  rw [← ContinuousLinearMap.comp_apply, coordinateChange_comp (𝕜 := ℝ) huy hζuc hζux]

lemma targetComplexCoordinates_eq (J : X → E →L[ℝ] E) {a b : X} {y₀ : E}
    (hy₀ : y₀ ∈ (chartAt E b).target) (hba : (chartAt E b).symm y₀ ∈ (chartAt E a).source) :
    ∀ᶠ y in 𝓝 y₀,
      (targetComplexCoordinates J a ((chartAt E a ∘ (chartAt E b).symm) y)).comp
          (fderiv ℝ (chartAt E a ∘ (chartAt E b).symm) y) =
        (fderiv ℝ (chartAt E a ∘ (chartAt E b).symm) y).comp
          (targetComplexCoordinates J b y) := by
  have hcont : ContinuousAt (chartAt E b).symm y₀ :=
    (chartAt E b).continuousOn_symm.continuousAt ((chartAt E b).open_target.mem_nhds hy₀)
  have hev_a : ∀ᶠ y in 𝓝 y₀, (chartAt E b).symm y ∈ (chartAt E a).source :=
    hcont.preimage_mem_nhds ((chartAt E a).open_source.mem_nhds hba)
  filter_upwards [(chartAt E b).open_target.mem_nhds hy₀, hev_a] with y hyb hya
  let q := (chartAt E b).symm y
  have hqb : q ∈ (chartAt E b).source := (chartAt E b).map_target hyb
  have hqq : q ∈ (chartAt E q).source := mem_chart_source E q
  have hy_eq : y = chartAt E b q := ((chartAt E b).right_inv hyb).symm
  ext v
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, targetComplexCoordinates]
  rw [(chartAt E a).left_inv hya, hy_eq, (chartAt E b).left_inv hqb]
  change coordinateChange q a q (J q (coordinateChange a q q (coordinateChange b a q v))) =
    coordinateChange b a q (coordinateChange q b q (J q (coordinateChange b q q v)))
  rw [← ContinuousLinearMap.comp_apply (coordinateChange a q q) (coordinateChange b a q),
    coordinateChange_comp (𝕜 := ℝ) hqb hya hqq,
    ← ContinuousLinearMap.comp_apply (coordinateChange b a q) (coordinateChange q b q),
    coordinateChange_comp (𝕜 := ℝ) hqq hqb hya]

lemma targetComplexCoordinates_sq (J : X → E →L[ℝ] E)
    (hJ1 : ∀ x v, J x (J x v) = -v) {b : X} {y : E} (hy : y ∈ (chartAt E b).target) (v : E) :
    targetComplexCoordinates J b y (targetComplexCoordinates J b y v) = -v := by
  let q := (chartAt E b).symm y
  have hqb : q ∈ (chartAt E b).source := (chartAt E b).map_target hy
  have hqq : q ∈ (chartAt E q).source := mem_chart_source E q
  simp only [targetComplexCoordinates, ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.comp_apply (coordinateChange b q q) (coordinateChange q b q),
    coordinateChange_comp_inv (𝕜 := ℝ) hqq hqb, ContinuousLinearMap.id_apply, hJ1 q]
  change coordinateChange q b q (-coordinateChange b q q v) = -v
  rw [map_neg, ← ContinuousLinearMap.comp_apply (coordinateChange q b q) (coordinateChange b q q),
    coordinateChange_comp_inv (𝕜 := ℝ) hqb hqq, ContinuousLinearMap.id_apply]

lemma targetComplexCoordinates_anticomm (J : X → E →L[ℝ] E)
    (hJ1 : ∀ x v, J x (J x v) = -v)
    (hJ2 : ∀ x, ContDiffAt ℝ ∞ (targetComplexCoordinates J x) (chartAt E x x))
    {b : X} {y : E} (hy : y ∈ (chartAt E b).target)
    (hdJ : ContDiffAt ℝ 2 (targetComplexCoordinates J b) y) (ξ v : E) :
    targetComplexCoordinates J b y (fderiv ℝ (targetComplexCoordinates J b) y ξ v) +
      fderiv ℝ (targetComplexCoordinates J b) y ξ (targetComplexCoordinates J b y v) = 0 := by
  let Jb := targetComplexCoordinates J b
  have hd_Jb : DifferentiableAt ℝ Jb y := contDiffAt_two_differentiableAt hdJ
  have hev : ∀ᶠ y' in 𝓝 y, Jb y' (Jb y' v) = -v := by
    filter_upwards [(chartAt E b).open_target.mem_nhds hy] with y' hy'
    exact targetComplexCoordinates_sq J hJ1 hy' v
  have h_inner : HasFDerivAt (fun y' => Jb y' v) ((fderiv ℝ Jb y).flip v) y := by
    have := hd_Jb.hasFDerivAt.clm_apply (hasFDerivAt_const v y)
    simpa using this
  have h_outer : HasFDerivAt (fun y' => Jb y' (Jb y' v))
      ((Jb y).comp ((fderiv ℝ Jb y).flip v) + (fderiv ℝ Jb y).flip (Jb y v)) y :=
    hd_Jb.hasFDerivAt.clm_apply h_inner
  have hderiv0 : fderiv ℝ (fun y' => Jb y' (Jb y' v)) y = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq hev]
    simp
  rw [h_outer.fderiv] at hderiv0
  have hval := LinearMap.congr_fun (ContinuousLinearMap.coe_inj.mpr hderiv0) ξ
  simpa [Jb] using hval

lemma targetComplexCoordinates_fderiv_eval (J : X → E →L[ℝ] E)
    {a b : X} {y₀ : E}
    (hy₀ : y₀ ∈ (chartAt E b).target) (hba : (chartAt E b).symm y₀ ∈ (chartAt E a).source)
    (hJa : ContDiffAt ℝ ∞ (targetComplexCoordinates J a) ((chartAt E a ∘ (chartAt E b).symm) y₀))
    (hJc2 : ContDiffAt ℝ 2 (targetComplexCoordinates J b) y₀) (ξ v : E) :
    let Ψ := chartAt E a ∘ (chartAt E b).symm
    let J_a := targetComplexCoordinates J a
    let J_b := targetComplexCoordinates J b
    fderiv ℝ J_a (Ψ y₀) (fderiv ℝ Ψ y₀ ξ) (fderiv ℝ Ψ y₀ v) =
      fderiv ℝ (fderiv ℝ Ψ) y₀ ξ (J_b y₀ v) +
        fderiv ℝ Ψ y₀ (fderiv ℝ J_b y₀ ξ v) -
        J_a (Ψ y₀) (fderiv ℝ (fderiv ℝ Ψ) y₀ ξ v) := by
  let Ψ := chartAt E a ∘ (chartAt E b).symm
  let J_a := targetComplexCoordinates J a
  let J_b := targetComplexCoordinates J b
  have q_mem_b : (chartAt E b).symm y₀ ∈ (chartAt E b).source := (chartAt E b).map_target hy₀
  have hΨ : ContDiffAt ℝ ∞ Ψ y₀ := by
    have hy_eq : y₀ = chartAt E b ((chartAt E b).symm y₀) := ((chartAt E b).right_inv hy₀).symm
    rw [hy_eq]
    exact chartChange_contDiffAt q_mem_b hba
  have heq_J : ∀ᶠ y in 𝓝 y₀,
      (J_a (Ψ y)).comp (fderiv ℝ Ψ y) = (fderiv ℝ Ψ y).comp (J_b y) := by
    simpa [J_a, J_b, Ψ] using targetComplexCoordinates_eq J hy₀ hba
  have hd_Ψ : DifferentiableAt ℝ Ψ y₀ := hΨ.differentiableAt (by simp)
  have hd_DΨ_y : DifferentiableAt ℝ (fderiv ℝ Ψ) y₀ :=
    (hΨ.fderiv_right one_add_one_le_infty).differentiableAt (by simp)
  have hd_Ja : DifferentiableAt ℝ J_a (Ψ y₀) := hJa.differentiableAt (by simp)
  have hd_Jb : DifferentiableAt ℝ J_b y₀ := contDiffAt_two_differentiableAt hJc2
  have heq_Jv : ∀ᶠ y in 𝓝 y₀, J_a (Ψ y) (fderiv ℝ Ψ y v) = fderiv ℝ Ψ y (J_b y v) :=
    heq_J.mono fun y hy => LinearMap.congr_fun (ContinuousLinearMap.coe_inj.mpr hy) v
  have hL1 : HasFDerivAt (fun y => J_a (Ψ y))
      ((fderiv ℝ J_a (Ψ y₀)).comp (fderiv ℝ Ψ y₀)) y₀ :=
    hd_Ja.hasFDerivAt.comp y₀ hd_Ψ.hasFDerivAt
  have hL2 : HasFDerivAt (fun y => fderiv ℝ Ψ y v)
      ((fderiv ℝ (fderiv ℝ Ψ) y₀).flip v) y₀ := by
    simpa using hd_DΨ_y.hasFDerivAt.clm_apply (hasFDerivAt_const v y₀)
  have hL := hL1.clm_apply hL2
  have hR2 : HasFDerivAt (fun y => J_b y v) ((fderiv ℝ J_b y₀).flip v) y₀ := by
    simpa using hd_Jb.hasFDerivAt.clm_apply (hasFDerivAt_const v y₀)
  have hR := hd_DΨ_y.hasFDerivAt.clm_apply hR2
  have hEq : fderiv ℝ (fun y => J_a (Ψ y) (fderiv ℝ Ψ y v)) y₀ =
      fderiv ℝ (fun y => fderiv ℝ Ψ y (J_b y v)) y₀ :=
    Filter.EventuallyEq.fderiv_eq heq_Jv
  rw [hL.fderiv, hR.fderiv] at hEq
  have hξ := DFunLike.congr_fun hEq ξ
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply] at hξ
  exact eq_sub_of_add_eq' (hξ.trans (add_comm _ _))

lemma mapDerivative_in_chart (u : S → X) (hu_cont : Continuous u)
    (hu_diff : ∀ x, ContDiffAt ℝ ∞ (chartAt E (u x) ∘ u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x))
    {c x : S} (hc : x ∈ (chartAt ℂ c).source) (huc : u x ∈ (chartAt E (u c)).source) :
    fderiv ℝ (chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) (chartAt ℂ c x) =
      (coordinateChange (u x) (u c) (u x)).comp
        ((mapDerivative u x).comp (coordinateChange c x x)) := by
  have hmem_x : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have hmem_ux : u x ∈ (chartAt E (u x)).source := mem_chart_source E (u x)
  have hcont_u : ContinuousAt (u ∘ (chartAt ℂ c).symm) (chartAt ℂ c x) :=
    hu_cont.continuousAt.comp (chart_symm_continuousAt hc)
  have hu_eq : (u ∘ (chartAt ℂ c).symm) (chartAt ℂ c x) = u x := by
    simp [(chartAt ℂ c).left_inv hc]
  have hmem_ux' : u ((chartAt ℂ c).symm (chartAt ℂ c x)) ∈ (chartAt E (u x)).source := by
    rw [(chartAt ℂ c).left_inv hc]
    exact hmem_ux
  have hev_ux : ∀ᶠ ζ in 𝓝 (chartAt ℂ c x), u ((chartAt ℂ c).symm ζ) ∈ (chartAt E (u x)).source :=
    hcont_u.preimage_mem_nhds ((chartAt E (u x)).open_source.mem_nhds hmem_ux')
  have heq :
      (chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) =ᶠ[𝓝 (chartAt ℂ c x)]
        (chartAt E (u c) ∘ (chartAt E (u x)).symm) ∘
          ((chartAt E (u x) ∘ u ∘ (chartAt ℂ x).symm) ∘ (chartAt ℂ x ∘ (chartAt ℂ c).symm)) := by
    filter_upwards [chart_symm_mem_source_eventually hc hmem_x, hev_ux] with ζ hζx hζux
    simp only [Function.comp_apply]
    rw [(chartAt ℂ x).left_inv hζx, (chartAt E (u x)).left_inv hζux]
  have hd1 : DifferentiableAt ℝ (chartAt ℂ x ∘ (chartAt ℂ c).symm) (chartAt ℂ c x) :=
    (chartChange_contDiffAt_real (𝕜 := ℂ) hc hmem_x).differentiableAt (by simp)
  have hval1 : (chartAt ℂ x ∘ (chartAt ℂ c).symm) (chartAt ℂ c x) = chartAt ℂ x x := by
    simp [(chartAt ℂ c).left_inv hc]
  have hd2 : DifferentiableAt ℝ (chartAt E (u x) ∘ u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    (hu_diff x).differentiableAt (by simp)
  have hval2 :
      ((chartAt E (u x) ∘ u ∘ (chartAt ℂ x).symm) ∘ (chartAt ℂ x ∘ (chartAt ℂ c).symm))
        (chartAt ℂ c x) = chartAt E (u x) (u x) := by
    rw [Function.comp_apply, hval1, Function.comp_apply, Function.comp_apply,
      (chartAt ℂ x).left_inv hmem_x]
  have hd3 : DifferentiableAt ℝ (chartAt E (u c) ∘ (chartAt E (u x)).symm) (chartAt E (u x) (u x)) :=
    (chartChange_contDiffAt_real (𝕜 := ℝ) hmem_ux huc).differentiableAt (by simp)
  have hd2' : DifferentiableAt ℝ (chartAt E (u x) ∘ u ∘ (chartAt ℂ x).symm)
      ((chartAt ℂ x ∘ (chartAt ℂ c).symm) (chartAt ℂ c x)) := by
    rw [hval1]
    exact hd2
  have hd3' : DifferentiableAt ℝ (chartAt E (u c) ∘ (chartAt E (u x)).symm)
      (((chartAt E (u x) ∘ u ∘ (chartAt ℂ x).symm) ∘ (chartAt ℂ x ∘ (chartAt ℂ c).symm))
        (chartAt ℂ c x)) := by
    rw [hval2]
    exact hd3
  have hchain : HasFDerivAt
      ((chartAt E (u c) ∘ (chartAt E (u x)).symm) ∘
        ((chartAt E (u x) ∘ u ∘ (chartAt ℂ x).symm) ∘ (chartAt ℂ x ∘ (chartAt ℂ c).symm)))
      ((fderiv ℝ (chartAt E (u c) ∘ (chartAt E (u x)).symm)
          (((chartAt E (u x) ∘ u ∘ (chartAt ℂ x).symm) ∘ (chartAt ℂ x ∘ (chartAt ℂ c).symm))
            (chartAt ℂ c x))).comp
        ((fderiv ℝ (chartAt E (u x) ∘ u ∘ (chartAt ℂ x).symm)
            ((chartAt ℂ x ∘ (chartAt ℂ c).symm) (chartAt ℂ c x))).comp
          (fderiv ℝ (chartAt ℂ x ∘ (chartAt ℂ c).symm) (chartAt ℂ c x))))
      (chartAt ℂ c x) :=
    hd3'.hasFDerivAt.comp (chartAt ℂ c x)
      (hd2'.hasFDerivAt.comp (chartAt ℂ c x) hd1.hasFDerivAt)
  rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) heq, hchain.fderiv]
  simp only [coordinateChange, mapDerivative, hval1, hval2]

lemma mapDerivative_in_chart_pullback (u : S → X) (hu_cont : Continuous u)
    (hu_diff : ∀ x, ContDiffAt ℝ ∞ (chartAt E (u x) ∘ u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x))
    {c x : S} (hc : x ∈ (chartAt ℂ c).source) (huc : u x ∈ (chartAt E (u c)).source) :
    (coordinateChange (u x) (u c) (u x)).comp (mapDerivative u x) =
      (fderiv ℝ (chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) (chartAt ℂ c x)).comp
        (tangentCoordinates c x) := by
  have hxx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  rw [mapDerivative_in_chart u hu_cont hu_diff hc huc,
    ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
  simp only [tangentCoordinates, coordinateChange_comp (𝕜 := ℂ) hxx hc hxx,
    coordinateChange_self hxx, ContinuousLinearMap.comp_id]

lemma isPseudoHolomorphic_in_chart {J : X → E →L[ℝ] E} {u : S → X}
    (hu : IsPseudoHolomorphic J u) (c : S) :
    ∀ᶠ z in 𝓝 (chartAt ℂ c c), ∀ w : ℂ,
      fderiv ℝ (chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) z (Complex.I * w) =
        targetComplexCoordinates J (u c) ((chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) z)
          (fderiv ℝ (chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) z w) := by
  have hc0 : c ∈ (chartAt ℂ c).source := mem_chart_source ℂ c
  have huc0 : u c ∈ (chartAt E (u c)).source := mem_chart_source E (u c)
  have hcont_u : ContinuousAt (u ∘ (chartAt ℂ c).symm) (chartAt ℂ c c) :=
    hu.1.continuousAt.comp (chart_symm_continuousAt hc0)
  have hu_eq : (u ∘ (chartAt ℂ c).symm) (chartAt ℂ c c) = u c := by
    simp [(chartAt ℂ c).left_inv hc0]
  have hev_uc : ∀ᶠ z in 𝓝 (chartAt ℂ c c), u ((chartAt ℂ c).symm z) ∈ (chartAt E (u c)).source :=
    hcont_u.preimage_mem_nhds ((chartAt E (u c)).open_source.mem_nhds (by simp [hu_eq]))
  filter_upwards [chart_target_mem_nhds hc0, hev_uc] with z hzt hzuc
  intro w
  let x := (chartAt ℂ c).symm z
  have hxc : x ∈ (chartAt ℂ c).source := (chartAt ℂ c).map_target hzt
  have hxx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have huxx : u x ∈ (chartAt E (u x)).source := mem_chart_source E (u x)
  have hz_eq : z = chartAt ℂ c x := ((chartAt ℂ c).right_inv hzt).symm
  have hu_diff : ∀ y, ContDiffAt ℝ ∞ (chartAt E (u y) ∘ u ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) :=
    fun y => (hu.2 y).1
  have hmd := mapDerivative_in_chart u hu.1 hu_diff hxc hzuc
  rw [hz_eq, hmd]
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, targetComplexCoordinates]
  rw [(chartAt ℂ c).left_inv hxc, (chartAt E (u c)).left_inv hzuc]
  rw [coordinateChange_complex_mul hxc hxx w, (hu.2 x).2]
  congr 1
  congr 1
  rw [← ContinuousLinearMap.comp_apply (coordinateChange (u c) (u x) (u x))
    (coordinateChange (u x) (u c) (u x)),
    coordinateChange_comp_inv (𝕜 := ℝ) huxx hzuc, ContinuousLinearMap.id_apply]

lemma b_mem_U1 {J : X → E →L[ℝ] E} {u : S → X} (hu : IsPseudoHolomorphic J u)
    {η : S → ℂ} (hη : η ∈ smoothSections (formCoordinates tangentCoordinates (fun _ => timesI))) :
    (fun x => mapDerivative u x (η x)) ∈
      smoothSections (formCoordinates (pullbackCoordinates u) (J ∘ u)) := by
  intro c
  have hc0 : c ∈ (chartAt ℂ c).source := mem_chart_source ℂ c
  have huc0 : u c ∈ (chartAt E (u c)).source := mem_chart_source E (u c)
  have hcont_u : ContinuousAt (u ∘ (chartAt ℂ c).symm) (chartAt ℂ c c) :=
    hu.1.continuousAt.comp (chart_symm_continuousAt hc0)
  have hu_eq : (u ∘ (chartAt ℂ c).symm) (chartAt ℂ c c) = u c := by
    simp [(chartAt ℂ c).left_inv hc0]
  have hev_uc : ∀ᶠ z in 𝓝 (chartAt ℂ c c), u ((chartAt ℂ c).symm z) ∈ (chartAt E (u c)).source :=
    hcont_u.preimage_mem_nhds ((chartAt E (u c)).open_source.mem_nhds (by simp [hu_eq]))
  have heq :
      localSection (formCoordinates (pullbackCoordinates u) (J ∘ u)) c
          (fun x => mapDerivative u x (η x)) =ᶠ[𝓝 (chartAt ℂ c c)]
        fun z => fderiv ℝ (chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) z
          (localSection (formCoordinates tangentCoordinates (fun _ => timesI)) c η z) := by
    filter_upwards [chart_target_mem_nhds hc0, hev_uc] with z hzt hzuc
    let x := (chartAt ℂ c).symm z
    have hxc : x ∈ (chartAt ℂ c).source := (chartAt ℂ c).map_target hzt
    have hz_eq : z = chartAt ℂ c x := ((chartAt ℂ c).right_inv hzt).symm
    have hmd' := mapDerivative_in_chart_pullback u hu.1 (fun y => (hu.2 y).1) hxc hzuc
    let w := coordinateChange c x x (1 : ℂ)
    have hinter :
        (w.re • ContinuousLinearMap.id ℝ E - w.im • J (u x)) (mapDerivative u x (η x)) =
          mapDerivative u x ((w.re • ContinuousLinearMap.id ℝ ℂ - w.im • timesI) (η x)) := by
      simp only [sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, timesI_apply, map_sub, map_smul]
      rw [← (hu.2 x).2 (η x)]
    simp only [localSection, formCoordinates, ContinuousLinearMap.comp_apply, Function.comp_apply]
    change pullbackCoordinates u c x
        ((w.re • ContinuousLinearMap.id ℝ E - w.im • J (u x)) (mapDerivative u x (η x))) =
      fderiv ℝ (chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) z
        (tangentCoordinates c x ((w.re • ContinuousLinearMap.id ℝ ℂ - w.im • timesI) (η x)))
    rw [hinter, pullbackCoordinates]
    rw [← ContinuousLinearMap.comp_apply (coordinateChange (u x) (u c) (u x)) (mapDerivative u x),
      hmd', ContinuousLinearMap.comp_apply, ← hz_eq]
  have hsmooth : ContDiffAt ℝ ∞
      (fun z => fderiv ℝ (chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) z
        (localSection (formCoordinates tangentCoordinates (fun _ => timesI)) c η z))
      (chartAt ℂ c c) :=
    ((hu.2 c).1.fderiv_right le_rfl).clm_apply (hη c)
  exact hsmooth.congr_of_eventuallyEq heq

lemma domainDolbeault_in_chart {v : S → ℂ} (hv : v ∈ smoothSections tangentCoordinates) (c : S) :
    ∀ᶠ z in 𝓝 (chartAt ℂ c c),
      localSection (formCoordinates tangentCoordinates (fun _ => timesI)) c
          (domainDolbeault v) z =
        (2 : ℝ)⁻¹ •
          (fderiv ℝ (localSection tangentCoordinates c v) z 1 +
            Complex.I * fderiv ℝ (localSection tangentCoordinates c v) z Complex.I) := by
  have hc0 : c ∈ (chartAt ℂ c).source := mem_chart_source ℂ c
  have hev_vc : ∀ᶠ z in 𝓝 (chartAt ℂ c c),
      ContDiffAt ℝ 2 (localSection tangentCoordinates c v) z :=
    contDiffAt_eventually_two (hv c)
  filter_upwards [chart_target_mem_nhds hc0, hev_vc] with z hzt hvc2
  let x := (chartAt ℂ c).symm z
  have hxc : x ∈ (chartAt ℂ c).source := (chartAt ℂ c).map_target hzt
  have hxx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have hz_eq : z = chartAt ℂ c x := ((chartAt ℂ c).right_inv hzt).symm
  let Φ := chartAt ℂ x ∘ (chartAt ℂ c).symm
  let v_c := localSection tangentCoordinates c v
  let v_x := localSection tangentCoordinates x v
  have hΦ : ContDiffAt ℝ ∞ Φ z := by
    rw [hz_eq]
    exact chartChange_contDiffAt_real (𝕜 := ℂ) hxc hxx
  have hv_x : ContDiffAt ℝ ∞ v_x (Φ z) := by
    have hval : Φ z = chartAt ℂ x x := by
      simp [Φ, hz_eq, (chartAt ℂ c).left_inv hxc]
    rw [hval]
    exact hv x
  have heq : ∀ᶠ ζ in 𝓝 z, v_x (Φ ζ) = fderiv ℝ Φ ζ (v_c ζ) := by
    simpa [Φ, v_x, v_c, hz_eq] using localSection_tangent_eq v hxc
  have hd_lhs : HasFDerivAt (fun ζ => v_x (Φ ζ))
      ((fderiv ℝ v_x (Φ z)).comp (fderiv ℝ Φ z)) z :=
    (hv_x.differentiableAt (by simp)).hasFDerivAt.comp z
      (hΦ.differentiableAt (by simp)).hasFDerivAt
  have hd_fderiv_Φ : DifferentiableAt ℝ (fderiv ℝ Φ) z :=
    (hΦ.fderiv_right one_add_one_le_infty).differentiableAt (by simp)
  have hd_vc : DifferentiableAt ℝ v_c z := contDiffAt_two_differentiableAt hvc2
  have hd_rhs : HasFDerivAt (fun ζ => fderiv ℝ Φ ζ (v_c ζ))
      ((fderiv ℝ Φ z).comp (fderiv ℝ v_c z) + (fderiv ℝ (fderiv ℝ Φ) z).flip (v_c z)) z :=
    hd_fderiv_Φ.hasFDerivAt.clm_apply hd_vc.hasFDerivAt
  have hderiv_eq : (fderiv ℝ v_x (Φ z)).comp (fderiv ℝ Φ z) =
      (fderiv ℝ Φ z).comp (fderiv ℝ v_c z) + (fderiv ℝ (fderiv ℝ Φ) z).flip (v_c z) := by
    rw [← hd_lhs.fderiv, ← hd_rhs.fderiv]
    exact Filter.EventuallyEq.fderiv_eq heq
  have hΦz : Φ z = chartAt ℂ x x := by
    simp [Φ, hz_eq, (chartAt ℂ c).left_inv hxc]
  have hA : fderiv ℝ Φ z = coordinateChange c x x := by
    simp [Φ, hz_eq, coordinateChange]
  let w := coordinateChange c x x (1 : ℂ)
  have h1 : fderiv ℝ v_x (Φ z) (fderiv ℝ Φ z 1) =
      fderiv ℝ Φ z (fderiv ℝ v_c z 1) + fderiv ℝ (fderiv ℝ Φ) z 1 (v_c z) := by
    simpa using congrArg (fun f : ℂ →L[ℝ] ℂ => f 1) hderiv_eq
  have hI : fderiv ℝ v_x (Φ z) (fderiv ℝ Φ z Complex.I) =
      fderiv ℝ Φ z (fderiv ℝ v_c z Complex.I) + fderiv ℝ (fderiv ℝ Φ) z Complex.I (v_c z) := by
    simpa using congrArg (fun f : ℂ →L[ℝ] ℂ => f Complex.I) hderiv_eq
  rw [hΦz, hA] at h1 hI
  have hAI : coordinateChange c x x Complex.I = Complex.I * w := by
    simpa [w, mul_one] using coordinateChange_complex_mul hxc hxx (1 : ℂ)
  have hsnd : fderiv ℝ (fderiv ℝ Φ) z Complex.I (v_c z) =
      Complex.I * fderiv ℝ (fderiv ℝ Φ) z 1 (v_c z) := by
    have h := chartChange_sndDeriv_complex hxc hxx 1 (v_c z)
    simp only [mul_one] at h
    rw [← hz_eq] at h
    exact h
  have hw_dec' : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  have hIw_dec' : Complex.I * w = w.re • Complex.I - w.im • (1 : ℂ) := by
    apply Complex.ext <;> simp
  have hd_w : fderiv ℝ v_x (chartAt ℂ x x) w =
      w.re • fderiv ℝ v_x (chartAt ℂ x x) 1 + w.im • fderiv ℝ v_x (chartAt ℂ x x) Complex.I := by
    conv_lhs => rw [hw_dec', map_add, map_smul, map_smul]
  have hd_Iw : fderiv ℝ v_x (chartAt ℂ x x) (Complex.I * w) =
      w.re • fderiv ℝ v_x (chartAt ℂ x x) Complex.I - w.im • fderiv ℝ v_x (chartAt ℂ x x) 1 := by
    conv_lhs => rw [hIw_dec', map_sub, map_smul, map_smul]
  let dx := fderiv ℝ v_x (chartAt ℂ x x)
  let dc := fderiv ℝ v_c z
  have hcomb : (w.re • ContinuousLinearMap.id ℝ ℂ - w.im • timesI) (dx 1 + Complex.I * dx Complex.I) =
      coordinateChange c x x (dc 1 + Complex.I * dc Complex.I) := by
    have hLHS : (w.re • ContinuousLinearMap.id ℝ ℂ - w.im • timesI) (dx 1 + Complex.I * dx Complex.I) =
        dx w + Complex.I * dx (Complex.I * w) := by
      simp only [sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, timesI_apply]
      rw [hd_w, hd_Iw]
      simp only [dx, Complex.real_smul]
      ring_nf
      simp [Complex.I_sq]
    rw [hLHS]
    change dx w + Complex.I * dx (Complex.I * w) =
      coordinateChange c x x (dc 1 + Complex.I * dc Complex.I)
    change dx (coordinateChange c x x 1) =
      coordinateChange c x x (dc 1) + fderiv ℝ (fderiv ℝ Φ) z 1 (v_c z) at h1
    change dx (coordinateChange c x x Complex.I) =
      coordinateChange c x x (dc Complex.I) + fderiv ℝ (fderiv ℝ Φ) z Complex.I (v_c z) at hI
    have h1' : dx w = coordinateChange c x x (dc 1) + fderiv ℝ (fderiv ℝ Φ) z 1 (v_c z) := h1
    have hI' : dx (Complex.I * w) =
        coordinateChange c x x (dc Complex.I) + Complex.I * fderiv ℝ (fderiv ℝ Φ) z 1 (v_c z) := by
      rw [← hAI, ← hsnd]
      exact hI
    rw [h1', hI', map_add, coordinateChange_complex_mul hxc hxx (dc Complex.I)]
    ring_nf
    simp [Complex.I_sq]
  simp only [localSection, formCoordinates, domainDolbeault, ContinuousLinearMap.comp_apply]
  change tangentCoordinates c x
      ((w.re • ContinuousLinearMap.id ℝ ℂ - w.im • timesI)
        ((2 : ℝ)⁻¹ • (dx 1 + Complex.I * dx Complex.I))) =
    (2 : ℝ)⁻¹ • (dc 1 + Complex.I * dc Complex.I)
  rw [map_smul, map_smul, hcomb, ← ContinuousLinearMap.comp_apply (tangentCoordinates c x),
    tangentCoordinates, coordinateChange_comp_inv (𝕜 := ℂ) hxc hxx, ContinuousLinearMap.id_apply]

lemma d_mem_P1 {k : ℕ} {p : Fin k → S}
    {v : S → ℂ} (hv : v ∈ twistedSections p tangentCoordinates) :
    domainDolbeault v ∈ twistedSections p (formCoordinates tangentCoordinates (fun _ => timesI)) := by
  refine ⟨?_, ?_⟩
  · intro c
    have hsm : ContDiffAt ℝ ∞
        (fun z => (2 : ℝ)⁻¹ •
          (fderiv ℝ (localSection tangentCoordinates c v) z 1 +
            Complex.I * fderiv ℝ (localSection tangentCoordinates c v) z Complex.I))
        (chartAt ℂ c c) := by
      have hfd := (hv.1 c).fderiv_right (m := ∞) le_rfl
      exact ((hfd.clm_apply contDiffAt_const).add
        (contDiffAt_const.mul (hfd.clm_apply contDiffAt_const))).const_smul (2 : ℝ)⁻¹
    exact hsm.congr_of_eventuallyEq (domainDolbeault_in_chart hv.1 c)
  · intro i
    let z₀ := chartAt ℂ (p i) (p i)
    obtain ⟨h, hh, he⟩ := hv.2 i
    let g : ℂ → ℂ := fun z =>
      (2 : ℝ)⁻¹ • (fderiv ℝ h z 1 + Complex.I * fderiv ℝ h z Complex.I)
    have hg : ContDiffAt ℝ ∞ g z₀ := by
      have hfd := hh.fderiv_right (m := ∞) le_rfl
      exact ((hfd.clm_apply contDiffAt_const).add
        (contDiffAt_const.mul (hfd.clm_apply contDiffAt_const))).const_smul (2 : ℝ)⁻¹
    refine ⟨g, hg, ?_⟩
    have hev_h : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 h z := contDiffAt_eventually_two hh
    have hev_eq_nhds : ∀ᶠ z in 𝓝 z₀,
        fderiv ℝ (localSection tangentCoordinates (p i) v) z =
          fderiv ℝ (fun ζ => (ζ - z₀) * h ζ) z :=
      he.eventually_nhds.mono fun z hz => Filter.EventuallyEq.fderiv_eq hz
    filter_upwards [domainDolbeault_in_chart hv.1 (p i), hev_h, hev_eq_nhds] with z hchart hz2 hfd_eq
    rw [hchart, hfd_eq]
    have hd_lin : HasFDerivAt (fun ζ => ζ - z₀) (ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).sub_const z₀
    have hd_h : HasFDerivAt h (fderiv ℝ h z) z :=
      (contDiffAt_two_differentiableAt hz2).hasFDerivAt
    have hd_prod := hd_lin.mul hd_h
    rw [show (fun ζ => (ζ - z₀) * h ζ) = ((fun ζ => ζ - z₀) * h) from rfl, hd_prod.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, g]
    simp only [Complex.real_smul, z₀]
    ring_nf
    simp [Complex.I_sq]

lemma mapDolbeault_in_chart_pt {J : X → E →L[ℝ] E} {u : S → X}
    (hJ : IsAlmostComplex J) (hu : IsPseudoHolomorphic J u)
    {s : S → E} (hs : s ∈ smoothSections (pullbackCoordinates u)) (c : S) (z : ℂ)
    (hzt : z ∈ (chartAt ℂ c).target)
    (hzuc : u ((chartAt ℂ c).symm z) ∈ (chartAt E (u c)).source)
    (hJc2 : ContDiffAt ℝ 2 (targetComplexCoordinates J (u c))
      ((chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) z))
    (hsc2 : ContDiffAt ℝ 2 (localSection (pullbackCoordinates u) c s) z)
    (huc2 : ContDiffAt ℝ 2 (chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) z)
    (hhol : ∀ w : ℂ,
      fderiv ℝ (chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) z (Complex.I * w) =
        targetComplexCoordinates J (u c) ((chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) z)
          (fderiv ℝ (chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) z w)) :
    localSection (formCoordinates (pullbackCoordinates u) (J ∘ u)) c
        (mapDolbeault u J s) z =
      (2 : ℝ)⁻¹ •
        (fderiv ℝ (localSection (pullbackCoordinates u) c s) z 1 +
          targetComplexCoordinates J (u c) ((chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) z)
            (fderiv ℝ (localSection (pullbackCoordinates u) c s) z Complex.I) +
          fderiv ℝ (targetComplexCoordinates J (u c))
            ((chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) z)
            (localSection (pullbackCoordinates u) c s z)
            (fderiv ℝ (chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) z Complex.I)) := by
  let u_c := chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm
  let J_c := targetComplexCoordinates J (u c)
  let s_c := localSection (pullbackCoordinates u) c s
  let x := (chartAt ℂ c).symm z
  have hxc : x ∈ (chartAt ℂ c).source := (chartAt ℂ c).map_target hzt
  have hxx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have huxx : u x ∈ (chartAt E (u x)).source := mem_chart_source E (u x)
  have hz_eq : z = chartAt ℂ c x := ((chartAt ℂ c).right_inv hzt).symm
  let Φ := chartAt ℂ x ∘ (chartAt ℂ c).symm
  let Ψ := chartAt E (u x) ∘ (chartAt E (u c)).symm
  let s_x := localSection (pullbackCoordinates u) x s
  let J_x := targetComplexCoordinates J (u x)
  let u_x := chartAt E (u x) ∘ u ∘ (chartAt ℂ x).symm
  have hΦ : ContDiffAt ℝ ∞ Φ z := by
    rw [hz_eq]
    exact chartChange_contDiffAt_real (𝕜 := ℂ) hxc hxx
  have hΨ : ContDiffAt ℝ ∞ Ψ (u_c z) := by
    have hval : u_c z = chartAt E (u c) (u x) := by simp [u_c, x]
    rw [hval]
    exact chartChange_contDiffAt_real (𝕜 := ℝ) hzuc huxx
  have hΦz : Φ z = chartAt ℂ x x := by
    simp [Φ, hz_eq, (chartAt ℂ c).left_inv hxc]
  have hΨz : Ψ (u_c z) = chartAt E (u x) (u x) := by
    simp [Ψ, u_c, x, (chartAt E (u c)).left_inv hzuc]
  have hu_cz : u_c z = chartAt E (u c) (u x) := by simp [u_c, x]
  have hs_x : ContDiffAt ℝ ∞ s_x (Φ z) := hΦz ▸ hs x
  have hJ_x : ContDiffAt ℝ ∞ J_x (Ψ (u_c z)) := hΨz ▸ hJ.2 (u x)
  have heq_s : ∀ᶠ ζ in 𝓝 z, s_x (Φ ζ) = fderiv ℝ Ψ (u_c ζ) (s_c ζ) := by
    simpa [Φ, Ψ, s_x, s_c, u_c, hz_eq] using localSection_pullback_eq u hu.1 s hxc hzuc
  have hd_sx : HasFDerivAt (fun ζ => s_x (Φ ζ))
      ((fderiv ℝ s_x (Φ z)).comp (fderiv ℝ Φ z)) z :=
    (hs_x.differentiableAt (by simp)).hasFDerivAt.comp z
      (hΦ.differentiableAt (by simp)).hasFDerivAt
  have hd_DΨ : HasFDerivAt (fun ζ => fderiv ℝ Ψ (u_c ζ))
      ((fderiv ℝ (fderiv ℝ Ψ) (u_c z)).comp (fderiv ℝ u_c z)) z :=
    ((hΨ.fderiv_right one_add_one_le_infty).differentiableAt (by simp)).hasFDerivAt.comp z
      (contDiffAt_two_differentiableAt huc2).hasFDerivAt
  have hd_sc : HasFDerivAt s_c (fderiv ℝ s_c z) z :=
    (contDiffAt_two_differentiableAt hsc2).hasFDerivAt
  have hd_rhs_s : HasFDerivAt (fun ζ => fderiv ℝ Ψ (u_c ζ) (s_c ζ))
      ((fderiv ℝ Ψ (u_c z)).comp (fderiv ℝ s_c z) +
        ((fderiv ℝ (fderiv ℝ Ψ) (u_c z)).comp (fderiv ℝ u_c z)).flip (s_c z)) z :=
    hd_DΨ.clm_apply hd_sc
  have hds_eq : (fderiv ℝ s_x (Φ z)).comp (fderiv ℝ Φ z) =
      (fderiv ℝ Ψ (u_c z)).comp (fderiv ℝ s_c z) +
        ((fderiv ℝ (fderiv ℝ Ψ) (u_c z)).comp (fderiv ℝ u_c z)).flip (s_c z) := by
    rw [← hd_sx.fderiv, ← hd_rhs_s.fderiv]
    exact Filter.EventuallyEq.fderiv_eq heq_s
  -- Now differentiate J_x (Ψ y) (fderiv ℝ Ψ y v) = fderiv ℝ Ψ y (J_c y v) at y = u_c z
  have hy_tgt : u_c z ∈ (chartAt E (u c)).target := by
    rw [hu_cz]
    exact (chartAt E (u c)).map_source hzuc
  have hy_ba : (chartAt E (u c)).symm (u_c z) ∈ (chartAt E (u x)).source := by
    rw [hu_cz, (chartAt E (u c)).left_inv hzuc]
    exact huxx
  have heq_J : ∀ᶠ y in 𝓝 (u_c z),
      (J_x (Ψ y)).comp (fderiv ℝ Ψ y) = (fderiv ℝ Ψ y).comp (J_c y) := by
    simpa [J_x, J_c, Ψ] using targetComplexCoordinates_eq J hy_tgt hy_ba
  have hsymm_Ψ : IsSymmSndFDerivAt ℝ Ψ (u_c z) := hΨ.isSymmSndFDerivAt minSmoothness_two_le_infty
  have hdJ_eval : ∀ (ξ v : E),
      fderiv ℝ J_x (Ψ (u_c z)) (fderiv ℝ Ψ (u_c z) ξ) (fderiv ℝ Ψ (u_c z) v) =
        fderiv ℝ (fderiv ℝ Ψ) (u_c z) ξ (J_c (u_c z) v) +
          fderiv ℝ Ψ (u_c z) (fderiv ℝ J_c (u_c z) ξ v) -
          J_x (Ψ (u_c z)) (fderiv ℝ (fderiv ℝ Ψ) (u_c z) ξ v) :=
    targetComplexCoordinates_fderiv_eval J hy_tgt hy_ba hJ_x hJc2
  let A : ℂ →L[ℝ] ℂ := coordinateChange c x x
  let B : E →L[ℝ] E := coordinateChange (u c) (u x) (u x)
  let Binv : E →L[ℝ] E := coordinateChange (u x) (u c) (u x)
  have hA : fderiv ℝ Φ z = A := by simp [Φ, hz_eq, A, coordinateChange]
  have hB : fderiv ℝ Ψ (u_c z) = B := by simp [Ψ, hu_cz, B, coordinateChange]
  have hBB : Binv.comp B = ContinuousLinearMap.id ℝ E :=
    coordinateChange_comp_inv (𝕜 := ℝ) hzuc huxx
  have hBinvB : B.comp Binv = ContinuousLinearMap.id ℝ E :=
    coordinateChange_comp_inv (𝕜 := ℝ) huxx hzuc
  have hJB_apply : ∀ v, J_x (Ψ (u_c z)) (B v) = B (J_c (u_c z) v) := fun v =>
    LinearMap.congr_fun (ContinuousLinearMap.coe_inj.mpr (by simpa [hB] using heq_J.self_of_nhds)) v
  have hsc_x : B (s_c z) = s x := by
    simp only [s_c, localSection, pullbackCoordinates, B, x]
    rw [← ContinuousLinearMap.comp_apply (coordinateChange (u c) (u x) (u x))
      (coordinateChange (u x) (u c) (u x)),
      coordinateChange_comp_inv (𝕜 := ℝ) huxx hzuc, ContinuousLinearMap.id_apply]
  have hmd_du : B (fderiv ℝ u_c z 1) = mapDerivative u x (A 1) := by
    have hmd := mapDerivative_in_chart u hu.1 (fun y => (hu.2 y).1) hxc hzuc
    rw [hz_eq, hmd]
    simp only [ContinuousLinearMap.comp_apply, B, A]
    rw [← ContinuousLinearMap.comp_apply (coordinateChange (u c) (u x) (u x))
      (coordinateChange (u x) (u c) (u x)),
      coordinateChange_comp_inv (𝕜 := ℝ) huxx hzuc, ContinuousLinearMap.id_apply]
  have hmd_duI : B (fderiv ℝ u_c z Complex.I) = mapDerivative u x (A Complex.I) := by
    have hmd := mapDerivative_in_chart u hu.1 (fun y => (hu.2 y).1) hxc hzuc
    rw [hz_eq, hmd]
    simp only [ContinuousLinearMap.comp_apply, B, A]
    rw [← ContinuousLinearMap.comp_apply (coordinateChange (u c) (u x) (u x))
      (coordinateChange (u x) (u c) (u x)),
      coordinateChange_comp_inv (𝕜 := ℝ) huxx hzuc, ContinuousLinearMap.id_apply]
  have hdu_hol : fderiv ℝ u_c z Complex.I = J_c (u_c z) (fderiv ℝ u_c z 1) := by
    simpa [u_c, J_c, mul_one] using hhol 1
  let w := A (1 : ℂ)
  have hAI : A Complex.I = Complex.I * w := by
    simpa [A, w, mul_one] using coordinateChange_complex_mul hxc hxx (1 : ℂ)
  have h1_ds : fderiv ℝ s_x (Φ z) (fderiv ℝ Φ z 1) =
      fderiv ℝ Ψ (u_c z) (fderiv ℝ s_c z 1) + fderiv ℝ (fderiv ℝ Ψ) (u_c z) (fderiv ℝ u_c z 1) (s_c z) := by
    simpa using congrArg (fun f : ℂ →L[ℝ] E => f 1) hds_eq
  have hI_ds : fderiv ℝ s_x (Φ z) (fderiv ℝ Φ z Complex.I) =
      fderiv ℝ Ψ (u_c z) (fderiv ℝ s_c z Complex.I) +
        fderiv ℝ (fderiv ℝ Ψ) (u_c z) (fderiv ℝ u_c z Complex.I) (s_c z) := by
    simpa using congrArg (fun f : ℂ →L[ℝ] E => f Complex.I) hds_eq
  rw [hΦz, hA, hB] at h1_ds hI_ds
  let dx := fderiv ℝ s_x (chartAt ℂ x x)
  let dc := fderiv ℝ s_c z
  let dJx := fderiv ℝ J_x (chartAt E (u x) (u x))
  let dJc := fderiv ℝ J_c (u_c z)
  let D2Ψ := fderiv ℝ (fderiv ℝ Ψ) (u_c z)
  have hd_w : dx w = B (dc 1) + D2Ψ (fderiv ℝ u_c z 1) (s_c z) := h1_ds
  have hd_Iw : dx (Complex.I * w) =
      B (dc Complex.I) + D2Ψ (fderiv ℝ u_c z Complex.I) (s_c z) := by
    rw [← hAI]
    exact hI_ds
  -- Evaluate the (0,1)-operator D_x on w = w.re • 1 + w.im • I
  have hw_dec : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  have hIw_dec : Complex.I * w = w.re • Complex.I - w.im • (1 : ℂ) := by
    apply Complex.ext <;> simp
  have hdx_w : dx w = w.re • dx 1 + w.im • dx Complex.I := by
    conv_lhs => rw [hw_dec, map_add, map_smul, map_smul]
  have hdx_Iw : dx (Complex.I * w) = w.re • dx Complex.I - w.im • dx 1 := by
    conv_lhs => rw [hIw_dec, map_sub, map_smul, map_smul]
  have hdu_w : mapDerivative (E := E) u x (Complex.I * w) =
      w.re • mapDerivative (E := E) u x Complex.I - w.im • mapDerivative (E := E) u x 1 := by
    conv_lhs => rw [hIw_dec, map_sub, map_smul, map_smul]
  have hJ_du_I : J (u x) (mapDerivative u x Complex.I) = -mapDerivative u x 1 := by
    rw [← (hu.2 x).2 Complex.I]
    have hmul : Complex.I * Complex.I = (-1 : ℝ) • (1 : ℂ) := by
      apply Complex.ext <;> simp
    rw [hmul, map_smul, neg_one_smul]
  -- Anticommute J (u x) with dJx (s x)
  have hanticomm_Jx : ∀ v, J (u x) (dJx (s x) v) + dJx (s x) (J (u x) v) = 0 := by
    intro v
    have h := targetComplexCoordinates_anticomm J hJ.1 hJ.2
      ((chartAt E (u x)).map_source huxx)
      ((hJ.2 (u x)).of_le two_le_infty) (s x) v
    have hJxx : J_x (chartAt E (u x) (u x)) = J (u x) := by
      ext y
      simp only [J_x, targetComplexCoordinates, ContinuousLinearMap.comp_apply]
      rw [(chartAt E (u x)).left_inv huxx, coordinateChange_self huxx]
      simp
    simpa [dJx, J_x, hJxx] using h
  have hform_apply :
      (w.re • ContinuousLinearMap.id ℝ E - w.im • J (u x))
          (dx 1 + J (u x) (dx Complex.I) + dJx (s x) (mapDerivative u x Complex.I)) =
        dx w + J (u x) (dx (Complex.I * w)) + dJx (s x) (mapDerivative u x (Complex.I * w)) := by
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_add]
    rw [hdx_w, hdx_Iw, hdu_w]
    have h1_J : J (u x) (J (u x) (dx Complex.I)) = -dx Complex.I := hJ.1 (u x) (dx Complex.I)
    have h2_J : J (u x) (dJx (s x) (mapDerivative u x Complex.I)) =
        -dJx (s x) (J (u x) (mapDerivative u x Complex.I)) :=
      eq_neg_of_add_eq_zero_left (hanticomm_Jx (mapDerivative u x Complex.I))
    rw [h1_J, h2_J, hJ_du_I]
    simp only [map_sub, map_smul, map_neg, smul_neg, neg_neg]
    abel
  -- Now evaluate dJx (s x) (mapDerivative u x (Complex.I * w))
  have hJx_at : J_x (Ψ (u_c z)) = J (u x) := by
    ext y
    simp only [J_x, hΨz, targetComplexCoordinates, ContinuousLinearMap.comp_apply]
    rw [(chartAt E (u x)).left_inv huxx, coordinateChange_self huxx]
    simp
  have hdJ_term : dJx (s x) (mapDerivative u x (Complex.I * w)) =
      D2Ψ (s_c z) (J_c (u_c z) (fderiv ℝ u_c z Complex.I)) +
        B (dJc (s_c z) (fderiv ℝ u_c z Complex.I)) -
        J (u x) (D2Ψ (s_c z) (fderiv ℝ u_c z Complex.I)) := by
    rw [← hsc_x, ← hAI, ← hmd_duI]
    have h := hdJ_eval (s_c z) (fderiv ℝ u_c z Complex.I)
    rw [hJx_at, hΨz, hB] at h
    exact h
  -- Use J_c(u_c z) (fderiv u_c z I) = J_c(u_c z) (J_c(u_c z) (fderiv u_c z 1)) = - fderiv u_c z 1
  have hJc_sq : J_c (u_c z) (fderiv ℝ u_c z Complex.I) = -fderiv ℝ u_c z 1 := by
    rw [hdu_hol]
    exact targetComplexCoordinates_sq J hJ.1 hy_tgt (fderiv ℝ u_c z 1)
  have hsym1 : D2Ψ (s_c z) (fderiv ℝ u_c z 1) = D2Ψ (fderiv ℝ u_c z 1) (s_c z) :=
    hsymm_Ψ (s_c z) (fderiv ℝ u_c z 1)
  have hsymI : D2Ψ (s_c z) (fderiv ℝ u_c z Complex.I) = D2Ψ (fderiv ℝ u_c z Complex.I) (s_c z) :=
    hsymm_Ψ (s_c z) (fderiv ℝ u_c z Complex.I)
  have hsum_B :
      dx w + J (u x) (dx (Complex.I * w)) + dJx (s x) (mapDerivative u x (Complex.I * w)) =
        B (dc 1 + J_c (u_c z) (dc Complex.I) + dJc (s_c z) (fderiv ℝ u_c z Complex.I)) := by
    rw [hd_w, hd_Iw, hdJ_term, hJc_sq, map_neg, hsym1, hsymI]
    simp only [map_add, ← hJx_at, hJB_apply]
    abel
  simp only [localSection, formCoordinates, mapDolbeault, ContinuousLinearMap.comp_apply,
    Function.comp_apply]
  change pullbackCoordinates u c x
      ((w.re • ContinuousLinearMap.id ℝ E - w.im • J (u x))
        ((2 : ℝ)⁻¹ • (dx 1 + J (u x) (dx Complex.I) + dJx (s x) (mapDerivative u x Complex.I)))) =
    (2 : ℝ)⁻¹ • (dc 1 + J_c (u_c z) (dc Complex.I) + dJc (s_c z) (fderiv ℝ u_c z Complex.I))
  rw [map_smul, map_smul, hform_apply, hsum_B, pullbackCoordinates]
  rw [← ContinuousLinearMap.comp_apply (coordinateChange (u x) (u c) (u x)) B,
    hBB, ContinuousLinearMap.id_apply]

lemma mapDolbeault_in_chart {J : X → E →L[ℝ] E} {u : S → X}
    (hJ : IsAlmostComplex J) (hu : IsPseudoHolomorphic J u)
    {s : S → E} (hs : s ∈ smoothSections (pullbackCoordinates u)) (c : S) :
    ∀ᶠ z in 𝓝 (chartAt ℂ c c),
      localSection (formCoordinates (pullbackCoordinates u) (J ∘ u)) c
          (mapDolbeault u J s) z =
        (2 : ℝ)⁻¹ •
          (fderiv ℝ (localSection (pullbackCoordinates u) c s) z 1 +
            targetComplexCoordinates J (u c) ((chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) z)
              (fderiv ℝ (localSection (pullbackCoordinates u) c s) z Complex.I) +
            fderiv ℝ (targetComplexCoordinates J (u c))
              ((chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) z)
              (localSection (pullbackCoordinates u) c s z)
              (fderiv ℝ (chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) z Complex.I)) := by
  have hc0 : c ∈ (chartAt ℂ c).source := mem_chart_source ℂ c
  have huc0 : u c ∈ (chartAt E (u c)).source := mem_chart_source E (u c)
  let u_c := chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm
  let J_c := targetComplexCoordinates J (u c)
  let s_c := localSection (pullbackCoordinates u) c s
  have hcont_u : ContinuousAt (u ∘ (chartAt ℂ c).symm) (chartAt ℂ c c) :=
    hu.1.continuousAt.comp (chart_symm_continuousAt hc0)
  have hev_uc : ∀ᶠ z in 𝓝 (chartAt ℂ c c), u ((chartAt ℂ c).symm z) ∈ (chartAt E (u c)).source :=
    hcont_u.preimage_mem_nhds
      ((chartAt E (u c)).open_source.mem_nhds (by simp [(chartAt ℂ c).left_inv hc0, huc0]))
  have hcont_uc : ContinuousAt u_c (chartAt ℂ c c) := (hu.2 c).1.continuousAt
  have huc_val : u_c (chartAt ℂ c c) = chartAt E (u c) (u c) := by
    simp [u_c, (chartAt ℂ c).left_inv hc0]
  have hev_Jc2 : ∀ᶠ z in 𝓝 (chartAt ℂ c c), ContDiffAt ℝ 2 J_c (u_c z) :=
    hcont_uc.eventually (by simpa [huc_val] using contDiffAt_eventually_two (hJ.2 (u c)))
  have hev_sc2 : ∀ᶠ z in 𝓝 (chartAt ℂ c c), ContDiffAt ℝ 2 s_c z :=
    contDiffAt_eventually_two (hs c)
  have hev_uc2 : ∀ᶠ z in 𝓝 (chartAt ℂ c c), ContDiffAt ℝ 2 u_c z :=
    contDiffAt_eventually_two (hu.2 c).1
  filter_upwards [chart_target_mem_nhds hc0, hev_uc, hev_Jc2, hev_sc2, hev_uc2,
    isPseudoHolomorphic_in_chart hu c] with z hzt hzuc hJc2 hsc2 huc2 hhol
  exact mapDolbeault_in_chart_pt hJ hu hs c z hzt hzuc hJc2 hsc2 huc2 hhol

lemma D_mem_U1 {J : X → E →L[ℝ] E} {u : S → X}
    (hJ : IsAlmostComplex J) (hu : IsPseudoHolomorphic J u)
    {s : S → E} (hs : s ∈ smoothSections (pullbackCoordinates u)) :
    mapDolbeault u J s ∈ smoothSections (formCoordinates (pullbackCoordinates u) (J ∘ u)) := by
  intro c
  have hc0 : c ∈ (chartAt ℂ c).source := mem_chart_source ℂ c
  let u_c := chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm
  let J_c := targetComplexCoordinates J (u c)
  let s_c := localSection (pullbackCoordinates u) c s
  have huc : ContDiffAt ℝ ∞ u_c (chartAt ℂ c c) := (hu.2 c).1
  have hsc : ContDiffAt ℝ ∞ s_c (chartAt ℂ c c) := hs c
  have huc_val : u_c (chartAt ℂ c c) = chartAt E (u c) (u c) := by
    simp [u_c, (chartAt ℂ c).left_inv hc0]
  have hJc : ContDiffAt ℝ ∞ J_c (u_c (chartAt ℂ c c)) := by
    rw [huc_val]
    exact hJ.2 (u c)
  have hd_sc : ContDiffAt ℝ ∞ (fderiv ℝ s_c) (chartAt ℂ c c) :=
    hsc.fderiv_right le_rfl
  have hd_uc : ContDiffAt ℝ ∞ (fderiv ℝ u_c) (chartAt ℂ c c) :=
    huc.fderiv_right le_rfl
  have hd_Jc : ContDiffAt ℝ ∞ (fderiv ℝ J_c) (u_c (chartAt ℂ c c)) :=
    hJc.fderiv_right le_rfl
  have hterm1 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ s_c z 1) (chartAt ℂ c c) :=
    hd_sc.clm_apply contDiffAt_const
  have hterm2 : ContDiffAt ℝ ∞ (fun z => J_c (u_c z) (fderiv ℝ s_c z Complex.I)) (chartAt ℂ c c) :=
    (hJc.comp (chartAt ℂ c c) huc).clm_apply (hd_sc.clm_apply contDiffAt_const)
  have hterm3 : ContDiffAt ℝ ∞
      (fun z => fderiv ℝ J_c (u_c z) (s_c z) (fderiv ℝ u_c z Complex.I)) (chartAt ℂ c c) :=
    ((hd_Jc.comp (chartAt ℂ c c) huc).clm_apply hsc).clm_apply (hd_uc.clm_apply contDiffAt_const)
  have hsm : ContDiffAt ℝ ∞
      (fun z => (2 : ℝ)⁻¹ •
        (fderiv ℝ s_c z 1 + J_c (u_c z) (fderiv ℝ s_c z Complex.I) +
          fderiv ℝ J_c (u_c z) (s_c z) (fderiv ℝ u_c z Complex.I)))
      (chartAt ℂ c c) :=
    ((hterm1.add hterm2).add hterm3).const_smul (2 : ℝ)⁻¹
  exact hsm.congr_of_eventuallyEq (mapDolbeault_in_chart hJ hu hs c)

lemma mapDolbeault_comp_mapDerivative {J : X → E →L[ℝ] E} {u : S → X}
    (hJ : IsAlmostComplex J) (hu : IsPseudoHolomorphic J u)
    {v : S → ℂ} (hv : v ∈ smoothSections tangentCoordinates) (x : S) :
    mapDolbeault u J (fun y => mapDerivative u y (v y)) x =
      mapDerivative u x (domainDolbeault v x) := by
  have hx0 : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have hux0 : u x ∈ (chartAt E (u x)).source := mem_chart_source E (u x)
  let z₀ := chartAt ℂ x x
  let y₀ := chartAt E (u x) (u x)
  let u_x := chartAt E (u x) ∘ u ∘ (chartAt ℂ x).symm
  let J_x := targetComplexCoordinates J (u x)
  let v_x := localSection tangentCoordinates x v
  let s : S → E := fun y => mapDerivative u y (v y)
  let s_x := localSection (pullbackCoordinates u) x s
  have hu_x : ContDiffAt ℝ ∞ u_x z₀ := (hu.2 x).1
  have hv_x : ContDiffAt ℝ ∞ v_x z₀ := hv x
  have hJ_x : ContDiffAt ℝ ∞ J_x y₀ := hJ.2 (u x)
  have hux_val : u_x z₀ = y₀ := by
    simp [u_x, z₀, y₀, (chartAt ℂ x).left_inv hx0]
  have hvx_val : v_x z₀ = v x := by
    simp [v_x, localSection, tangentCoordinates, z₀, (chartAt ℂ x).left_inv hx0,
      coordinateChange_self hx0]
  have hsx_val : s_x z₀ = s x := by
    simp [s_x, localSection, pullbackCoordinates, z₀, (chartAt ℂ x).left_inv hx0,
      coordinateChange_self hux0]
  have hJx_val : J_x y₀ = J (u x) := by
    ext w
    simp only [J_x, targetComplexCoordinates, y₀, ContinuousLinearMap.comp_apply]
    rw [(chartAt E (u x)).left_inv hux0, coordinateChange_self hux0]
    simp
  -- Local equality s_x =ᶠ[𝓝 z₀] fun z => fderiv ℝ u_x z (v_x z)
  have hcont_u : ContinuousAt (u ∘ (chartAt ℂ x).symm) z₀ :=
    hu.1.continuousAt.comp (chart_symm_continuousAt hx0)
  have hev_ux : ∀ᶠ z in 𝓝 z₀, u ((chartAt ℂ x).symm z) ∈ (chartAt E (u x)).source :=
    hcont_u.preimage_mem_nhds
      ((chartAt E (u x)).open_source.mem_nhds (by simp [z₀, (chartAt ℂ x).left_inv hx0, hux0]))
  have heq_sx : s_x =ᶠ[𝓝 z₀] fun z => fderiv ℝ u_x z (v_x z) := by
    filter_upwards [chart_target_mem_nhds hx0, hev_ux] with z hzt hzu
    let q := (chartAt ℂ x).symm z
    have hqx : q ∈ (chartAt ℂ x).source := (chartAt ℂ x).map_target hzt
    have hqq : q ∈ (chartAt ℂ q).source := mem_chart_source ℂ q
    have hz_eq : z = chartAt ℂ x q := ((chartAt ℂ x).right_inv hzt).symm
    have hmd' := mapDerivative_in_chart_pullback u hu.1 (fun y => (hu.2 y).1) hqx hzu
    simp only [s_x, localSection, pullbackCoordinates, s, v_x]
    rw [← ContinuousLinearMap.comp_apply (coordinateChange (u q) (u x) (u q)) (mapDerivative u q),
      hmd', ContinuousLinearMap.comp_apply, ← hz_eq]
  -- Differentiate s_x at z₀
  have hd_dux : DifferentiableAt ℝ (fderiv ℝ u_x) z₀ :=
    (hu_x.fderiv_right one_add_one_le_infty).differentiableAt (by simp)
  have hd_vx : DifferentiableAt ℝ v_x z₀ := hv_x.differentiableAt (by simp)
  have hdsx : fderiv ℝ s_x z₀ =
      (fderiv ℝ u_x z₀).comp (fderiv ℝ v_x z₀) +
        (fderiv ℝ (fderiv ℝ u_x) z₀).flip (v_x z₀) := by
    rw [heq_sx.fderiv_eq, (hd_dux.hasFDerivAt.clm_apply hd_vx.hasFDerivAt).fderiv]
  -- Differentiate J-holomorphicity: fderiv ℝ u_x z Complex.I = J_x (u_x z) (fderiv ℝ u_x z 1)
  have heq_hol : ∀ᶠ z in 𝓝 z₀,
      fderiv ℝ u_x z Complex.I = J_x (u_x z) (fderiv ℝ u_x z 1) := by
    filter_upwards [isPseudoHolomorphic_in_chart hu x] with z hz
    simpa [u_x, J_x, mul_one] using hz 1
  have hd_hol_L : HasFDerivAt (fun z => fderiv ℝ u_x z Complex.I)
      ((fderiv ℝ (fderiv ℝ u_x) z₀).flip Complex.I) z₀ := by
    simpa using hd_dux.hasFDerivAt.clm_apply (hasFDerivAt_const Complex.I z₀)
  have hd_Jx_ux : HasFDerivAt (fun z => J_x (u_x z))
      ((fderiv ℝ J_x y₀).comp (fderiv ℝ u_x z₀)) z₀ := by
    have hJ_x' : ContDiffAt ℝ ∞ J_x (u_x z₀) := hux_val ▸ hJ_x
    rw [← hux_val]
    exact (hJ_x'.differentiableAt (by simp)).hasFDerivAt.comp z₀
      (hu_x.differentiableAt (by simp)).hasFDerivAt
  have hd_dux_1 : HasFDerivAt (fun z => fderiv ℝ u_x z 1)
      ((fderiv ℝ (fderiv ℝ u_x) z₀).flip 1) z₀ := by
    simpa using hd_dux.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z₀)
  have hd_hol_R : HasFDerivAt (fun z => J_x (u_x z) (fderiv ℝ u_x z 1))
      ((J_x (u_x z₀)).comp ((fderiv ℝ (fderiv ℝ u_x) z₀).flip 1) +
        ((fderiv ℝ J_x y₀).comp (fderiv ℝ u_x z₀)).flip (fderiv ℝ u_x z₀ 1)) z₀ :=
    hd_Jx_ux.clm_apply hd_dux_1
  have hhol_deriv :
      (fderiv ℝ (fderiv ℝ u_x) z₀).flip Complex.I =
        (J_x (u_x z₀)).comp ((fderiv ℝ (fderiv ℝ u_x) z₀).flip 1) +
          ((fderiv ℝ J_x y₀).comp (fderiv ℝ u_x z₀)).flip (fderiv ℝ u_x z₀ 1) := by
    rw [← hd_hol_L.fderiv, ← hd_hol_R.fderiv]
    exact Filter.EventuallyEq.fderiv_eq heq_hol
  have hhol_vx := LinearMap.congr_fun (ContinuousLinearMap.coe_inj.mpr hhol_deriv) (v_x z₀)
  have hhol_vx' : fderiv ℝ (fderiv ℝ u_x) z₀ (v_x z₀) Complex.I =
      J (u x) (fderiv ℝ (fderiv ℝ u_x) z₀ (v_x z₀) 1) +
        fderiv ℝ J_x y₀ (fderiv ℝ u_x z₀ (v_x z₀)) (fderiv ℝ u_x z₀ 1) := by
    simpa [hux_val, hJx_val] using hhol_vx
  have hsym_ux : IsSymmSndFDerivAt ℝ u_x z₀ := hu_x.isSymmSndFDerivAt minSmoothness_two_le_infty
  have hD2_I : fderiv ℝ (fderiv ℝ u_x) z₀ Complex.I (v_x z₀) =
      J (u x) (fderiv ℝ (fderiv ℝ u_x) z₀ 1 (v_x z₀)) +
        fderiv ℝ J_x y₀ (mapDerivative u x (v x)) (mapDerivative u x 1) := by
    rw [hsym_ux Complex.I (v_x z₀), hhol_vx', hsym_ux (v_x z₀) 1]
    simp only [u_x, z₀, mapDerivative, hvx_val]
  -- Anticommute J(u x) and dJ_x(du(v x))
  have hanticomm :
      J (u x) (fderiv ℝ J_x y₀ (mapDerivative u x (v x)) (mapDerivative u x 1)) +
        fderiv ℝ J_x y₀ (mapDerivative u x (v x)) (J (u x) (mapDerivative u x 1)) = 0 := by
    have h := targetComplexCoordinates_anticomm J hJ.1 hJ.2
      ((chartAt E (u x)).map_source hux0)
      (hJ_x.of_le two_le_infty) (mapDerivative u x (v x)) (mapDerivative u x 1)
    simpa [J_x, y₀, hJx_val] using h
  have hcancel :
      fderiv ℝ (fderiv ℝ u_x) z₀ 1 (v_x z₀) +
        J (u x) (fderiv ℝ (fderiv ℝ u_x) z₀ Complex.I (v_x z₀)) +
        fderiv ℝ J_x y₀ (s x) (mapDerivative u x Complex.I) = 0 := by
    rw [hD2_I, map_add, hJ.1 (u x)]
    have hJ1 : J (u x) (mapDerivative u x 1) = mapDerivative u x Complex.I := by
      rw [← (hu.2 x).2 1, mul_one]
    have hsx_eq : s x = mapDerivative u x (v x) := rfl
    rw [hsx_eq]
    have hJ_comm := eq_neg_of_add_eq_zero_left hanticomm
    rw [hJ1] at hJ_comm
    rw [hJ_comm]
    abel
  simp only [mapDolbeault, domainDolbeault]
  have hdsx1 : fderiv ℝ s_x z₀ 1 =
      mapDerivative u x (fderiv ℝ v_x z₀ 1) + fderiv ℝ (fderiv ℝ u_x) z₀ 1 (v_x z₀) := by
    rw [hdsx]
    simp [mapDerivative, u_x, z₀]
  have hdsxI : fderiv ℝ s_x z₀ Complex.I =
      mapDerivative u x (fderiv ℝ v_x z₀ Complex.I) +
        fderiv ℝ (fderiv ℝ u_x) z₀ Complex.I (v_x z₀) := by
    rw [hdsx]
    simp [mapDerivative, u_x, z₀]
  change (2 : ℝ)⁻¹ • (fderiv ℝ s_x z₀ 1 + J (u x) (fderiv ℝ s_x z₀ Complex.I) +
      fderiv ℝ J_x y₀ (s x) (mapDerivative u x Complex.I)) =
    mapDerivative u x ((2 : ℝ)⁻¹ • (fderiv ℝ v_x z₀ 1 + Complex.I * fderiv ℝ v_x z₀ Complex.I))
  rw [hdsx1, hdsxI, map_add, map_smul, map_add, (hu.2 x).2]
  have hrearr :
      mapDerivative u x (fderiv ℝ v_x z₀ 1) + fderiv ℝ (fderiv ℝ u_x) z₀ 1 (v_x z₀) +
          (J (u x) (mapDerivative u x (fderiv ℝ v_x z₀ Complex.I)) +
            J (u x) (fderiv ℝ (fderiv ℝ u_x) z₀ Complex.I (v_x z₀))) +
          fderiv ℝ J_x y₀ (s x) (mapDerivative u x Complex.I) =
        (mapDerivative u x (fderiv ℝ v_x z₀ 1) +
          J (u x) (mapDerivative u x (fderiv ℝ v_x z₀ Complex.I))) +
          (fderiv ℝ (fderiv ℝ u_x) z₀ 1 (v_x z₀) +
            J (u x) (fderiv ℝ (fderiv ℝ u_x) z₀ Complex.I (v_x z₀)) +
            fderiv ℝ J_x y₀ (s x) (mapDerivative u x Complex.I)) := by
    abel
  rw [hrearr, hcancel, add_zero]

end SectionsAndOperators

end OMA.P_mo_234389

theorem OMA.solution : type_of% @OMA.S_mo_234389.main := by
  intro S X E _ _ _ _ _ _ _ _ _ _ _ _ _ _ k p J u _ hstab hJ hu
  let P₀ : Submodule ℝ (S → ℂ) := twistedSections p tangentCoordinates
  let P₁ : Submodule ℝ (S → ℂ) :=
    twistedSections p (formCoordinates tangentCoordinates (fun _ => OMA.S_mo_234389.timesI))
  let U₀ : Submodule ℝ (S → E) := smoothSections (pullbackCoordinates (E := E) u)
  let U₁ : Submodule ℝ (S → E) :=
    smoothSections (formCoordinates (pullbackCoordinates (E := E) u) (J ∘ u))
  let d : P₀ →ₗ[ℝ] P₁ :=
    { toFun := fun v => ⟨domainDolbeault v.val, OMA.P_mo_234389.d_mem_P1 v.2⟩
      map_add' := fun v₁ v₂ => by
        ext x
        change domainDolbeault (v₁ + v₂).val x = domainDolbeault v₁.val x + domainDolbeault v₂.val x
        simp only [domainDolbeault]
        have heq : localSection tangentCoordinates x (v₁ + v₂).val =
            localSection tangentCoordinates x v₁.val + localSection tangentCoordinates x v₂.val := by
          funext z
          simp [localSection]
        have hd1 : DifferentiableAt ℝ (localSection tangentCoordinates x v₁.val) (chartAt ℂ x x) :=
          (v₁.2.1 x).differentiableAt (by simp)
        have hd2 : DifferentiableAt ℝ (localSection tangentCoordinates x v₂.val) (chartAt ℂ x x) :=
          (v₂.2.1 x).differentiableAt (by simp)
        rw [heq, fderiv_add hd1 hd2]
        simp only [add_apply, Complex.real_smul]
        ring
      map_smul' := fun r v => by
        ext x
        change domainDolbeault (r • v).val x = r • domainDolbeault v.val x
        simp only [domainDolbeault]
        have heq : localSection tangentCoordinates x (r • v).val =
            r • localSection tangentCoordinates x v.val := by
          funext z
          simp [localSection, -Complex.real_smul]
        have hd1 : DifferentiableAt ℝ (localSection tangentCoordinates x v.val) (chartAt ℂ x x) :=
          (v.2.1 x).differentiableAt (by simp)
        rw [heq, fderiv_const_smul hd1 r]
        simp only [smul_apply, Complex.real_smul]
        ring }
  let D : U₀ →ₗ[ℝ] U₁ :=
    { toFun := fun s => ⟨mapDolbeault u J s.val, OMA.P_mo_234389.D_mem_U1 hJ hu s.2⟩
      map_add' := fun s₁ s₂ => by
        ext x
        change mapDolbeault u J (s₁ + s₂).val x = mapDolbeault u J s₁.val x + mapDolbeault u J s₂.val x
        simp only [mapDolbeault]
        have heq : localSection (pullbackCoordinates u) x (s₁ + s₂).val =
            localSection (pullbackCoordinates u) x s₁.val +
              localSection (pullbackCoordinates u) x s₂.val := by
          funext z
          simp [localSection]
        have hd1 : DifferentiableAt ℝ (localSection (pullbackCoordinates u) x s₁.val)
            (chartAt ℂ x x) := (s₁.2 x).differentiableAt (by simp)
        have hd2 : DifferentiableAt ℝ (localSection (pullbackCoordinates u) x s₂.val)
            (chartAt ℂ x x) := (s₂.2 x).differentiableAt (by simp)
        rw [heq, fderiv_add hd1 hd2]
        simp only [Submodule.coe_add, Pi.add_apply, add_apply, map_add,
          smul_add]
        abel
      map_smul' := fun r s => by
        ext x
        change mapDolbeault u J (r • s).val x = r • mapDolbeault u J s.val x
        simp only [mapDolbeault]
        have heq : localSection (pullbackCoordinates u) x (r • s).val =
            r • localSection (pullbackCoordinates u) x s.val := by
          funext z
          simp [localSection]
        have hd1 : DifferentiableAt ℝ (localSection (pullbackCoordinates u) x s.val)
            (chartAt ℂ x x) := (s.2 x).differentiableAt (by simp)
        rw [heq, fderiv_const_smul hd1 r]
        simp only [SetLike.val_smul, Pi.smul_apply, smul_apply, map_smul,
          smul_add, smul_comm (2 : ℝ)⁻¹ r] }
  have a_mem_U0 : ∀ {v : S → ℂ}, v ∈ smoothSections tangentCoordinates →
      (fun x => mapDerivative u x (v x)) ∈ U₀ := by
    intro v hv c
    have hc0 : c ∈ (chartAt ℂ c).source := mem_chart_source ℂ c
    have huc0 : u c ∈ (chartAt E (u c)).source := mem_chart_source E (u c)
    have hcont_u : ContinuousAt (u ∘ (chartAt ℂ c).symm) (chartAt ℂ c c) :=
      hu.1.continuousAt.comp (OMA.P_mo_234389.chart_symm_continuousAt hc0)
    have hu_eq : (u ∘ (chartAt ℂ c).symm) (chartAt ℂ c c) = u c := by
      simp [(chartAt ℂ c).left_inv hc0]
    have hev_uc : ∀ᶠ z in 𝓝 (chartAt ℂ c c),
        u ((chartAt ℂ c).symm z) ∈ (chartAt E (u c)).source :=
      hcont_u.preimage_mem_nhds
        ((chartAt E (u c)).open_source.mem_nhds (by simp [huc0]))
    have heq :
        localSection (pullbackCoordinates (E := E) u) c (fun x => mapDerivative u x (v x)) =ᶠ[𝓝 (chartAt ℂ c c)]
          fun z => fderiv ℝ (chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) z
            (localSection tangentCoordinates c v z) := by
      filter_upwards [OMA.P_mo_234389.chart_target_mem_nhds hc0, hev_uc] with z hzt hzuc
      let x := (chartAt ℂ c).symm z
      have hxc : x ∈ (chartAt ℂ c).source := (chartAt ℂ c).map_target hzt
      have hz_eq : z = chartAt ℂ c x := ((chartAt ℂ c).right_inv hzt).symm
      have hmd' := OMA.P_mo_234389.mapDerivative_in_chart_pullback u hu.1 (fun y => (hu.2 y).1) hxc hzuc
      simp only [localSection, pullbackCoordinates]
      rw [← ContinuousLinearMap.comp_apply (coordinateChange (u x) (u c) (u x)) (mapDerivative u x),
        hmd', ContinuousLinearMap.comp_apply, ← hz_eq]
    have hsmooth : ContDiffAt ℝ ∞
        (fun z => fderiv ℝ (chartAt E (u c) ∘ u ∘ (chartAt ℂ c).symm) z
          (localSection tangentCoordinates c v z)) (chartAt ℂ c c) :=
      ((hu.2 c).1.fderiv_right le_rfl).clm_apply (hv c)
    exact hsmooth.congr_of_eventuallyEq heq
  let a : P₀ →ₗ[ℝ] U₀ :=
    { toFun := fun v =>
        ⟨fun x => mapDerivative u x (v.val x), a_mem_U0 v.2.1⟩
      map_add' := fun v₁ v₂ => by ext x; simp
      map_smul' := fun r v => by
        ext x
        simp only [SetLike.val_smul, RingHom.id_apply, Pi.smul_apply, map_smul] }
  let b : P₁ →ₗ[ℝ] U₁ :=
    { toFun := fun η => ⟨fun x => mapDerivative u x (η.val x), OMA.P_mo_234389.b_mem_U1 hu η.2.1⟩
      map_add' := fun η₁ η₂ => by ext x; simp
      map_smul' := fun r η => by
        ext x
        simp only [SetLike.val_smul, RingHom.id_apply, Pi.smul_apply, map_smul] }
  have hcomm : D.comp a = b.comp d := by
    ext v x
    exact OMA.P_mo_234389.mapDolbeault_comp_mapDerivative hJ hu v.2.1 x
  have hd_inj : Function.Injective d := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply hstab
    intro x
    have := congrArg (fun (η : P₁) => η.val x) hv
    simpa [d] using this
  refine ⟨d, D, a, b, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    OMA.P_mo_234389.hasDeformationExactSequence_of_inj d D a b hcomm hd_inj⟩
