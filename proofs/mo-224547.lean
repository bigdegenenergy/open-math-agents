import OMAStatements.S_mo_224547

open OMA.S_mo_224547
open Set Topology Filter
open scoped Manifold ContDiff

namespace OMA.P_mo_224547

private abbrev Circle := AddCircle (1 : ℝ)
private abbrev Integers := AddSubgroup.zmultiples (1 : ℝ)

private def circleProjection : ℝ →+ Circle := QuotientAddGroup.mk' Integers

private noncomputable def projection : ℂ →+ Torus :=
  (circleProjection.prodMap circleProjection).comp
    Complex.equivRealProdCLM.toLinearEquiv.toAddEquiv.toAddMonoidHom

private theorem projection_quotient : IsOpenQuotientMap projection := by
  have h := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isOpenQuotientMap
  exact (h.prodMap h).comp Complex.equivRealProdCLM.toHomeomorph.isOpenQuotientMap

private theorem projection_discrete : DiscreteTopology projection.ker := by
  let f (z : projection.ker) : Integers × Integers :=
    (⟨(z : ℂ).re, (QuotientAddGroup.eq_zero_iff _).mp (congrArg Prod.fst z.property)⟩,
     ⟨(z : ℂ).im, (QuotientAddGroup.eq_zero_iff _).mp (congrArg Prod.snd z.property)⟩)
  refine DiscreteTopology.of_continuous_injective (f := f) ?_ ?_
  · exact ((Complex.continuous_re.comp continuous_subtype_val).subtype_mk _).prodMk
      ((Complex.continuous_im.comp continuous_subtype_val).subtype_mk _)
  · intro x y h
    exact Subtype.ext (Complex.ext (congrArg (fun p => (p.1 : ℝ)) h)
      (congrArg (fun p => (p.2 : ℝ)) h))

private theorem projection_covering : IsAddQuotientCoveringMap projection projection.ker :=
  projection_quotient.isQuotientMap.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    (SetLike.isDiscrete_iff_discreteTopology.mpr projection_discrete)

private theorem projection_local : IsLocalHomeomorph projection :=
  projection_covering.isCoveringMap.isLocalHomeomorph

private noncomputable def localChart (z : ℂ) : OpenPartialHomeomorph Torus ℂ :=
  projection_local.localInverseAt z

private noncomputable def liftPoint : Torus → ℂ :=
  projection_quotient.surjective.hasRightInverse.choose

private theorem liftPoint_right : Function.RightInverse liftPoint projection :=
  projection_quotient.surjective.hasRightInverse.choose_spec

private noncomputable def torusCharts : ChartedSpace ℂ Torus where
  atlas := Set.range localChart
  chartAt x := localChart (liftPoint x)
  mem_chart_source x := by
    have h : projection (liftPoint x) ∈ (localChart (liftPoint x)).source :=
      projection_local.apply_self_mem_localInverseAt_source
    rwa [liftPoint_right x] at h
  chart_mem_atlas x := ⟨liftPoint x, rfl⟩

private theorem analyticLift {U : Set ℂ} {f g : ℂ → ℂ}
    (hc : ContinuousOn f U) (hg : ContDiff ℂ ω g)
    (h : ∀ z ∈ U, projection (f z) = projection (g z)) :
    ContDiffOn ℂ ω f U := by
  letI := projection_discrete
  let d (z : U) : projection.ker :=
    ⟨f z - g z, by change projection (f z - g z) = 0; rw [map_sub, h _ z.property, sub_self]⟩
  have hd : Continuous d :=
    ((continuousOn_iff_continuous_domRestrict.mp hc).sub
      (hg.continuous.comp continuous_subtype_val)).subtype_mk _
  have hd' : IsLocallyConstant d := (IsLocallyConstant.iff_continuous d).mpr hd
  intro x hx
  let c := f x - g x
  have he : ∀ᶠ y in 𝓝[U] x, f y - g y = c := by
    rw [nhdsWithin_eq_map_subtype_coe hx, Filter.eventually_map]
    exact (hd'.eventually_eq ⟨x, hx⟩).mono fun _ he => congrArg Subtype.val he
  have hf : f =ᶠ[𝓝[U] x] fun y => g y + c :=
    he.mono fun y hy => by dsimp [c] at hy ⊢; linear_combination hy
  exact (hg.add contDiff_const).contDiffWithinAt.congr_of_eventuallyEq_of_mem hf hx

private theorem torusManifold : @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) ω Torus _ torusCharts := by
  letI := torusCharts
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := he'
  let f := (localChart a).symm.trans (localChart b)
  change ContDiffOn ℂ ω (id ∘ f ∘ id) (id ⁻¹' f.source ∩ Set.range id)
  simp only [Function.id_comp, Function.comp_id, Set.preimage_id_eq, Set.range_id, Set.inter_univ]
  refine analyticLift f.continuousOn (g := id) contDiff_id ?_
  intro z hz
  have hz' : projection z ∈ (localChart b).source := by
    rw [OpenPartialHomeomorph.trans_source] at hz
    simpa [localChart] using hz.2
  simpa [f, localChart, OpenPartialHomeomorph.trans_apply] using
    projection_local.apply_localInverseAt_of_mem (x := b) hz'

private theorem doubling_covering : IsAddQuotientCoveringMap doubling doubling.ker := by
  have h := (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isOpenQuotientMap
  have hq : IsQuotientMap doubling := (h.prodMap h).isQuotientMap
  have hfinite : {x : Circle | 2 • x = 0}.Finite := AddCircle.finite_torsion (1 : ℝ) (by decide)
  apply hq.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
  apply Set.Finite.isDiscrete
  exact (hfinite.prod hfinite).subset fun x hx =>
    ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩

private theorem doubling_analytic :
    letI := torusCharts
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω doubling := by
  letI := torusCharts
  letI := torusManifold
  rw [contMDiff_iff]
  refine ⟨doubling_covering.continuous, fun x y => ?_⟩
  let e := localChart (liftPoint x)
  let e' := localChart (liftPoint y)
  let U := e.target ∩ e.symm ⁻¹' doubling ⁻¹' e'.source
  have ht : (extChartAt 𝓘(ℂ) x).target = e.target := by
    change (e.extend 𝓘(ℂ)).target = e.target
    rw [OpenPartialHomeomorph.extend_target']
    simp [modelWithCornersSelf_coe]
  rw [ht, extChartAt_source]
  change ContDiffOn ℂ ω (fun z => e' (doubling (e.symm z))) U
  have hcont : ContinuousOn (fun z => e' (doubling (e.symm z))) U :=
    e'.continuousOn.comp
      (doubling_covering.continuous.comp_continuousOn (e.symm.continuousOn.mono inter_subset_left))
      (fun _ hz => hz.2)
  refine analyticLift hcont (g := fun z => z + z) (contDiff_id.add contDiff_id) ?_
  intro z hz
  have he : e.symm z = projection z := congrFun (projection_local.localInverseAt_symm _) z
  calc
    projection (e' (doubling (e.symm z))) = doubling (e.symm z) :=
      projection_local.apply_localInverseAt_of_mem hz.2
    _ = projection (z + z) := by
      rw [he, map_add]
      simp [doubling, two_nsmul]

private theorem doubling_finite : Finite doubling.ker := by
  have hfinite : {x : Circle | 2 • x = 0}.Finite := AddCircle.finite_torsion (1 : ℝ) (by decide)
  exact ((hfinite.prod hfinite).subset
    (show (doubling.ker : Set Torus) ⊆ _ from fun _ hx =>
      ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩)).to_subtype

private theorem doubling_not_injective : ¬ Function.Injective doubling := by
  let a : Circle := ((1 : ℝ) / 2 : ℝ)
  have ha : addOrderOf a = 2 := AddCircle.addOrderOf_period_div (by decide)
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at ha
    omega
  have ha2 : 2 • a = 0 := ha ▸ addOrderOf_nsmul_eq_zero a
  intro h
  have h' : doubling (a, 0) = doubling 0 := by
    change (2 • a, 2 • (0 : Circle)) = (2 • (0 : Circle), 2 • (0 : Circle))
    simp [ha2]
  exact ha0 (congrArg Prod.fst (h h'))

private theorem no_section : ¬ ∃ t : Torus → Torus,
    Continuous t ∧ Function.RightInverse t doubling := by
  rintro ⟨t, ht, hr⟩
  have h : t ∘ doubling = id :=
    doubling_covering.isCoveringMap.eq_of_comp_eq (ht.comp doubling_covering.continuous)
      continuous_id (funext fun x => hr (doubling x)) (t 0) (congrArg t (hr 0))
  exact doubling_not_injective (Function.LeftInverse.injective (fun x => congrFun h x))

end OMA.P_mo_224547

theorem OMA.solution : type_of% @OMA.S_mo_224547.main := by
  open OMA.P_mo_224547 in
  letI : LieRing ZeroLieSpace := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ ZeroLieSpace := LieAlgebra.ofAssociativeAlgebra
  letI := torusCharts
  refine ⟨torusCharts, torusManifold, inferInstance, doubling_analytic,
    doubling_covering, doubling_finite, ?_, ?_, no_section⟩
  · have : Subsingleton (LieIdeal ℂ ZeroLieSpace) := ⟨fun A B => by
      ext x
      have hx : x = 0 := Subsingleton.elim _ _
      rw [hx]
      exact iff_of_true A.zero_mem B.zero_mem⟩
    have noAtoms : ∀ I : LieIdeal ℂ ZeroLieSpace, ¬ IsAtom I :=
      fun I hI => hI.1 (Subsingleton.elim I ⊥)
    have hempty : {I : LieIdeal ℂ ZeroLieSpace | IsAtom I} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr noAtoms
    refine ⟨Subsingleton.elim _ _, ?_, fun I hI => (noAtoms I hI).elim⟩
    rw [hempty]
    exact sSupIndep_empty
  · obtain ⟨a, ha⟩ := LieAlgebra.exists_isRegular ℂ ZeroLieSpace
    exact ⟨fun _ => a, contMDiff_const, fun _ => ha⟩
