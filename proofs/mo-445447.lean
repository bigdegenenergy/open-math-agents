import OMAStatements.S_mo_445447

namespace OMA.P_mo_445447

open AlgebraicGeometry CategoryTheory Set TopologicalSpace Topology
open scoped AlgebraicGeometry

open OMA.S_mo_445447

universe u

private theorem separatingPoint (e : Example.{u}) :
    ∃ c : e.C, e.f (e.i c) ≠ e.x ∧ e.i c ∉ range e.j := by
  classical
  let := e.closedC
  let := e.closedD
  obtain ⟨p, hp⟩ := e.meetsC.1
  have hpC : p ∈ range e.i ∩ e.E₁ := hp.symm ▸ mem_singleton p
  obtain ⟨c₀, hc₀⟩ := hpC.1
  have hpD : e.i c₀ ∉ range e.j := by
    intro hj
    exact (Set.disjoint_left.mp
      (e.meetsD.2 e.E₁ e.component₁ e.distinct)) hj (by simpa only [hc₀] using hpC.2)
  let P := irreducibleComponent c₀
  have hP : P ∈ irreducibleComponents e.C := irreducibleComponent_mem_irreducibleComponents c₀
  have hc₀P : c₀ ∈ P := mem_irreducibleComponent
  have hPnot : ¬ P ⊆ e.i ⁻¹' fiberSet e.f e.x := by
    intro hsub
    let g : P → fiberSet e.f e.x := fun z => ⟨e.i z, hsub z.property⟩
    have hg : Continuous g :=
      (e.i.continuous.comp continuous_subtype_val).subtype_mk _
    let : IrreducibleSpace P := Subtype.irreducibleSpace hP.1
    have hgirr : IsIrreducible (range g) := by
      rw [← image_univ]
      exact (IrreducibleSpace.isIrreducible_univ P).image g hg.continuousOn
    obtain ⟨Z, hZ, hgZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hgirr
    let F : Set e.Y := Subtype.val '' Z
    have hF : FiberComponent e.f e.x F := ⟨Z, hZ, rfl⟩
    have hPF (z : P) : e.i z ∈ F :=
      ⟨g z, hgZ (mem_range_self z), rfl⟩
    have hFE : F = e.E₁ := by
      by_contra hne
      exact (Set.disjoint_left.mp (e.meetsC.2 F hF hne)) (mem_range_self c₀)
        (hPF ⟨c₀, hc₀P⟩)
    have hall (z : P) : e.i z = p := by
      have hz : e.i z ∈ range e.i ∩ e.E₁ := ⟨mem_range_self z.val, hFE ▸ hPF z⟩
      rwa [hp, mem_singleton_iff] at hz
    let : Subsingleton P :=
      ⟨fun a b => Subtype.ext (e.i.isClosedEmbedding.injective ((hall a).trans (hall b).symm))⟩
    let : DiscreteTopology P := Subsingleton.discreteTopology
    have hdim := topologicalKrullDim_zero_of_discreteTopology P
    rw [e.dimC P hP] at hdim
    exact (not_le_of_gt zero_lt_one) hdim
  by_contra h
  have hcover : P ⊆ (e.i ⁻¹' fiberSet e.f e.x) ∪ (e.i ⁻¹' range e.j) := by
    intro c _
    by_contra hc
    apply h
    exact ⟨c, fun hfx => hc (Or.inl hfx), fun hj => hc (Or.inr hj)⟩
  have hclosed : IsClosed (e.i ⁻¹' fiberSet e.f e.x) :=
    (e.closedPoint.preimage e.f.continuous).preimage e.i.continuous
  have hclosed' : IsClosed (e.i ⁻¹' range e.j) :=
    e.j.isClosedEmbedding.isClosed_range.preimage e.i.continuous
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp hP.1.isPreirreducible
      _ _ hclosed hclosed' hcover with H | H
  · exact hPnot H
  · exact hpD (H hc₀P)

private theorem injectiveOffPoint {X Y : Scheme.{u}} {f : Y ⟶ X} {x : X}
    (hx : IsClosed ({x} : Set X))
    (hf : IsIso (f ∣_ (⟨{x}ᶜ, hx.isOpen_compl⟩ : X.Opens)))
    {a b : Y} (ha : f a ≠ x) (hab : f a = f b) : a = b := by
  let U : X.Opens := ⟨{x}ᶜ, hx.isOpen_compl⟩
  let : IsIso (f ∣_ U) := hf
  let a' : f ⁻¹ᵁ U := ⟨a, ha⟩
  let b' : f ⁻¹ᵁ U := ⟨b, by
    change f b ≠ x
    rwa [← hab]⟩
  have hEq : (f ∣_ U) a' = (f ∣_ U) b' := by
    apply Subtype.ext
    exact (morphismRestrict_base_coe f U a').trans
      (hab.trans (morphismRestrict_base_coe f U b').symm)
  exact congrArg Subtype.val ((f ∣_ U).homeomorph.injective hEq)

noncomputable local instance (X : Scheme.{u}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard _

private theorem nonisomorphic (e : Example.{u}) : False := by
  let := e.proper
  let := e.closedD
  obtain ⟨c, hc, hcD⟩ := separatingPoint e
  have hcImage : e.f (e.i c) ∉ range (e.j ≫ e.f) := by
    rintro ⟨d, hd⟩
    have heq : e.i c = e.j d :=
      injectiveOffPoint e.closedPoint e.away hc
        (by simpa only [Scheme.Hom.comp_apply] using hd.symm)
    exact hcD ⟨d, heq.symm⟩
  let U : e.X.Opens :=
    ⟨(range (e.j ≫ e.f))ᶜ, (e.j ≫ e.f).isClosedMap.isClosed_range.isOpen_compl⟩
  have hC : Nonempty ((e.i ≫ e.f) ⁻¹ᵁ U : e.C.Opens) := ⟨⟨c, hcImage⟩⟩
  have hD : (e.j ≫ e.f) ⁻¹ᵁ U = ⊥ := by
    apply bot_unique
    intro d hd
    exact hd (mem_range_self d)
  obtain ⟨iso⟩ := e.iso
  let fullIso : (DerivedCategory.singleFunctor e.X.Modules 0).obj
        (pushedStructure (e.i ≫ e.f)) ≅
      (DerivedCategory.singleFunctor e.X.Modules 0).obj
        (pushedStructure (e.j ≫ e.f)) :=
    DerivedCategory.Bounded.ι.mapIso iso
  let modIso := (DerivedCategory.singleFunctor e.X.Modules 0).preimageIso fullIso
  let secIso := ((Scheme.Modules.toPresheaf e.X).mapIso modIso).app (Opposite.op U)
  let equiv := ((forget AddCommGrpCat).mapIso secIso).toEquiv
  change Γ(e.C, (e.i ≫ e.f) ⁻¹ᵁ U) ≃ Γ(e.D, (e.j ≫ e.f) ⁻¹ᵁ U) at equiv
  let : Subsingleton Γ(e.D, (e.j ≫ e.f) ⁻¹ᵁ U) := by
    rw [hD]
    infer_instance
  let : Nonempty ((e.i ≫ e.f) ⁻¹ᵁ U : e.C.Opens) := hC
  let : Subsingleton Γ(e.C, (e.i ≫ e.f) ⁻¹ᵁ U) := equiv.subsingleton
  exact false_of_nontrivial_of_subsingleton Γ(e.C, (e.i ≫ e.f) ⁻¹ᵁ U)

end OMA.P_mo_445447

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445447.main) := by
  rintro ⟨e⟩
  exact OMA.P_mo_445447.nonisomorphic e
