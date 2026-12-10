import OMAStatements.S_mo_62724

open OMA.S_mo_62724
open Polynomial MulAction

namespace OMA.P_mo_62724

set_option maxHeartbeats 1000000 in
lemma orbit_poly (L : Type*) [Field L] (H : Subgroup (L ≃+* L)) (x : L)
    (hf : (orbit H x).Finite) :
    ∃ p : (FixedPoints.subfield H L)[X], p.Monic ∧ p.Separable ∧
      (p.map (algebraMap (FixedPoints.subfield H L) L)).Splits ∧
      ∀ y : L, aeval y p = 0 ↔ y ∈ orbit H x := by
  classical
  letI : Fintype (orbit H x) := hf.fintype
  letI : Fintype (H ⧸ stabilizer H x) :=
    Fintype.ofEquiv _ (orbitEquivQuotientStabilizer H x)
  let f : H ⧸ stabilizer H x → L := ofQuotientStabilizer H x
  let q : L[X] := ∏ i, (X - C (f i))
  have hq (g : H) : g • q = q := by
    unfold q
    refine Finset.smul_prod'.trans ?_
    refine Fintype.prod_bijective _ (MulAction.bijective g) _ _ fun i ↦ ?_
    simp only [f, ofQuotientStabilizer_smul, smul_sub, Polynomial.smul_X, Polynomial.smul_C]
  let p := q.toSubring (FixedPoints.subfield H L).toSubring (fun _ hc g => by
    obtain ⟨n, _, hn⟩ := Polynomial.mem_coeffs_iff.mp hc
    rw [hn, ← Polynomial.coeff_smul, hq])
  have hmap : p.map (algebraMap (FixedPoints.subfield H L) L) = q := by
    rw [FixedPoints.coe_algebraMap, ← Subfield.toSubring_subtype_eq_subtype]
    exact Polynomial.map_toSubring _ _ _
  have hmon : q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · rw [← hmap] at hmon
    exact Polynomial.monic_map_iff.mp hmon
  · rw [← Polynomial.separable_map (algebraMap (FixedPoints.subfield H L) L), hmap]
    exact Polynomial.separable_prod_X_sub_C_iff.mpr (injective_ofQuotientStabilizer H x)
  · rw [hmap]
    exact Polynomial.Splits.prod fun _ _ => Polynomial.Splits.X_sub_C _
  · intro y
    rw [aeval_def, eval₂_eq_eval_map, hmap]
    change (∏ i, (X - C (f i))).eval y = 0 ↔ _
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero]
    constructor
    · rintro ⟨i, rfl⟩
      exact ofQuotientStabilizer_mem_orbit H x i
    · rintro ⟨g, hg⟩
      exact ⟨QuotientGroup.mk g, hg.symm⟩

end OMA.P_mo_62724

open OMA.P_mo_62724

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_62724.main := by
  classical
  intro L _ H hc
  let K := FixedPoints.subfield H L
  letI : TopologicalSpace L := ⊥
  letI : DiscreteTopology L := discreteTopology_bot L
  letI : TopologicalSpace (L ≃+* L) := pointwiseTopology L
  have heval (x : L) : Continuous (fun σ : L ≃+* L => σ x) :=
    (continuous_apply x).comp continuous_induced_dom
  have hfin (x : L) : (orbit H x).Finite := by
    have h := (hc.image (heval x)).finite_of_discrete
    convert h using 1
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g.val, g.property, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩
  have hint (x : L) : IsIntegral K x := by
    obtain ⟨p, hm, hs, hsp, hr⟩ := orbit_poly L H x (hfin x)
    exact ⟨p, hm, (hr x).mpr ⟨1, one_smul H x⟩⟩
  have hsep : Algebra.IsSeparable K L := ⟨fun x => by
    obtain ⟨p, hm, hs, hsp, hr⟩ := orbit_poly L H x (hfin x)
    exact hs.of_dvd (minpoly.dvd K x ((hr x).mpr ⟨1, one_smul H x⟩))⟩
  have hnorm : Normal K L := {
    isAlgebraic := fun x => (hint x).isAlgebraic
    splits' := fun x => by
      obtain ⟨p, hm, hs, hsp, hr⟩ := orbit_poly L H x (hfin x)
      exact hsp.of_dvd (map_ne_zero hm.ne_zero) (Polynomial.map_dvd _ (minpoly.dvd K x ((hr x).mpr ⟨1, one_smul H x⟩))) }
  refine ⟨{ to_isSeparable := hsep, to_normal := hnorm }, ?_⟩
  intro σ hσ
  let s : L ≃ₐ[K] L := AlgEquiv.ofRingEquiv (f := σ) (fun z => hσ z z.2)
  have hmatch (x : L) : ∃ g : H, g • x = σ x := by
    obtain ⟨p, hm, hs, hsp, hr⟩ := orbit_poly L H x (hfin x)
    have h0 : aeval x p = 0 := (hr x).mpr ⟨1, one_smul H x⟩
    have h1 : aeval (s x) p = 0 := by rw [aeval_algHom_apply s, h0, map_zero]
    exact (hr (σ x)).mp h1
  have hh := hc.inter_iInter_nonempty (fun x : L => {g : L ≃+* L | g x = σ x})
    (fun x => isClosed_singleton.preimage (heval x)) (fun u => by
    let E := IntermediateField.adjoin K (u : Set L)
    letI : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin (fun x _ => hint x)
    obtain ⟨a, ha⟩ := Field.exists_primitive_element K E
    have hE : IntermediateField.adjoin K {a.val} = E := by
      rw [← IntermediateField.lift_adjoin_simple K E a, ha, IntermediateField.lift_top]
    obtain ⟨g, hg⟩ := hmatch a.val
    let t : L ≃ₐ[K] L := MulSemiringAction.toAlgEquiv K L g
    have hEq : Set.EqOn t s (Algebra.adjoin K {a.val} : Set L) := by
      apply (AlgHom.eqOn_adjoin_iff (φ := t.toAlgHom) (ψ := s.toAlgHom)).mpr
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact hg
    have hEq' : Set.EqOn t s (E : Set L) := by
      rw [← hE]
      change Set.EqOn t s ((IntermediateField.adjoin K {a.val}).toSubalgebra : Set L)
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (hint a.val).isAlgebraic]
      exact hEq
    refine ⟨g.val, g.property, ?_⟩
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    intro x hx
    exact hEq' (IntermediateField.subset_adjoin K (u : Set L) hx))
  obtain ⟨g, hg, he⟩ := hh
  have : g = σ := by
    ext x
    exact Set.mem_iInter.mp he x
  rwa [← this]
