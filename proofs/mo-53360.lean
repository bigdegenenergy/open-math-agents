import OMAStatements.S_mo_53360

open Set Filter TopologicalSpace
open scoped Topology

namespace OMA.P_mo_53360

open OMA.S_mo_53360

variable {U : Set ℂ}

lemma extendMap_apply (f : C(U, ℂ)) {z : ℂ} (hz : z ∈ U) :
    extendMap f z = f ⟨z, hz⟩ := by
  simp [extendMap, hz]

lemma locallyUniformlyOn_extendMap {ι : Type} {p : Filter ι} {F : ι → C(U, ℂ)}
    {f : C(U, ℂ)} (hU : IsOpen U) (h : Tendsto F p (𝓝 f)) :
    TendstoLocallyUniformlyOn (fun i => extendMap (F i)) (extendMap f) p U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  have hK' : IsCompact (Subtype.val ⁻¹' K : Set U) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
      (fun z hz => ⟨⟨z, hKU hz⟩, rfl⟩)
  have hconv := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h _ hK'
  intro V hV
  filter_upwards [hconv V hV] with i hi
  intro z hz
  simpa [extendMap_apply, hKU hz] using hi ⟨z, hKU hz⟩ hz

lemma holomorphic_closed (hU : IsOpen U) :
    IsClosed (Holomorphic U : Set C(U, ℂ)) := by
  refine isClosed_of_closure_subset (fun f hf => ?_)
  let := mem_closure_iff_nhdsWithin_neBot.mp hf
  have hconv : Tendsto (id : C(U, ℂ) → C(U, ℂ)) (𝓝[Holomorphic U] f) (𝓝 f) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  exact (locallyUniformlyOn_extendMap hU hconv).differentiableOn
    (eventually_nhdsWithin_of_forall fun _ hg => hg) hU

lemma hasDerivAt_extendMap (hU : IsOpen U) (f : Holomorphic U) (z : U) :
    HasDerivAt (extendMap f.val) (deriv (extendMap f.val) z) z :=
  (DifferentiableOn.differentiableAt f.property (hU.mem_nhds z.property)).hasDerivAt

lemma deriv_affine (hU : IsOpen U) (f g : Holomorphic U) (a : ℂ) (z : U) :
    deriv (extendMap (f + a • g).val) z =
      deriv (extendMap f.val) z + a * deriv (extendMap g.val) z := by
  have hd := (hasDerivAt_extendMap hU f z).add ((hasDerivAt_extendMap hU g z).const_mul a)
  apply (hd.congr_of_eventuallyEq ?_).deriv
  filter_upwards [hU.mem_nhds z.property] with w hw
  simp [extendMap_apply, hw, smul_eq_mul]

lemma affine_iff (hU : IsOpen U) (hconn : IsPreconnected U)
    (f g : Holomorphic U) (hf : f ∈ Conformal U) :
    (∀ a : ℂ, f + a • g ∈ Conformal U) ↔ ∃ c : ℂ, ∀ z : U, g.val z = c := by
  constructor
  · intro h
    have hzero : U.EqOn (deriv (extendMap g.val)) 0 := by
      intro z hz
      change deriv (extendMap g.val) z = 0
      by_contra hne
      let a := -deriv (extendMap f.val) z / deriv (extendMap g.val) z
      have ha := h a ⟨z, hz⟩
      rw [deriv_affine hU] at ha
      apply ha
      dsimp [a]
      rw [div_mul_cancel₀ _ hne, add_neg_cancel]
    obtain ⟨c, hc⟩ := hU.exists_is_const_of_deriv_eq_zero hconn g.property hzero
    exact ⟨c, fun z => by simpa [extendMap_apply, z.property] using hc z z.property⟩
  · rintro ⟨c, hc⟩ a z
    have hg : HasDerivAt (extendMap g.val) 0 (z : ℂ) := by
      refine (hasDerivAt_const (x := (z : ℂ)) c).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds z.property] with w hw
      simpa [extendMap_apply, hw] using hc ⟨w, hw⟩
    show deriv (extendMap (f + a • g).val) z ≠ 0
    rw [deriv_affine hU, hg.deriv, mul_zero, add_zero]
    exact hf z

lemma conformal_not_closed (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ IsClosed (Conformal U) := by
  let ident : Holomorphic U :=
    ⟨⟨Subtype.val, continuous_subtype_val⟩, differentiableOn_id.congr (by
      intro z hz
      simp [extendMap_apply, hz])⟩
  have hid (z : U) : HasDerivAt (extendMap ident.val) 1 (z : ℂ) := by
    refine (hasDerivAt_id' (x := (z : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds z.property] with w hw
    simp [extendMap_apply, hw, ident]
  have hderiv (a : ℂ) (z : U) : HasDerivAt (extendMap (a • ident).val) a (z : ℂ) := by
    have hd := (hid z).const_mul a
    rw [mul_one] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds z.property] with w hw
    simp [extendMap_apply, hw, smul_eq_mul]
  intro hclosed
  have hcont : Continuous (fun a : ℂ => a • ident) := continuous_id.smul continuous_const
  have ht : Tendsto (fun a : ℂ => a • ident) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa only [zero_smul] using (hcont.continuousWithinAt
      (s := {(0 : ℂ)}ᶜ) (x := (0 : ℂ))).tendsto
  have hmem : (0 : Holomorphic U) ∈ Conformal U :=
    hclosed.mem_of_tendsto ht (eventually_nhdsWithin_of_forall fun a ha z => by
      show deriv (extendMap (a • ident).val) z ≠ 0
      simpa only [(hderiv a z).deriv] using (show a ≠ 0 by simpa using ha))
  obtain ⟨z, hz⟩ := hne
  have hd0 := (hderiv 0 ⟨z, hz⟩).deriv
  rw [zero_smul] at hd0
  exact hmem ⟨z, hz⟩ hd0

end OMA.P_mo_53360

open OMA.S_mo_53360 OMA.P_mo_53360

theorem OMA.solution : type_of% @OMA.S_mo_53360.main := by
  constructor
  · intro U hU
    let : LocallyCompactSpace U := hU.locallyCompactSpace
    have hm : MetrizableSpace (Holomorphic U : Set C(U, ℂ)) := inferInstance
    exact ⟨(holomorphic_closed hU).completeSpace_coe, hm,
      inferInstance, inferInstance, inferInstance⟩
  · intro U hU hconn
    exact ⟨conformal_not_closed hU hconn.nonempty,
      fun f hf g => affine_iff hU hconn.isPreconnected f g hf⟩
