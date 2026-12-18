import OMAReductions.R_mo_410058_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped QuotientGroup

theorem OMA.solution : OMA.R_mo_410058_R1.H1 := by
  intro M _ _ _ x G _ _ _ _ _ _ _ hcomm
  haveI : IsMulCommutative G := hcomm
  let N := MulAction.stabilizer G x
  haveI : N.Normal := Subgroup.normal_of_isMulCommutative N
  let f : G ⧸ N → M := MulAction.ofQuotientStabilizer G x
  have hf : Function.Bijective f := by
    refine ⟨MulAction.injective_ofQuotientStabilizer G x, ?_⟩
    intro y
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G x y
    exact ⟨QuotientGroup.mk a, (MulAction.ofQuotientStabilizer_mk G x a).trans ha⟩
  have hq : IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ N) :=
    QuotientGroup.isOpenQuotientMap_mk
  have hc : f ∘ (QuotientGroup.mk : G → G ⧸ N) = fun a : G => a • x :=
    funext (MulAction.ofQuotientStabilizer_mk G x)
  have hfc : Continuous f := hq.continuous_comp_iff.mp (hc ▸ continuous_id.smul continuous_const)
  have hfo : IsOpenMap f :=
    IsOpenMap.of_comp hq.continuous hq.surjective (hc ▸ isOpenMap_smul_of_sigmaCompact x)
  let e : M ≃ₜ G ⧸ N := ((Equiv.ofBijective f hf).toHomeomorphOfContinuousOpen hfc hfo).symm
  letI : Group M := e.toEquiv.group
  let E : M ≃ₜ* G ⧸ N :=
    { e, e.toEquiv.mulEquiv with }
  exact ⟨inferInstance, E.isTopologicalGroup⟩
