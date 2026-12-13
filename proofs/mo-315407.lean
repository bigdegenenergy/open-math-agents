import OMAStatements.S_mo_315407

open OMA.S_mo_315407

namespace OMA.P_mo_315407

lemma lift_symm_apply {k M A : Type} [CommRing k] [AddCommGroup M] [Module k M]
    [CommRing A] [Algebra k A] (f : SymmetricAlgebra k M →ₐ[k] A) (x : M) :
    SymmetricAlgebra.lift.symm f x = f (SymmetricAlgebra.ι k M x) := by
  simpa only [SymmetricAlgebra.lift_ι_apply] using
    DFunLike.congr_fun (SymmetricAlgebra.lift.apply_symm_apply f) (SymmetricAlgebra.ι k M x)

end OMA.P_mo_315407

theorem OMA.solution : type_of% @OMA.S_mo_315407.main := by
  intro k hk
  refine ⟨fun {_ _} _ _ _ _ => SymmetricAlgebra.lift.symm, ?_, ?_⟩
  · intro M A B hM mM hA aA hB aB f ψ
    apply LinearMap.ext
    intro x
    simp only [OMA.P_mo_315407.lift_symm_apply, LinearMap.comp_apply, AlgHom.comp_apply,
      AlgHom.toLinearMap_apply]
  · intro M M' A hM mM hM' mM' hA aA f g
    apply LinearMap.ext
    intro x
    simp only [OMA.P_mo_315407.lift_symm_apply, LinearMap.comp_apply, AlgHom.comp_apply,
      symMap, SymmetricAlgebra.lift_ι_apply]
