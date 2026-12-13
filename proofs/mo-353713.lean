import OMAStatements.S_mo_353713
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open OMA.S_mo_353713

theorem OMA.solution : type_of% @OMA.S_mo_353713.main := by
  intro F _ n u v hu hv
  let eu := LinearEquiv.toSpanNonzeroSingleton F (Fin n → F) u hu
  let ev := LinearEquiv.toSpanNonzeroSingleton F (Fin n → F) v hv
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (eu.symm.trans ev)
  have heq := hg (eu 1)
  change ((ev (eu.symm (eu 1)) : Submodule.span F ({v} : Set (Fin n → F))) :
    Fin n → F) = g (eu 1 : Fin n → F) at heq
  rw [LinearEquiv.symm_apply_apply] at heq
  have hgu : g u = v := by
    simpa [eu, ev] using heq.symm
  let U := LinearMap.GeneralLinearGroup.ofLinearEquiv g
  let M := Matrix.GeneralLinearGroup.toLin.symm U
  refine ⟨M, ?_⟩
  change Matrix.mulVecLin (↑M : Matrix (Fin n) (Fin n) F) u = v
  rw [← Matrix.GeneralLinearGroup.toLin_apply]
  have hM : Matrix.GeneralLinearGroup.toLin M = U :=
    Matrix.GeneralLinearGroup.toLin.apply_symm_apply U
  rw [hM]
  exact hgu
