import OMAStatements.S_mo_300954
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

open OMA.S_mo_300954
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_300954.main := by
  intro n m A hm hA
  let e := (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ]
    Module.End ℂ (Fin n → ℂ))
  have hpow : A.toLin' ^ m = 1 := by
    change (e A) ^ m = 1
    rw [← map_pow, hA, map_one]
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have hsep : (X ^ m - 1 : ℂ[X]).Separable :=
    X_pow_sub_one_separable_iff.mpr (Nat.cast_ne_zero.mpr hm0)
  have hdvd : minpoly ℂ A ∣ (X ^ m - 1 : ℂ[X]) := by
    apply minpoly.dvd
    simp [hA]
  refine ⟨?_, ⟨hdvd, (hsep.of_dvd hdvd).squarefree⟩, ?_⟩
  · intro μ v hv hAv
    have he : Module.End.HasEigenvector A.toLin' μ v :=
      ⟨Module.End.mem_eigenspace_iff.mpr hAv, hv⟩
    have hμv := he.pow_apply m
    rw [hpow] at hμv
    have hμ : μ ^ m = 1 := smul_left_injective ℂ hv (by simpa using hμv.symm)
    exact ⟨hμ, Complex.norm_eq_one_of_pow_eq_one hμ hm0⟩
  · apply Module.End.IsSemisimple.iSup_eigenspace_eq_top
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree
    simp [hpow]
