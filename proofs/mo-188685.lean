import OMAStatements.S_mo_188685
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open OMA.S_mo_188685 MvPolynomial

namespace OMA.P_mo_188685

variable {R : Type} [CommRing R]

theorem subst_X (M : Matrix (Fin 2) (Fin 2) R) (i : Fin 2) :
    matSubst M (X i) = C (M i 0) * X 0 + C (M i 1) * X 1 := by
  fin_cases i <;> simp [matSubst]

theorem subst_C (M : Matrix (Fin 2) (Fin 2) R) (r : R) :
    matSubst M (C r) = C r := by
  simpa only [MvPolynomial.algebraMap_eq] using (matSubst M).commutes r

end OMA.P_mo_188685

open OMA.P_mo_188685

theorem OMA.solution : type_of% @OMA.S_mo_188685.main := by
  intro R _
  refine ⟨?_, ?_, ?_⟩
  · intro M d P h
    have hX (i : Fin 2) : (matSubst M (X i)).IsHomogeneous 1 := by
      rw [subst_X]
      apply IsHomogeneous.add
      · simpa only [zero_add] using (isHomogeneous_C _ (M i 0)).mul (isHomogeneous_X R (0 : Fin 2))
      · simpa only [zero_add] using (isHomogeneous_C _ (M i 1)).mul (isHomogeneous_X R (1 : Fin 2))
    unfold matSubst at hX ⊢
    simp only [aeval_X] at hX
    simpa only [one_mul] using h.aeval _ hX
  · intro P
    have hid : matSubst (1 : Matrix (Fin 2) (Fin 2) R) = AlgHom.id R _ := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [subst_X]
      fin_cases i <;> simp [Matrix.one_apply]
    exact DFunLike.congr_fun hid P
  · intro M N P
    have hcomp : matSubst (M * N) = (matSubst N).comp (matSubst M) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, subst_X, map_add, map_mul, subst_C,
        Matrix.mul_apply, Fin.sum_univ_two]
      ring
    exact DFunLike.congr_fun hcomp P
