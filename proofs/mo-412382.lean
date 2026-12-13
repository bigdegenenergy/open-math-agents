import OMAStatements.S_mo_412382
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Module.Torsion.Field

open OMA.S_mo_412382

theorem OMA.solution : type_of% @OMA.S_mo_412382.main := by
  intro K _ a b
  let A : Matrix (Fin 2) (Fin 2) K := ![a, b]
  have hRange : Set.range A = ({a, b} : Set (Fin 2 → K)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [A]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hCard : Fintype.card (Fin 2) = Module.finrank K (Fin 2 → K) :=
    (Module.finrank_fintype_fun_eq_card K).symm
  have hSpan : Submodule.span K ({a, b} : Set (Fin 2 → K)) = ⊤ ↔
      LinearIndependent K A := by
    rw [← hRange]
    exact ⟨fun h => linearIndependent_of_top_le_span_of_card_eq_finrank h.ge hCard,
      fun h => h.span_eq_top_of_card_eq_finrank hCard⟩
  have hWedge : ExteriorAlgebra.ιMulti K 2 A =
      ExteriorAlgebra.ι K a * ExteriorAlgebra.ι K b := by
    simp [ExteriorAlgebra.ιMulti_succ_apply, A, Matrix.vecTail]
  have hDet : A.det = a 0 * b 1 - a 1 * b 0 := by
    rw [Matrix.det_fin_two]
    rfl
  let f : ∀ n, (Fin 2 → K) [⋀^Fin n]→ₗ[K] K :=
    fun n => if h : n = 2 then by
      subst n
      exact Matrix.detRowAlternating
    else 0
  have hEval : ExteriorAlgebra.liftAlternating f (ExteriorAlgebra.ιMulti K 2 A) =
      A.det := by
    rw [ExteriorAlgebra.liftAlternating_apply_ιMulti]
    simp only [f, dif_pos rfl]
    rfl
  have hIndDet : LinearIndependent K A ↔ A.det ≠ 0 :=
    ⟨fun h => ((Matrix.isUnit_iff_isUnit_det A).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero,
      Matrix.linearIndependent_rows_of_det_ne_zero⟩
  have hInd : LinearIndependent K A ↔ ExteriorAlgebra.ιMulti K 2 A ≠ 0 := by
    constructor
    · intro h hZero
      apply hIndDet.mp h
      rw [← hEval, hZero, map_zero]
    · intro h
      by_contra hDep
      exact h ((ExteriorAlgebra.ιMulti K 2).map_linearDependent A hDep)
  rw [← hWedge, ← hDet]
  exact ⟨hSpan.trans hInd, hInd.symm.trans hIndDet⟩
