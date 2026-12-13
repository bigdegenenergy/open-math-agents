import OMAStatements.S_mo_264483
import Mathlib.Tactic.Ring

open OMA.S_mo_264483

theorem OMA.solution : type_of% @OMA.S_mo_264483.main := by
  intro R _
  have scale (A : Matrix (Fin 2) (Fin 2) R) (v w : Fin 2 → R) :
      areaForm (A.mulVec v) (A.mulVec w) = A.det * areaForm v w := by
    simp only [areaForm, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  refine ⟨scale, ?_, ?_⟩
  · intro A
    constructor
    · intro preserves
      let v : Fin 2 → R := fun i => if i = 0 then 1 else 0
      let w : Fin 2 → R := fun i => if i = 0 then 0 else 1
      have h : areaForm v w = 1 := by simp [areaForm, v, w]
      simpa only [scale, h, mul_one] using preserves v w
    · intro h v w
      rw [scale, h, one_mul]
  · intro A v w
    rw [scale, A.2, one_mul]
