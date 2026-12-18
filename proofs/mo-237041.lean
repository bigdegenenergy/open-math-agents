import OMAStatements.S_mo_237041

open OMA.S_mo_237041

theorem OMA.solution : type_of% @OMA.S_mo_237041.main := by
  intro n m t
  have h : (fun (i : Fin n) (j : Fin m) => t ^ (i.val + j.val) :
      Matrix (Fin n) (Fin m) ℚ) =
      Matrix.vecMulVec (fun i : Fin n => t ^ i.val) (fun j : Fin m => t ^ j.val) := by
    ext i j
    change t ^ (i.val + j.val) = t ^ i.val * t ^ j.val
    exact pow_add t i.val j.val
  rw [h]
  exact Matrix.rank_vecMulVec_le _ _
