import OMAStatements.S_mo_103107

open OMA.S_mo_103107

theorem OMA.solution : type_of% @OMA.S_mo_103107.main := by
  intro k G _ _ _ T hT h x
  classical
  have vanish (g : G) (hg : g ≠ 1) : T g = 0 := by
    have hd := hT (fun a => if a = g then (1 : k) else 0) g
    simpa [Ne.symm hg] using hd
  have eval (y : MonoidAlgebra k G) : Tlin T y = y.coeff 1 * T 1 := by
    unfold Tlin
    refine Finset.sum_eq_single 1 (fun g _ hg => ?_) (by simp)
    simp [vanish g hg]
  rw [eval, eval]
  unfold ad eps
  simp [Finsupp.sum_apply, mul_assoc, Finset.sum_mul]
