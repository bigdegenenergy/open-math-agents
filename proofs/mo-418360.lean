import OMAStatements.S_mo_418360

open OMA.S_mo_418360

theorem OMA.solution : type_of% @OMA.S_mo_418360.main := by
  intro n R x D B₂ B₄ h2 h4 q
  have hB2 : ∀ i j, B₂ i j = -jacobi R x i j / 3 := fun i j => by linarith [h2 i j]
  have hsq : ∀ i, 9 * (B₂ * B₂) i i = ∑ j, jacobi R x i j * jacobi R x j i := by
    intro i
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hB2, hB2]
    ring
  have key : B₄.trace =
      ∑ i, ((∑ j, jacobi R x i j * jacobi R x j i) * (-1 / 45) + D i i * (-1 / 10)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := h4 i i
    have h' := hsq i
    show B₄ i i = _
    linarith
  rw [key, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hs : sharp R R x = ∑ i, ∑ j, jacobi R x i j * jacobi R x j i := rfl
  have hd : D.trace = ∑ i, D i i := rfl
  rw [hs, hd]
  constructor
  · intro h
    linarith
  · intro h
    rw [h]
    ring
