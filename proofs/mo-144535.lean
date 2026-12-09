import OMAStatements.S_mo_144535

open OMA.S_mo_144535

theorem OMA.solution : type_of% @OMA.S_mo_144535.main := by
  intro R _ I n g h hg hh
  let G : Matrix (Fin n) (Fin n) R := g
  let H : Matrix (Fin n) (Fin n) R := h
  let U : Matrix (Fin n) (Fin n) R := ↑(g⁻¹ : Matrix.SpecialLinearGroup (Fin n) R)
  let V : Matrix (Fin n) (Fin n) R := ↑(h⁻¹ : Matrix.SpecialLinearGroup (Fin n) R)
  have hGU : G * U = 1 := by
    change (↑g : Matrix (Fin n) (Fin n) R) * (↑(g⁻¹ : Matrix.SpecialLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one]
  have hHV : H * V = 1 := by
    change (↑h : Matrix (Fin n) (Fin n) R) * (↑(h⁻¹ : Matrix.SpecialLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one]
  have pair_mem (A B : Matrix (Fin n) (Fin n) R)
      (ha : ∀ i j, A i j ∈ I) (hb : ∀ i j, B i j ∈ I) :
      ∀ i j, (A * B) i j ∈ I ^ 2 := by
    intro i j
    rw [Matrix.mul_apply, pow_two]
    exact (I * I).sum_mem fun k _ => Ideal.mul_mem_mul (ha i k) (hb k j)
  have right_mem (A B : Matrix (Fin n) (Fin n) R)
      (ha : ∀ i j, A i j ∈ I ^ 2) :
      ∀ i j, (A * B) i j ∈ I ^ 2 := by
    intro i j
    rw [Matrix.mul_apply]
    exact (I ^ 2).sum_mem fun k _ => (I ^ 2).mul_mem_right _ (ha i k)
  have hd : G * H - H * G = (G - 1) * (H - 1) - (H - 1) * (G - 1) := by
    noncomm_ring
  have hm : ∀ i j, (G * H - H * G) i j ∈ I ^ 2 := by
    intro i j
    rw [hd, Matrix.sub_apply]
    exact (I ^ 2).sub_mem (pair_mem _ _ hg hh i j) (pair_mem _ _ hh hg i j)
  have he : G * H * U * V - 1 = (G * H - H * G) * U * V := by
    rw [sub_mul, sub_mul, mul_assoc H G U, hGU, mul_one, hHV]
  intro i j
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  change (G * H * U * V - 1) i j ∈ I ^ 2
  rw [he]
  exact right_mem _ _ (right_mem _ _ hm) i j
