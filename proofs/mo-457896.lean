import OMAStatements.S_mo_457896

open OMA.S_mo_457896

theorem OMA.solution : type_of% @OMA.S_mo_457896.main := by
  intro A _ _ u
  let a : A := u
  let b : A := star a
  have hab : a * b = 1 := Unitary.mul_star_self_of_mem u.property
  have hba : b * a = 1 := Unitary.star_mul_self_of_mem u.property
  let e : A ≃⋆+* A :=
    { toFun := fun x => a * x * b
      invFun := fun x => b * x * a
      left_inv := by
        intro x
        calc
          b * (a * x * b) * a = (b * a) * x * (b * a) := by simp only [mul_assoc]
          _ = x := by rw [hba, one_mul, mul_one]
      right_inv := by
        intro x
        calc
          a * (b * x * a) * b = (a * b) * x * (a * b) := by simp only [mul_assoc]
          _ = x := by rw [hab, one_mul, mul_one]
      map_mul' := by
        intro x y
        symm
        calc
          (a * x * b) * (a * y * b) = a * x * (b * a) * y * b := by simp only [mul_assoc]
          _ = a * (x * y) * b := by rw [hba, mul_one, mul_assoc a x y]
      map_add' := by
        intro x y
        rw [mul_add, add_mul]
      map_star' := by
        intro x
        simp only [b, star_mul, star_star, mul_assoc] }
  exact ⟨e, fun _ => rfl, fun _ => rfl⟩
