import OMAStatements.S_mo_315215

open OMA.S_mo_315215

theorem OMA.solution : type_of% @OMA.S_mo_315215.main := by
  intro n A B V W _ hWV
  have product (X Y : Matrix (Fin n) (Fin n) ℂ) :
      (V * X * W) * (V * Y * W) = V * (X * Y) * W := by
    calc
      _ = V * X * (W * V) * Y * W := by simp only [mul_assoc]
      _ = _ := by simp only [hWV, mul_one, mul_assoc]
  have cancel (X : Matrix (Fin n) (Fin n) ℂ) :
      W * (V * X * W) * V = X := by
    calc
      _ = (W * V) * X * (W * V) := by simp only [mul_assoc]
      _ = _ := by simp only [hWV, one_mul, mul_one]
  rw [product A B, product B A]
  constructor
  · intro h
    simpa only [cancel] using congrArg (fun X => W * X * V) h
  · intro h
    rw [h]
