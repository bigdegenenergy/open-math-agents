import OMAStatements.S_mo_253356

open OMA.S_mo_253356

namespace OMA.P_mo_253356

lemma conjugate_mul (G H X Y : Matrix (Fin 2) (Fin 2) ℂ) (h : H * G = 1) :
    (G * X * H) * (G * Y * H) = G * (X * Y) * H := by
  calc
    _ = G * X * (H * G) * Y * H := by noncomm_ring
    _ = _ := by rw [h, mul_one, mul_assoc G X Y]

end OMA.P_mo_253356

open OMA.P_mo_253356

theorem OMA.solution : type_of% @OMA.S_mo_253356.main := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  have ha : A * A = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.I_mul_I]
  have hb : B * B = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hab : A * B + B * A = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨A, B, ?_, ?_, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ?_⟩
  · simp [A, Matrix.det_fin_two, Complex.I_mul_I]
  · simp [B, Matrix.det_fin_two]
  · simp [A, Matrix.trace_fin_two]
  · simp [B, Matrix.trace_fin_two]
  · simp [A, B, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  intro R hR
  rintro ⟨g, hX, hY⟩
  let G : Matrix (Fin 2) (Fin 2) ℂ := g
  let H : Matrix (Fin 2) (Fin 2) ℂ := (g⁻¹ : GL (Fin 2) ℂ)
  have hHG : H * G = 1 := g.inv_val
  have hGH : G * H = 1 := g.val_inv
  let X := G * A * H
  let Y := G * B * H
  have hx : ∀ i j, (X i j).im = 0 := fun i j => hR _ (hX i j)
  have hy : ∀ i j, (Y i j).im = 0 := fun i j => hR _ (hY i j)
  have hxx : X * X = -1 := by
    change (G * A * H) * (G * A * H) = -1
    rw [conjugate_mul G H A A hHG, ha, mul_neg, mul_one, neg_mul, hGH]
  have hyy : Y * Y = -1 := by
    change (G * B * H) * (G * B * H) = -1
    rw [conjugate_mul G H B B hHG, hb, mul_neg, mul_one, neg_mul, hGH]
  have hxy : X * Y + Y * X = 0 := by
    change (G * A * H) * (G * B * H) + (G * B * H) * (G * A * H) = 0
    rw [conjugate_mul G H A B hHG, conjugate_mul G H B A hHG,
      ← add_mul, ← mul_add, hab, mul_zero, zero_mul]
  have p := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hxx
  have q := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hyy
  have r := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hxy
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.mul_re, hx, hy] at p q r
  let a := (X 0 0).re
  let b := (X 0 1).re
  let c := (X 1 0).re
  let d := (Y 0 0).re
  let e := (Y 0 1).re
  let f := (Y 1 0).re
  change a*a + b*c = -1 at p
  change d*d + e*f = -1 at q
  change a*d + b*f + (d*a + e*c) = 0 at r
  have s : (e*a-b*d)^2 + e^2 + b^2 = 0 := by
    linear_combination e^2*p + b^2*q - e*b*r
  have zb : b = 0 := by
    nlinarith [sq_nonneg (e*a-b*d), sq_nonneg e, sq_nonneg b]
  rw [zb, zero_mul, add_zero] at p
  nlinarith [sq_nonneg a]
