import OMAStatements.S_mo_278981

open OMA.S_mo_278981 Matrix Complex

namespace OMA.P_mo_278981

def blockIndex (m : ℕ) : Fin m ⊕ Fin m ≃ Fin m × Fin 2 where
  toFun := Sum.elim (fun i => (i, 0)) (fun i => (i, 1))
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv s := by cases s <;> simp
  right_inv p := by
    rcases p with ⟨i, j⟩
    fin_cases j <;> rfl

lemma changeBasis_det {m : ℕ} :
    (fromBlocks (m := Fin m) (o := Fin m) (1 : Matrix (Fin m) (Fin m) ℂ) 1 ((-I) • 1) (I • 1)).det ≠ 0 := by
  let J : Matrix (Fin m) (Fin m) ℂ := I • 1
  let P := fromBlocks (m := Fin m) (o := Fin m) (1 : Matrix (Fin m) (Fin m) ℂ) 1 ((-I) • 1) J
  let L := fromBlocks (m := Fin m) (o := Fin m) (1 : Matrix (Fin m) (Fin m) ℂ) 0 J 1
  change P.det ≠ 0
  have h : L * P = fromBlocks (m := Fin m) (o := Fin m) (1 : Matrix (Fin m) (Fin m) ℂ) 1 0 ((2 * I) • 1) := by
    simp only [L, P, J, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      zero_add, add_zero, neg_smul, add_neg_cancel]
    rw [← add_smul, ← two_mul]
  intro hp
  have hn : (2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  have hd := congrArg Matrix.det h
  rw [det_mul, hp, mul_zero, det_fromBlocks_zero₂₁, det_one, one_mul, det_smul, det_one,
    mul_one] at hd
  exact (pow_ne_zero _ hn) hd.symm

end OMA.P_mo_278981

open OMA.P_mo_278981

theorem OMA.solution : type_of% @OMA.S_mo_278981.main := by
  intro m H herm
  have hs : star H.det = H.det := by
    rw [← det_conjTranspose, herm.eq]
  have hc : (H.det.re : ℂ) = H.det := conj_eq_iff_re.mp hs
  refine ⟨conj_eq_iff_im.mp hs, ofReal_injective ?_⟩
  let A : Matrix (Fin m) (Fin m) ℂ := fun i j => (H i j).re
  let B : Matrix (Fin m) (Fin m) ℂ := fun i j => (H i j).im
  let M := fromBlocks A (-B) B A
  let P := fromBlocks (m := Fin m) (o := Fin m) (1 : Matrix (Fin m) (Fin m) ℂ) 1 ((-I) • 1) (I • 1)
  let D := fromBlocks H 0 0 Hᵀ
  let e := (blockIndex m).symm
  have hm : reindex e e ((Hreal H).map ofRealHom) = M := by
    ext (i | i) (j | j)
    · rfl
    · exact ofReal_neg (H i j).im
    · rfl
    · rfl
  have hplus : H = A + I • B := by
    ext i j
    change H i j = ((H i j).re : ℂ) + I * ((H i j).im : ℂ)
    rw [mul_comm I, re_add_im]
  have hminus : Hᵀ = A - I • B := by
    ext i j
    have hij : star (H i j) = H j i := congrFun (congrFun herm.eq j) i
    rw [transpose_apply, ← hij]
    change star (H i j) = ((H i j).re : ℂ) - I * ((H i j).im : ℂ)
    apply Complex.ext <;> simp [Complex.star_def, I_mul_re, I_mul_im]
  have hp : M * P = P * D := by
    simp only [M, P, D, fromBlocks_multiply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · rw [neg_smul, smul_neg, neg_neg, ← hplus]
    · rw [hminus, sub_eq_add_neg, smul_neg]
    · rw [hplus, smul_add, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul, neg_smul, add_comm]
    · rw [hminus, smul_sub, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
  have hd := congrArg Matrix.det hp
  rw [det_mul, det_mul, mul_comm P.det D.det] at hd
  have hd' := mul_right_cancel₀ (changeBasis_det (m := m)) hd
  change ((Hreal H).det : ℂ) = (((H.det.re) ^ 2 : ℝ) : ℂ)
  rw [← ofRealHom_eq_coe, ofRealHom.map_det]
  change ((Hreal H).map ofRealHom).det = _
  rw [← det_reindex_self e, hm, hd',
    show D.det = H.det * Hᵀ.det from det_fromBlocks_zero₂₁ H 0 Hᵀ,
    det_transpose, ofReal_pow, hc, pow_two]
