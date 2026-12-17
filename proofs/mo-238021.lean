import OMAStatements.S_mo_238021

open OMA.S_mo_238021

namespace OMA.P_mo_238021

def basisFrame (n : ℕ) : Frame n :=
  Matrix.fromBlocks 1 (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))
    1 (-(Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)))

lemma basis_det (n : ℕ) : (basisFrame n).det = (-Complex.I - Complex.I) ^ n := by
  simp only [basisFrame, Matrix.det_fromBlocks_one₁₁, Matrix.one_mul]
  rw [← neg_smul, ← sub_smul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

lemma star_I : star Complex.I = -Complex.I := Complex.conj_I

lemma basis_diagonal (n : ℕ) : Diagonal (basisFrame n) := by
  constructor
  · rw [basis_det]
    exact pow_ne_zero _ (by
      rw [show -Complex.I - Complex.I = (-2 : ℂ) * Complex.I by ring]
      exact mul_ne_zero (by norm_num) Complex.I_ne_zero)
  · intro i j
    cases j <;>
      simp [basisFrame, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, apply_ite star, star_I] <;> split_ifs <;> simp_all

lemma star_det_swap {n : ℕ} {A : Frame n} (h : Diagonal A) :
    star A.det = (↑↑(Equiv.Perm.sign (Equiv.sumComm (Fin n) (Fin n))) : ℂ) * A.det := by
  have hm : A.map (starRingEnd ℂ) =
      A.submatrix (Equiv.sumComm (Fin n) (Fin n)) id := by
    ext i j
    cases i with
    | inl i => exact (h.2 i j).symm
    | inr i =>
      change star (A (Sum.inr i) j) = A (Sum.inl i) j
      rw [h.2, star_star]
  calc
    star A.det = (A.map (starRingEnd ℂ)).det := (starRingEnd ℂ).map_det A
    _ = _ := hm ▸ Matrix.det_permute (Equiv.sumComm (Fin n) (Fin n)) A

lemma swap_sign (n : ℕ) :
    (↑↑(Equiv.Perm.sign (Equiv.sumComm (Fin n) (Fin n))) : ℂ) = (-1 : ℂ) ^ n := by
  have h := star_det_swap (basis_diagonal n)
  have hstar : star (basisFrame n).det = (-1 : ℂ) ^ n * (basisFrame n).det := by
    rw [basis_det, star_pow, star_sub, star_neg, star_I, ← mul_pow]
    congr 1
    ring
  exact mul_right_cancel₀ (basis_diagonal n).1 (h.symm.trans hstar)

end OMA.P_mo_238021

open OMA.P_mo_238021

theorem OMA.solution : type_of% @OMA.S_mo_238021.main := by
  intro n
  refine ⟨⟨basisFrame n, basis_diagonal n⟩, ?_⟩
  intro X _
  refine ⟨fun _ => (n : ℝ) * Real.pi, continuous_const, fun _ _ => rfl, ?_⟩
  intro x A h
  have hs := star_det_swap h
  rw [swap_sign] at hs
  have hn : star A.det ≠ 0 := by simpa using h.1
  have hp : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; simp
  apply (eq_div_iff hn).2
  push_cast
  rw [mul_assoc, Complex.exp_nat_mul, Complex.exp_pi_mul_I, hs, ← mul_assoc, hp, one_mul]
