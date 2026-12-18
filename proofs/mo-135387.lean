import OMAStatements.S_mo_135387

open OMA.S_mo_135387
open Matrix

namespace OMA.P_mo_135387

lemma mulVec_pow_of_eigenvector (A : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ)
    (v : Fin 2 → ℂ) (h : A *ᵥ v = b • v) (n : ℕ) :
    A ^ n *ᵥ v = b ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']

end OMA.P_mo_135387

open OMA.P_mo_135387

theorem OMA.solution : type_of% @OMA.S_mo_135387.main := by
  rintro U V rfl rfl
  have hM : (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 2, 1] =
      !![5, 2; 2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hM, ?_⟩
  rw [hM]
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![5, 2; 2, 1]
  let s : ℂ := (Real.sqrt 2 : ℝ)
  let b : ℂ := 3 + 2 * s
  let v : Fin 2 → ℂ := ![1 + s, 1]
  have hs : s ^ 2 = 2 := by
    change (↑(Real.sqrt 2) : ℂ) ^ 2 = 2
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hv : M *ᵥ v = b • v := by
    funext i
    fin_cases i <;> simp only [M, v, b, mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    · change 5 * (1 + s) + 2 * 1 = (3 + 2 * s) * (1 + s)
      linear_combination -2 * hs
    · change 2 * (1 + s) + 1 * 1 = (3 + 2 * s) * 1
      ring
  intro k hk hn
  have hb : b ^ k - 1 ≠ 0 := by
    let r : ℝ := 3 + 2 * Real.sqrt 2
    have hr : 1 < r := by
      dsimp [r]
      linarith [Real.sqrt_nonneg 2]
    have hcast : (r : ℂ) = b := by norm_num [r, b, s]
    rw [← hcast, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact fun h => (ne_of_gt (sub_pos.mpr (one_lt_pow₀ hr (Nat.ne_of_gt hk))))
      (Complex.ofReal_eq_zero.mp h)
  have hshift : (M ^ k - 1) *ᵥ v = (b ^ k - 1) • v := by
    rw [sub_mulVec, one_mulVec, mulVec_pow_of_eigenvector M b v hv, sub_smul, one_smul]
  obtain ⟨n, hn⟩ := hn
  change (M ^ k - 1) ^ n = 0 at hn
  have hz := mulVec_pow_of_eigenvector (M ^ k - 1) (b ^ k - 1) v hshift n
  rw [hn, zero_mulVec] at hz
  have hz1 := congrFun hz (1 : Fin 2)
  have hp : (b ^ k - 1) ^ n = 0 := by simpa [v] using hz1.symm
  exact (pow_ne_zero n hb) hp
