import OMAStatements.S_mo_202874

open OMA.S_mo_202874

namespace OMA.P_mo_202874

lemma diagonal_norm_one {N : ℕ} {d : Fin N → ℂ}
    (hd : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin N) ℂ) (i : Fin N) :
    ‖d i‖ = 1 := by
  have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i i)
    (Matrix.mem_unitaryGroup_iff.mp hd)
  have hentry : d i * star (d i) = 1 := by
    simpa only [Matrix.diagonal_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] using h
  have hn := congrArg (fun z : ℂ => ‖z‖) hentry
  rw [Complex.norm_mul, Complex.star_def, Complex.norm_conj, norm_one] at hn
  nlinarith [norm_nonneg (d i)]

end OMA.P_mo_202874

theorem OMA.solution : type_of% @OMA.S_mo_202874.main := by
  intro N a b U hU ha hb
  refine ⟨(Matrix.unitaryGroup (Fin N) ℂ).mul_mem
    ((Matrix.unitaryGroup (Fin N) ℂ).mul_mem ha hU) hb, ?_⟩
  intro i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Complex.norm_mul, Complex.norm_mul,
    OMA.P_mo_202874.diagonal_norm_one ha i, OMA.P_mo_202874.diagonal_norm_one hb j,
    one_mul, mul_one]
