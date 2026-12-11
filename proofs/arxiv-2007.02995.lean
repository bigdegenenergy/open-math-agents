import OMAStatements.S_arxiv_2007_02995

open OMA.S_arxiv_2007_02995

namespace OMA.P_arxiv_2007_02995

def weights : Fin 5 → Fin 4 → ℝ :=
  ![![-1, 0, 0, 0],
    ![0, -1, 1, 0],
    ![72, -12, 1, -1],
    ![0, 12, 0, 1],
    ![72, 0, 0, -1]]

noncomputable def score (i : Fin 5) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  ∑ k : Fin 4, weights i k • LinearMap.proj k

theorem score_neg (i : Fin 5) : score i (intersectionVector i) < 0 := by
  fin_cases i <;>
    norm_num [score, weights, intersectionVector, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, Fin.sum_univ_succ, smul_eq_mul,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

theorem score_nonneg (i j : Fin 5) (h : j ≠ i) :
    0 ≤ score i (intersectionVector j) := by
  revert h
  fin_cases i <;> fin_cases j <;>
    norm_num [score, weights, intersectionVector, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, Fin.sum_univ_succ, smul_eq_mul,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

end OMA.P_arxiv_2007_02995

open OMA.P_arxiv_2007_02995

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_02995.main := by
  intro i
  rintro ⟨c, hc, heq⟩
  have hscore := congrArg (score i) heq
  simp only [map_sum, map_smul, smul_eq_mul] at hscore
  have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase i, c j * score i (intersectionVector j) :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hc j) (score_nonneg i j (Finset.mem_erase.mp hj).1)
  rw [← hscore] at hsum
  exact (not_lt_of_ge hsum) (score_neg i)
