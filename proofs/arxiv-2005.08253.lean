import OMAStatements.S_arxiv_2005_08253

open OMA.S_arxiv_2005_08253

namespace OMA.P_arxiv_2005_08253

open Matrix

variable {K : Type} [Field K]

def forward (α : K) (v : Fin 8 → K) : Fin 8 → K :=
  let a := v 0 - α * v 1
  let b := v 4 - a
  ![a, v 1, v 2, v 3 - α * b, b, v 5, v 6 - α * v 7, v 7]

def backward (α : K) (v : Fin 8 → K) : Fin 8 → K :=
  ![v 0 + α * v 1, v 1, v 2, v 3 + α * v 4, v 0 + v 4, v 5,
    v 6 + α * v 7, v 7]

def changeColumns (α : K) : (Fin 8 → K) ≃ₗ[K] (Fin 8 → K) where
  toFun := forward α
  invFun := backward α
  left_inv v := by
    funext i
    fin_cases i <;> simp [forward, backward] <;> ring
  right_inv v := by
    funext i
    fin_cases i <;> simp [forward, backward] <;> ring
  map_add' u v := by
    funext i
    fin_cases i <;> simp [forward, Pi.add_apply] <;> ring
  map_smul' c v := by
    funext i
    fin_cases i <;> simp [forward, Pi.smul_apply, smul_eq_mul] <;> ring

end OMA.P_arxiv_2005_08253

open OMA.P_arxiv_2005_08253 Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08253.main := by
  intro K _ α
  refine ⟨changeColumns α, ?_⟩
  intro x t v
  change restricted α x t *ᵥ forward α v = reduced x t *ᵥ v
  funext i
  fin_cases i <;> simp [restricted, reduced, forward, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
