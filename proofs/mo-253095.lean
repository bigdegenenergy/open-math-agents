import OMAStatements.S_mo_253095

namespace OMA.P_mo_253095

def index2 : Fin 2 → Fin 2 → Fin 2 :=
  ![![0, 1],
    ![1, 0]]

def sign2 : Fin 2 → Fin 2 → ℤ :=
  ![![1, -1],
    ![1, 1]]

set_option maxHeartbeats 2000000 in
theorem orthogonal2 (x : Fin 2 → ℝ) (i k : Fin 2) :
    ∑ j, ((sign2 i j : ℝ) * x (index2 i j)) *
        ((sign2 k j : ℝ) * x (index2 k j)) =
      if i = k then ∑ j, x j ^ 2 else 0 := by
  fin_cases i <;> fin_cases k <;>
    norm_num [Fin.sum_univ_succ, index2, sign2] <;> ring

def index4 : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3],
    ![1, 0, 3, 2],
    ![2, 3, 0, 1],
    ![3, 2, 1, 0]]

def sign4 : Fin 4 → Fin 4 → ℤ :=
  ![![1, -1, -1, -1],
    ![1, 1, -1, 1],
    ![1, 1, 1, -1],
    ![1, -1, 1, 1]]

set_option maxHeartbeats 2000000 in
theorem orthogonal4 (x : Fin 4 → ℝ) (i k : Fin 4) :
    ∑ j, ((sign4 i j : ℝ) * x (index4 i j)) *
        ((sign4 k j : ℝ) * x (index4 k j)) =
      if i = k then ∑ j, x j ^ 2 else 0 := by
  fin_cases i <;> fin_cases k <;>
    simp [Fin.sum_univ_four, Matrix.cons_val, index4, sign4] <;> norm_num <;> ring

def index8 : Fin 8 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 2, 1, 0, 7, 6, 5, 4],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![5, 4, 7, 6, 1, 0, 3, 2],
    ![6, 7, 4, 5, 2, 3, 0, 1],
    ![7, 6, 5, 4, 3, 2, 1, 0]]

def sign8 : Fin 8 → Fin 8 → ℤ :=
  ![![1, -1, -1, -1, -1, -1, -1, -1],
    ![1, 1, -1, 1, -1, 1, 1, -1],
    ![1, 1, 1, -1, -1, -1, 1, 1],
    ![1, -1, 1, 1, -1, 1, -1, 1],
    ![1, 1, 1, 1, 1, -1, -1, -1],
    ![1, -1, 1, -1, 1, 1, 1, -1],
    ![1, -1, -1, 1, 1, -1, 1, 1],
    ![1, 1, -1, -1, 1, 1, -1, 1]]

theorem sumEight (f : Fin 8 → ℝ) :
    ∑ j, f j = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7)))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;> rfl

set_option maxHeartbeats 2000000 in
theorem orthogonal8 (x : Fin 8 → ℝ) (i k : Fin 8) :
    ∑ j, ((sign8 i j : ℝ) * x (index8 i j)) *
        ((sign8 k j : ℝ) * x (index8 k j)) =
      if i = k then ∑ j, x j ^ 2 else 0 := by
  fin_cases i <;> fin_cases k <;>
    simp [sumEight, Matrix.cons_val, index8, sign8] <;> norm_num <;> ring

end OMA.P_mo_253095

open OMA.P_mo_253095

theorem OMA.solution : type_of% @OMA.S_mo_253095.main := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · exact ⟨index2, sign2, by decide, orthogonal2⟩
  · exact ⟨index4, sign4, by decide, orthogonal4⟩
  · exact ⟨index8, sign8, by decide, orthogonal8⟩
