import OMAStatements.S_mo_353737
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic

open OMA.S_mo_353737

namespace OMA.P_mo_353737

def lines (h : ℝ) (x : Fin 2 × ℝ) : Fin 3 → ℝ :=
  if x.1 = 0 then ![x.2, 0, 0] else ![0, x.2, h]

lemma height_pos (n : ℕ) : 0 < (1 / ((n : ℝ) + 1) : ℝ) := by
  positivity

lemma lines_injective {h : ℝ} (hh : 0 < h) : Function.Injective (lines h) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ heq
  fin_cases i <;> fin_cases j
  · have hs := congrFun heq (0 : Fin 3)
    norm_num [lines] at hs
    cases hs
    rfl
  · have hz := congrFun heq (2 : Fin 3)
    norm_num [lines, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hz
    linarith
  · have hz := congrFun heq (2 : Fin 3)
    norm_num [lines, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hz
    linarith
  · have hs := congrFun heq (1 : Fin 3)
    norm_num [lines] at hs
    cases hs
    rfl

lemma lines_unit (h : ℝ) (i : Fin 2) :
    ∃ (p v : Fin 3 → ℝ), (∑ k : Fin 3, (v k) ^ 2 = 1) ∧
      ∀ t : ℝ, lines h (i, t) = fun k => p k + t * v k := by
  fin_cases i
  · refine ⟨![0, 0, 0], ![1, 0, 0], by norm_num [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail], ?_⟩
    intro t
    funext k
    fin_cases k <;> norm_num [lines]
  · refine ⟨![0, 0, h], ![0, 1, 0], by norm_num [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail], ?_⟩
    intro t
    funext k
    fin_cases k <;> norm_num [lines]

lemma lines_uniform : TendstoUniformly (fun n : ℕ => lines (1 / ((n : ℝ) + 1))) (lines 0) Filter.atTop := by
  have hlim : Filter.Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn
  have hδ : (1 / ((n : ℝ) + 1) : ℝ) < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)] using hn
  rintro ⟨i, t⟩
  apply (dist_pi_lt_iff hε).2
  intro k
  fin_cases i <;> fin_cases k <;>
    norm_num [lines, Real.dist_eq, abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity), hε, hδ] <;> simpa [one_div] using hδ

end OMA.P_mo_353737

open OMA.P_mo_353737

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353737.main) := by
  intro h
  have hinj := h (fun n : ℕ => lines (1 / ((n : ℝ) + 1))) (lines 0)
    (fun n => lines_injective (height_pos n)) (fun n i => lines_unit (1 / ((n : ℝ) + 1)) i) lines_uniform
  have heq : lines 0 (0, 0) = lines 0 (1, 0) := by
    norm_num [lines]
  have hz : (0 : Fin 2) = 1 := congrArg Prod.fst (hinj heq)
  norm_num at hz
