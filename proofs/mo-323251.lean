import OMAStatements.S_mo_323251
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

open OMA.S_mo_323251

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323251.main) := by
  intro h
  have hId : Differentiable ℝ (fun x : ℝ => x) := differentiable_id
  have hFirst : deriv (fun x : ℝ => x) = fun _ => 1 := deriv_id''
  have hSecond : deriv (deriv (fun x : ℝ => x)) = fun _ => 0 := by
    rw [hFirst, deriv_const']
  have hCov : covDeriv2 (fun x : ℝ => x) (fun x => x) = fun x => -x := by
    funext x
    unfold covDeriv2 covDeriv1
    simp [hFirst, hSecond]
  have heq := h (fun x => x) (fun x => x) hId rfl
    hId (by rw [hFirst]; exact differentiable_const 1)
    (by rw [hSecond]; exact differentiable_const 0)
  norm_num [covDeriv3, hCov, hSecond, deriv_neg'', deriv_const] at heq
