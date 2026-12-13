import OMAStatements.S_mo_383375
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic

open OMA.S_mo_383375

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383375.main) := by
  intro h
  let f : ℝ → ℝ := fun x => (1 + x ^ 2)⁻¹
  have hden (x : ℝ) : 1 ≤ 1 + x ^ 2 := le_add_of_nonneg_right (sq_nonneg x)
  have ha : AnalyticOnNhd ℝ f Set.univ := by
    intro x _
    have hx : AnalyticAt ℝ (id : ℝ → ℝ) x := analyticAt_id
    have hc : AnalyticAt ℝ (fun _ : ℝ => (1 : ℝ)) x := analyticAt_const
    have hd : AnalyticAt ℝ (fun y : ℝ => 1 + y ^ 2) x := hc.add (hx.pow 2)
    exact hd.inv (ne_of_gt (lt_of_lt_of_le zero_lt_one (hden x)))
  have hb : ∃ M : ℝ, ∀ x : ℝ, |f x| ≤ M := by
    refine ⟨1, fun x => ?_⟩
    change |(1 + x ^ 2)⁻¹| ≤ 1
    rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (hden x)))]
    exact inv_le_one_of_one_le₀ (hden x)
  obtain ⟨c, hc⟩ := h f ha hb
  have heq := (hc 0).trans (hc 1).symm
  norm_num [f] at heq
