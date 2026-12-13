import OMAStatements.S_mo_280467
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

open OMA.S_mo_280467

theorem OMA.solution : type_of% @OMA.S_mo_280467.main := by
  intro A _ a
  have h : (-1 : ℝ) ∉ spectrum ℝ (star a * a) := by
    intro hs
    exact (by norm_num : ¬ 0 ≤ (-1 : ℝ)) (spectrum_star_mul_self_nonneg _ hs)
  apply (IsUnit.neg_iff _).mp
  simpa only [map_neg, map_one, sub_eq_add_neg, neg_add_rev, add_comm] using
    spectrum.notMem_iff.mp h
