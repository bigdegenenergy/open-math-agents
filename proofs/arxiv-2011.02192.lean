import OMAStatements.S_arxiv_2011_02192

open OMA.S_arxiv_2011_02192
open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_02192.main := by
  intro A _ P b₂ h
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr h
  refine ⟨expand A 2 Q, ?_⟩
  rw [hQ, map_mul, map_sub, expand_X, expand_C, map_neg, sub_neg_eq_add]
