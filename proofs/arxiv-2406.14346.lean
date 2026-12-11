import OMAStatements.S_arxiv_2406_14346

open OMA.S_arxiv_2406_14346
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_14346.main := by
  intro C _ amalgamation A B X f α β
  obtain ⟨Yα, uα, vα, hα⟩ := amalgamation f α
  obtain ⟨Yβ, uβ, vβ, hβ⟩ := amalgamation f β
  obtain ⟨Y, wα, wβ, h⟩ := amalgamation vα vβ
  refine ⟨Y, vα ≫ wα, uα ≫ wα, uβ ≫ wβ, ?_, ?_⟩
  · rw [← Category.assoc, ← hα, Category.assoc]
  · rw [h, ← Category.assoc, ← hβ, Category.assoc]
