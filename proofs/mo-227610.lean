import OMAStatements.S_mo_227610
import Mathlib.Data.Finset.Card

open OMA.S_mo_227610

theorem OMA.solution : type_of% @OMA.S_mo_227610.main := by
  intro n
  constructor
  · constructor
    · intro f
      exact ⟨Equiv.refl _, fun x => rfl⟩
    · intro f g ⟨π, h⟩
      refine ⟨π.symm, fun x => ?_⟩
      simpa [Function.comp_def] using (h (x ∘ π.symm)).symm
    · intro f g k ⟨π, h⟩ ⟨σ, j⟩
      exact ⟨σ.trans π, fun x => (h x).trans (j (x ∘ π))⟩
  · intro f g ⟨π, h⟩
    refine Finset.card_bij' (fun x _ => x ∘ π) (fun y _ => y ∘ π.symm) ?_ ?_ ?_ ?_
    · intro x hx
      simpa [← h x] using hx
    · intro y hy
      have hy' : g y = true := (Finset.mem_filter.mp hy).2
      have hf : f (y ∘ π.symm) = true := by
        simpa [Function.comp_def, hy'] using h (y ∘ π.symm)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
    · intro x hx
      funext i
      simp [Function.comp_def]
    · intro y hy
      funext i
      simp [Function.comp_def]
