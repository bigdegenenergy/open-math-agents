import OMAStatements.S_mo_394972

open OMA.S_mo_394972
open scoped Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_394972.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    refine ⟨id, ?_⟩
    intro X hX
    simpa using hX
  · intro A B C hAB hBC
    obtain ⟨F, hF⟩ := hAB
    obtain ⟨G, hG⟩ := hBC
    refine ⟨fun x => G (F x), ?_⟩
    intro X hX
    rw [← Set.image_image G F X]
    exact hG _ (hF _ hX)
  · intro A B hAB hA
    obtain ⟨F, hF⟩ := hAB
    have hmin : minCard A ∈ (fun X : Set (ℕ → ℕ) => #X) '' A :=
      csInf_mem (hA.image _)
    obtain ⟨X, hX, hcard⟩ := hmin
    have hbound : minCard B ≤ #(F '' X) :=
      csInf_le (OrderBot.bddBelow _) ⟨F '' X, hF X hX, rfl⟩
    rw [← hcard]
    exact hbound.trans Cardinal.mk_image_le
