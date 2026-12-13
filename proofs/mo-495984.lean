import OMAStatements.S_mo_495984

open OMA.S_mo_495984

theorem OMA.solution : type_of% @OMA.S_mo_495984.main := by
  have refl (A : Set (ℕ → ℕ)) : wadgeLE A A :=
    ⟨id, continuous_id, rfl⟩
  have trans {A B C : Set (ℕ → ℕ)} (hAB : wadgeLE A B)
      (hBC : wadgeLE B C) : wadgeLE A C := by
    obtain ⟨f, hf, hA⟩ := hAB
    obtain ⟨g, hg, hB⟩ := hBC
    exact ⟨g ∘ f, hg.comp hf, by rw [Set.preimage_comp, ← hB, ← hA]⟩
  have compl {A B : Set (ℕ → ℕ)} (h : wadgeLE A B) : wadgeLE Aᶜ Bᶜ := by
    obtain ⟨f, hf, hA⟩ := h
    exact ⟨f, hf, by rw [Set.preimage_compl, ← hA]⟩
  let right (A : Set (ℕ → ℕ)) : Quot wadgeEquiv → Prop :=
    Quot.lift (wadgeLE A) (fun _ _ h =>
      propext ⟨fun hab => trans hab h.1, fun hab => trans hab h.2⟩)
  let le : Quot wadgeEquiv → Quot wadgeEquiv → Prop :=
    Quot.lift right (by
      intro A A' h
      funext y
      refine Quot.inductionOn y ?_
      intro B
      exact propext ⟨fun hab => trans h.2 hab, fun hab => trans h.1 hab⟩)
  refine ⟨?_, le, fun _ _ => Iff.rfl, ?_, ?_, ?_⟩
  · intro A B
    exact ⟨compl, fun h => by simpa only [compl_compl] using compl h⟩
  · intro x
    exact Quot.inductionOn x refl
  · intro x y z
    refine Quot.inductionOn x (fun A => Quot.inductionOn y (fun B =>
      Quot.inductionOn z (fun C => ?_)))
    exact trans (A := A) (B := B) (C := C)
  · intro x y
    refine Quot.inductionOn x (fun A => Quot.inductionOn y (fun B => ?_))
    intro hAB hBA
    exact Quot.sound (r := wadgeEquiv) (a := A) (b := B) ⟨hAB, hBA⟩
