import OMAReductions.R_mo_513849_R2

/- Credit: @bigdegenenergy. -/

theorem OMA.solution : OMA.R_mo_513849_R2.H1 := by
  classical
  intro k n c s h₃ h₂
  have binary (i : ↥s) := h₂ i.val i.property
  choose f₂ hf₂ using binary
  choose f₃ hf₃ using h₃
  -- Store a binary label on `s` and a ternary label on its complement.
  let label (a : Fin n) : (↥s → Fin 2) × (↥(sᶜ) → Fin 3) :=
    (fun i => f₂ i a, fun i => f₃ i.val a)
  have hinj : Function.Injective label := by
    intro a b hab
    by_contra hne
    -- The color of the edge between `a` and `b` gives a separating coordinate.
    by_cases hi : c a b ∈ s
    · let i : ↥s := ⟨c a b, hi⟩
      exact hf₂ i a b hne rfl (congrArg (fun x => x.1 i) hab)
    · let i : ↥(sᶜ) := ⟨c a b, Finset.mem_compl.mpr hi⟩
      exact hf₃ (c a b) a b hne rfl (congrArg (fun x => x.2 i) hab)
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Finset.card_compl] using Fintype.card_le_of_injective label hinj
