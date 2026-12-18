import OMAReductions.R_mo_46444_R3

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_46444_R3.H1 := by
  intro n hn h
  obtain ⟨G, g, hcard, hsep, _⟩ := h
  letI : ∀ i, Group (G i) := g
  letI : Fact n.Prime := ⟨hn⟩
  let i : Fin n := ⟨0, hn.pos⟩
  let j : Fin n := ⟨1, hn.one_lt⟩
  have hij : i = j := hsep i j ⟨mulEquivOfPrimeCardEq (hcard i) (hcard j)⟩
  have h01 : (0 : ℕ) = 1 := congrArg Fin.val hij
  exact Nat.zero_ne_one h01
