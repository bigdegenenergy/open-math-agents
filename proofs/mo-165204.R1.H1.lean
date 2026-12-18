import OMAReductions.R_mo_165204_R1

-- Credit: @bigdegenenergy
open OMA.S_mo_165204 (Stab01 orbitOf)

theorem OMA.solution : OMA.R_mo_165204_R1.H1 := by
  intro m G htrans x hx0 hx1
  ext y
  change (∃ g ∈ Stab01 G, g x = y) ↔ y ≠ 0 ∧ y ≠ 1
  constructor
  · rintro ⟨g, hg, hxy⟩
    change g ∈ G ∧ g 0 = 0 ∧ g 1 = 1 at hg
    exact ⟨fun h => hx0 (g.injective (hxy.trans (h.trans hg.2.1.symm))),
      fun h => hx1 (g.injective (hxy.trans (h.trans hg.2.2.symm)))⟩
  · rintro ⟨hy0, hy1⟩
    have h01 : (0 : Fin (m + 3)) ≠ 1 := by
      intro h
      have hv := congrArg Fin.val h
      change (0 : ℕ) = 1 at hv
      exact Nat.zero_ne_one hv
    obtain ⟨g, hg, h0, h1, hxy⟩ :=
      htrans 0 1 x 0 1 y h01 (Ne.symm hx0) (Ne.symm hx1) h01 (Ne.symm hy0) (Ne.symm hy1)
    exact ⟨g, ⟨hg, h0, h1⟩, hxy⟩
