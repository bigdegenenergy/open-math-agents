import OMAStatements.S_mo_177326

open OMA.S_mo_177326

theorem OMA.solution : type_of% @OMA.S_mo_177326.main := by
  intro L _ D dense
  let cut (x : L) : Set D := {d | (d : L) < x}
  have separates {x y : L} (h : x < y) : cut x ≠ cut y := by
    intro same
    obtain ⟨d, hd, hxd, hdy⟩ := dense x y h
    have inside : (⟨d, hd⟩ : D) ∈ cut y := hdy
    rw [← same] at inside
    exact (not_lt_of_ge hxd.le) inside
  have injective : Function.Injective cut := by
    intro x y same
    exact le_antisymm (le_of_not_gt fun h => separates h same.symm)
      (le_of_not_gt fun h => separates h same)
  rw [← Cardinal.mk_set]
  exact Cardinal.mk_le_of_injective injective
