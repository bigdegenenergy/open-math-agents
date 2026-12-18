import OMAStatements.S_mo_320464

open OMA.S_mo_320464

theorem OMA.solution : type_of% @OMA.S_mo_320464.main := by
  intro p a b hp
  have hsub : ((Finset.Icc a b).filter fun x => p.eval x = 0).val ⊆ p.roots := by
    intro x hx
    exact (Polynomial.mem_roots hp.ne_zero).2 (Finset.mem_filter.mp (Finset.mem_def.mpr hx)).2
  exact (Multiset.card_le_card (Finset.val_le_iff_val_subset.2 hsub)).trans
    (Polynomial.card_roots_le_one_of_irreducible hp)
