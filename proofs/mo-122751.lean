import OMAStatements.S_mo_122751

open OMA.S_mo_122751

theorem OMA.solution : type_of% @OMA.S_mo_122751.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k A B _ _ _ _ _ f g h hA
    have eq_zero (b : B) : b = 0 := by
      obtain ⟨a, ha⟩ := (h b).mp (Subsingleton.elim (g b) 0)
      rw [← ha, Subsingleton.elim a (0 : A), map_zero]
    exact ⟨fun b c => (eq_zero b).trans (eq_zero c).symm⟩
  · intro k A B _ _ _ _ _ f g h hA
    have exact_restrict : Function.Exact f g.rangeRestrict := by
      intro b
      refine ⟨fun hb => (h b).mp (congrArg Subtype.val hb), ?_⟩
      intro hb
      exact Subtype.ext ((h b).mpr hb)
    haveI : FiniteDimensional k B :=
      Module.Finite.of_exact exact_restrict g.surjective_rangeRestrict
    refine ⟨inferInstance, ?_⟩
    rw [← g.finrank_range_add_finrank_ker, h.linearMap_ker_eq, two_mul]
    exact Nat.add_le_add (Submodule.finrank_le _) f.finrank_range_le
  · intro k A B _ _ _ _ _ f g h hf hg
    obtain ⟨s, hs⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hg)
    exact ⟨(h.splitSurjectiveEquiv hf ⟨s, hs⟩).val⟩
