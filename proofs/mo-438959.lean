import OMAStatements.S_mo_438959

open OMA.S_mo_438959

namespace OMA.P_mo_438959

lemma mem_mapping {n : ℕ} {i j : Fin n} {s : Finset (Fin n)} :
    s ∈ mappingSet n i j ↔ i ∈ s ∧ j ∈ s ∧ ∀ x ∈ s, i ≤ x ∧ x ≤ j := by
  simp [mappingSet, Finset.mem_powerset]

end OMA.P_mo_438959

open OMA.P_mo_438959

theorem OMA.solution : type_of% @OMA.S_mo_438959.main := by
  intro n i j
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have h : mappingSet n i i = {{i}} := by
      ext s
      rw [mem_mapping, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, _, hb⟩
        ext x
        rw [Finset.mem_singleton]
        exact ⟨fun hx => le_antisymm (hb x hx).2 (hb x hx).1,
          fun hx => hx.symm ▸ hi⟩
      · rintro rfl
        simp
    rw [h, Finset.card_singleton]
  · intro hij
    have hcard : (Finset.Ioo i j).powerset.card = (mappingSet n i j).card := by
      refine Finset.card_bij' (fun s _ => insert i (insert j s))
        (fun s _ => s ∩ Finset.Ioo i j) ?_ ?_ ?_ ?_
      · intro s hs
        have hsub := Finset.mem_powerset.mp hs
        refine mem_mapping.mpr ⟨by simp, by simp, ?_⟩
        intro x hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · exact ⟨le_rfl, hij.le⟩
        · exact ⟨hij.le, le_rfl⟩
        · obtain ⟨hix, hxj⟩ := Finset.mem_Ioo.mp (hsub hx)
          exact ⟨hix.le, hxj.le⟩
      · intro s _
        exact Finset.mem_powerset.mpr fun _ hx => (Finset.mem_inter.mp hx).2
      · intro s hs
        have hsub := Finset.mem_powerset.mp hs
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_Ioo]
        constructor
        · rintro ⟨rfl | rfl | hx, hi, hj⟩
          · exact (lt_irrefl _ hi).elim
          · exact (lt_irrefl _ hj).elim
          · exact hx
        · intro hx
          exact ⟨Or.inr (Or.inr hx), Finset.mem_Ioo.mp (hsub hx)⟩
      · intro s hs
        obtain ⟨hi, hj, hb⟩ := mem_mapping.mp hs
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_Ioo]
        constructor
        · rintro (rfl | rfl | ⟨hx, _⟩)
          · exact hi
          · exact hj
          · exact hx
        · intro hx
          by_cases hxi : x = i
          · exact Or.inl hxi
          by_cases hxj : x = j
          · exact Or.inr (Or.inl hxj)
          obtain ⟨hix, hxj'⟩ := hb x hx
          exact Or.inr (Or.inr ⟨hx, lt_of_le_of_ne hix (Ne.symm hxi), lt_of_le_of_ne hxj' hxj⟩)
    rw [← hcard, Finset.card_powerset, Fin.card_Ioo]
  · intro hji
    have h : mappingSet n i j = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨hi, _, hb⟩ := mem_mapping.mp hs
      exact (not_le_of_gt hji) (hb i hi).2
    rw [h, Finset.card_empty]
