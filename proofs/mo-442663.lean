import OMAStatements.S_mo_442663

open OMA.S_mo_442663

theorem OMA.solution : type_of% @OMA.S_mo_442663.main := by
  intro k M _ _ _ h m n
  classical
  have endpoints (g : MonoidAlgebra k (orderArrows h))
      (hg : IsGroupLikeElem k g ∧
        orderSource k h g = MonoidAlgebra.single m 1 ∧
        orderTarget k h g = MonoidAlgebra.single n 1) :
      ∃ a : orderArrows h, a.val = (m, n) ∧ g = MonoidAlgebra.single a 1 := by
    obtain ⟨a, rfl⟩ := MonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.mp hg.1
    have hs := hg.2.1
    have ht := hg.2.2
    rw [orderSource, MonoidAlgebra.mapDomainBialgHom_single] at hs
    rw [orderTarget, MonoidAlgebra.mapDomainBialgHom_single] at ht
    have hs' : a.val.1 = m := (MonoidAlgebra.single_left_inj (one_ne_zero : (1 : k) ≠ 0)).mp hs
    have ht' : a.val.2 = n := (MonoidAlgebra.single_left_inj (one_ne_zero : (1 : k) ≠ 0)).mp ht
    exact ⟨a, Prod.ext hs' ht', rfl⟩
  constructor
  · intro hmn
    let a : orderArrows h := ⟨(m, n), hmn⟩
    refine ⟨MonoidAlgebra.single a 1, ⟨MonoidAlgebra.isGroupLikeElem_single_one a, ?_, ?_⟩, ?_⟩
    · rw [orderSource, MonoidAlgebra.mapDomainBialgHom_single]
      rfl
    · rw [orderTarget, MonoidAlgebra.mapDomainBialgHom_single]
      rfl
    · intro g hg
      obtain ⟨b, hb, rfl⟩ := endpoints g hg
      have e : b = a := Subtype.ext hb
      rw [e]
  · rintro ⟨g, hg, _⟩
    obtain ⟨a, ha, _⟩ := endpoints g hg
    have hp : a.val.1 ≤ a.val.2 := a.property
    rw [ha] at hp
    exact hp
