import OMAReductions.R_mo_239974_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_239974 (dualEulerTotient)

private theorem twiceIndexLe {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hHK : H ≤ K) (hKH : ¬ K ≤ H) : 2 * K.index ≤ H.index := by
  have hmul := Subgroup.relIndex_mul_index hHK
  have hne : H.relIndex K ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hmul
    exact Subgroup.index_ne_zero_of_finite hmul.symm
  have hne' : H.relIndex K ≠ 1 := fun h => hKH (Subgroup.relIndex_eq_one.mp h)
  have hle : 2 ≤ H.relIndex K := by omega
  calc
    2 * K.index ≤ H.relIndex K * K.index := Nat.mul_le_mul_right _ hle
    _ = H.index := hmul

theorem OMA.solution : OMA.R_mo_239974_R1.H1 := by
  intro G _ _ H e
  have hempty : (e.symm ∅ : Subgroup G) = H := by
    apply le_antisymm _ (e.symm ∅).2.1
    change e.symm ∅ ≤ (⟨H, le_rfl, le_top⟩ : Set.Icc H ⊤)
    simpa only [e.symm_apply_apply] using
      e.symm.monotone (Finset.empty_subset (e ⟨H, le_rfl, le_top⟩))
  have hfull : (e.symm ({0, 1} : Finset (Fin 2)) : Subgroup G) = ⊤ := by
    have huniv : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
    rw [huniv]
    apply le_antisymm le_top
    change (⟨⊤, le_top, le_rfl⟩ : Set.Icc H ⊤) ≤ e.symm Finset.univ
    simpa only [e.symm_apply_apply] using
      e.symm.monotone (Finset.subset_univ (e ⟨⊤, le_top, le_rfl⟩))
  have half (S : Finset (Fin 2)) (hS : S ≠ ∅) :
      2 * (e.symm S : Subgroup G).index ≤ H.index := by
    apply twiceIndexLe (e.symm S).2.1
    intro h
    have h' : e.symm S ≤ e.symm ∅ := by
      change (e.symm S : Subgroup G) ≤ (e.symm ∅ : Subgroup G)
      rwa [hempty]
    exact hS (Finset.subset_empty.mp (e.symm.le_iff_le.mp h'))
  have h0 := half {0} (by decide)
  have h1 := half {1} (by decide)
  have hEnum : (Finset.univ : Finset (Finset (Fin 2))) =
      {∅, {0}, {1}, {0, 1}} := by decide
  have ha : (∅ : Finset (Fin 2)) ∉ ({ {0}, {1}, {0, 1} } : Finset (Finset (Fin 2))) :=
    by decide
  have hb : ({0} : Finset (Fin 2)) ∉ ({ {1}, {0, 1} } : Finset (Finset (Fin 2))) :=
    by decide
  have hc : ({1} : Finset (Fin 2)) ∉ ({ {0, 1} } : Finset (Finset (Fin 2))) :=
    by decide
  have hcard : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  unfold dualEulerTotient
  rw [hEnum, Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_insert hc,
    Finset.sum_singleton, Finset.card_empty, Finset.card_singleton, Finset.card_singleton,
    hcard, hempty, hfull, Subgroup.index_top]
  norm_num
  omega
