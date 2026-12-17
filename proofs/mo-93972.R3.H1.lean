import OMAReductions.R_mo_93972_R3

-- Reduction credit: @bigdegenenergy.
-- Extend the support of the large edges in each block to four vertices.
theorem OMA.solution : OMA.R_mo_93972_R3.H1 := by
  intro ℓ r S hsparse
  let U (j : Fin ℓ) : Finset (Fin 8) :=
    Finset.univ.filter (fun k => ∃ i, 8 ≤ (S i).card ∧ (j, k) ∈ S i)
  have extend (j : Fin ℓ) : ∃ T : Finset (Fin 8), U j ⊆ T ∧ T.card = 4 :=
    Finset.exists_superset_card_eq (hsparse j) (by simp)
  choose T hsub hcard using extend
  let A : Finset (Fin ℓ × Fin 8) := Finset.univ.filter (fun x => x.2 ∈ T x.1)
  refine ⟨A, ?_, ?_⟩
  · intro j
    have fiber : A.filter (fun x => x.1 = j) = ({j} : Finset (Fin ℓ)) ×ˢ T j := by
      ext ⟨i, k⟩
      by_cases h : i = j
      · subst i
        simp [A]
      · simp [A, h, Ne.symm h]
    simp [fiber, hcard]
  · intro i hi x hx
    have hu : x.2 ∈ U x.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, hx⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub x.1 hu⟩
