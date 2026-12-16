import OMAReductions.R_mo_61391_R1

/-! Credit: @bigdegenenergy. -/

open OMA.S_mo_61391 (permDist)

private theorem separatingSubgroup {G : Type} [Group G] [Group.ResiduallyFinite G]
    (F : Finset G) : ∃ N : FiniteIndexNormalSubgroup G, ∀ g ∈ F, g ≠ 1 → g ∉ N := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      exact ⟨FiniteIndexNormalSubgroup.ofSubgroup ⊤, by simp⟩
  | @insert a F _ ih =>
      obtain ⟨N, hN⟩ := ih
      by_cases ha : a = 1
      · refine ⟨N, ?_⟩
        intro g hg hg1
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact (hg1 ha).elim
        · exact hN g hg hg1
      · obtain ⟨M, hM⟩ := Group.exists_finiteIndexNormalSubgroup_notMem a ha
        refine ⟨M ⊓ N, ?_⟩
        intro g hg hg1 hgMN
        change g ∈ M ∧ g ∈ N at hgMN
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact hM hgMN.1
        · exact hN g hg hg1 hgMN.2

theorem OMA.solution : OMA.R_mo_61391_R1.H1 := by
  classical
  intro G _ hRF F ε hε
  let : Group.ResiduallyFinite G := hRF
  obtain ⟨N, hN⟩ := separatingSubgroup F
  let Q := G ⧸ N.toSubgroup
  let : Fintype Q := Fintype.ofFinite Q
  let n := Fintype.card Q
  let e : Q ≃ Fin n := Fintype.equivFin Q
  let q : G →* Q := QuotientGroup.mk' N.toSubgroup
  -- Conjugate the quotient's left regular action to an action on `Fin n`.
  let φ : G →* Equiv.Perm (Fin n) :=
    e.permCongrHom.toMonoidHom.comp ((MulAction.toPermHom Q Q).comp q)
  refine ⟨n, φ, ?_, ?_⟩
  · intro g _ h _
    rw [map_mul]
    simpa [permDist] using hε
  · intro g hg hg1
    have hq : q g ≠ 1 := fun heq => hN g hg hg1 ((QuotientGroup.eq_one_iff g).mp heq)
    have hmove (i : Fin n) : φ g i ≠ (1 : Equiv.Perm (Fin n)) i := by
      intro hi
      change e (q g * e.symm i) = i at hi
      have hp : q g * e.symm i = 1 * e.symm i := by
        rw [one_mul, ← e.symm_apply_apply (q g * e.symm i), hi]
      exact hq (mul_right_cancel hp)
    have hn : (n : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card Q ≠ 0)
    have hd : permDist (φ g) 1 = 1 := by
      rw [permDist, Finset.filter_true_of_mem (fun i _ => hmove i), Finset.card_univ,
        Fintype.card_fin, div_self hn]
    rw [hd]
    linarith
