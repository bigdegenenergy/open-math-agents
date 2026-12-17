import OMAStatements.S_mo_483541

open OMA.S_mo_483541

theorem OMA.solution : type_of% @OMA.S_mo_483541.main := by
  intro k _ _ _
  classical
  let U (i : Fin 2) : Set (NeronPolygon k 2) :=
    {p | ∃ t : kˣ, p = Sum.inr (i, t)}
  have hU (i : Fin 2) : zOpen (U i) := by
    intro j hj
    obtain ⟨p, hp, hl⟩ := hj
    change ∃ t : kˣ, p = Sum.inr (i, t) at hp
    obtain ⟨t, rfl⟩ := hp
    change j = i at hl
    subst j
    have he : {t : kˣ | Sum.inr (i, t) ∉ U i} = ∅ := by
      ext s
      have hs : Sum.inr (i, s) ∈ U i := ⟨s, rfl⟩
      simp [hs]
    rw [he]
    exact Set.finite_empty
  refine ⟨⟨0, Sum.inl 0⟩, ⟨1, Sum.inr (0, 1)⟩, rfl, ?_⟩
  rintro ⟨f, hf, hc⟩
  have hfin (i : Fin 2) : {t : kˣ | f (Sum.inr (0, t)) ∉ U i}.Finite := by
    apply hc (U i) (hU i) 0
    obtain ⟨p, hp⟩ := hf (Sum.inr (i, 1))
    refine ⟨p, ?_, ?_⟩
    · change f p ∈ U i
      rw [hp]
      exact ⟨1, rfl⟩
    · cases p with
      | inl j => exact Or.inl (Fin.eq_zero j).symm
      | inr q => exact (Fin.eq_zero q.1).symm
  have hall : (Set.univ : Set kˣ).Finite := by
    apply ((hfin 0).union (hfin 1)).subset
    intro t _
    apply or_iff_not_imp_left.mpr
    intro h
    have h0 : f (Sum.inr (0, t)) ∈ U 0 := not_not.mp h
    change f (Sum.inr (0, t)) ∉ U 1
    intro h1
    obtain ⟨s, hs⟩ := h0
    obtain ⟨r, hr⟩ := h1
    have he : (0 : Fin 2) = 1 := congrArg Prod.fst (Sum.inr.inj (hs.symm.trans hr))
    exact (by decide : (0 : Fin 2) ≠ 1) he
  exact Set.infinite_univ hall
