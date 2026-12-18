import OMAReductions.R_mo_433449_R1

/- Credit: @bigdegenenergy -/

open OMA.S_mo_433449 (SubIso Extends homogeneity)

private theorem all_extend {G : Type} [Group G] [IsSimpleGroup G]
    (hc : ∀ x y : G, x * y = y * x) (t : SubIso G) : Extends t := by
  have hcases (H : Subgroup G) : H = ⊥ ∨ H = ⊤ := by
    apply IsSimpleGroup.eq_bot_or_eq_top_of_normal
    refine ⟨?_⟩
    intro n hn g
    simpa only [hc g n, mul_assoc, mul_inv_cancel, mul_one] using hn
  rcases t with ⟨H, K, e⟩
  rcases hcases H with rfl | rfl
  · refine ⟨MulEquiv.refl G, ?_⟩
    intro h
    have hh : h = 1 := Subsingleton.elim _ _
    subst h
    change (1 : G) = ((e 1 : K) : G)
    rw [map_one]
    rfl
  · rcases hcases K with rfl | rfl
    · exfalso
      obtain ⟨x, y, hxy⟩ := exists_pair_ne G
      let f : G ≃* (⊥ : Subgroup G) := Subgroup.topEquiv.symm.trans e
      exact hxy (f.injective (Subsingleton.elim _ _))
    · refine ⟨(Subgroup.topEquiv.symm.trans e).trans Subgroup.topEquiv, ?_⟩
      intro h
      change (Subgroup.topEquiv (e (Subgroup.topEquiv.symm (Subgroup.topEquiv h)))) =
        (Subgroup.topEquiv (e h))
      rw [MulEquiv.symm_apply_apply]

theorem OMA.solution : OMA.R_mo_433449_R1.H1 := by
  intro G _ hfin hs hc
  letI : Finite G := hfin
  letI : IsSimpleGroup G := hs
  letI : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G))
    SetLike.coe_injective
  letI : Nonempty (SubIso G) := ⟨⟨⊥, ⊥, MulEquiv.refl _⟩⟩
  let e : SubIso G ≃ {t : SubIso G // Extends t} :=
    { toFun := fun t => ⟨t, all_extend hc t⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold homogeneity
  rw [← Nat.card_congr e, div_self]
  exact_mod_cast (Nat.card_pos (α := SubIso G)).ne'
