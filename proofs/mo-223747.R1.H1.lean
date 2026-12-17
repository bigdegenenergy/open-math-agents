import OMAReductions.R_mo_223747_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_223747

private theorem coprod_fg_for_amalgam {A B : Type*} [Group A] [Group B]
    [Group.FG A] [Group.FG B] : Group.FG (Monoid.Coprod A B) := by
  obtain ⟨s, hs, hsf⟩ := Group.fg_iff.mp (inferInstance : Group.FG A)
  obtain ⟨t, ht, htf⟩ := Group.fg_iff.mp (inferInstance : Group.FG B)
  let i : A →* Monoid.Coprod A B := Monoid.Coprod.inl
  let j : B →* Monoid.Coprod A B := Monoid.Coprod.inr
  refine Group.fg_iff.mpr ⟨i '' s ∪ j '' t, ?_, (hsf.image i).union (htf.image j)⟩
  rw [Subgroup.closure_union, ← MonoidHom.map_closure, ← MonoidHom.map_closure, hs, ht]
  simpa only [Subgroup.closure_union, ← MonoidHom.coe_range, Subgroup.closure_eq,
    MonoidHom.range_eq_map] using
    (Monoid.Coprod.closure_range_inl_union_inr :
      Subgroup.closure (Set.range i ∪ Set.range j) = ⊤)

private theorem preimage_finiteIndex {X G : Type*} [Group X] [Group G]
    (H : Subgroup G) [H.FiniteIndex] (q : X →* G) : (H.comap q).FiniteIndex := by
  apply Subgroup.finiteIndex_iff.mpr
  rw [Subgroup.index_comap]
  haveI : H.IsFiniteRelIndex q.range := Subgroup.isFiniteRelIndex_of_finiteIndex
  exact Subgroup.relIndex_ne_zero

private theorem coprod_comap_top {A B G : Type*} [Group A] [Group B] [Group G]
    (p : Monoid.Coprod A B →* G) (H : Subgroup G) [H.FiniteIndex]
    (hA : ∀ U : Subgroup A, U.FiniteIndex → U = ⊤)
    (hB : ∀ V : Subgroup B, V.FiniteIndex → V = ⊤) : H.comap p = ⊤ := by
  have hL : H.comap (p.comp Monoid.Coprod.inl) = ⊤ := hA _ (preimage_finiteIndex H _)
  have hR : H.comap (p.comp Monoid.Coprod.inr) = ⊤ := hB _ (preimage_finiteIndex H _)
  rw [eq_top_iff]
  intro x _
  refine Monoid.Coprod.induction_on (motive := fun y => y ∈ H.comap p) x ?_ ?_ ?_
  · intro a
    change a ∈ H.comap (p.comp Monoid.Coprod.inl)
    rw [hL]
    exact Subgroup.mem_top a
  · intro b
    change b ∈ H.comap (p.comp Monoid.Coprod.inr)
    rw [hR]
    exact Subgroup.mem_top b
  · intro x y hx hy
    exact (H.comap p).mul_mem hx hy

theorem OMA.solution : OMA.R_mo_223747_R1.H1 := by
  intro A B C _ _ _ _ _ fA fB hA hB hr
  obtain ⟨r, hr⟩ := hr
  let G := amalgamatedFreeProduct fA fB
  let D := Subgroup.normalClosure (amalgamationRelations fA fB)
  let π : Monoid.Coprod A B →* G := QuotientGroup.mk' D
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective D
  letI : Group.FG (Monoid.Coprod A B) := coprod_fg_for_amalgam
  letI : Group.FG G := Group.fg_of_surjective hπ
  have allTop (H : Subgroup G) [H.FiniteIndex] : H = ⊤ := by
    have h := coprod_comap_top π H hA hB
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, rfl⟩ := hπ x
    change y ∈ H.comap π
    rw [h]
    exact Subgroup.mem_top y
  let φ : Monoid.Coprod A B →* A := Monoid.Coprod.lift (MonoidHom.id A) r
  have hD : D ≤ φ.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨c, rfl⟩
    have hc : r (fB c) = fA c := DFunLike.congr_fun hr c
    exact MonoidHom.mem_ker.mpr (by
      simp [φ, hc])
  let p : G →* A := QuotientGroup.lift D φ hD
  have hp : Function.Surjective p := by
    intro a
    refine ⟨π (Monoid.Coprod.inl a), ?_⟩
    calc
      p (π (Monoid.Coprod.inl a)) = φ (Monoid.Coprod.inl a) :=
        QuotientGroup.lift_mk' D hD _
      _ = a := Monoid.Coprod.lift_apply_inl (MonoidHom.id A) r a
  change (Group.rank A : ℝ) - 1 ≤ rankGradient G
  unfold rankGradient
  apply le_csInf
  · exact ⟨_, ⟨⟨⊤, inferInstance, inferInstance⟩, rfl⟩⟩
  · rintro _ ⟨⟨H, hH, hfg⟩, rfl⟩
    letI : H.FiniteIndex := hH
    letI : Group.FG H := hfg
    have ht := allTop H
    let q : H →* A := p.comp H.subtype
    have hq : Function.Surjective q := by
      intro a
      obtain ⟨g, rfl⟩ := hp a
      exact ⟨⟨g, by simp [ht]⟩, rfl⟩
    have hle : (Group.rank A : ℝ) ≤ (Group.rank H : ℝ) := by
      exact_mod_cast Group.rank_le_of_surjective q hq
    have hind : H.index = 1 := by rw [ht, Subgroup.index_top]
    simpa [hind] using sub_le_sub_right hle 1
