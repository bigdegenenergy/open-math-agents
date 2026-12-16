import OMAStatements.S_mo_509760

-- Credit: @bigdegenenergy.
namespace OMA.R_mo_509760_R1

open scoped Pointwise
open OMA.S_mo_509760 (VirtuallyNilpotentWithHirschBound HasSplitInfinitePerfectSubgroup)

/-- An infinite cyclic quotient splits over its kernel. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (K : Subgroup G) [K.Normal],
    Nonempty ((G ⧸ K) ≃* Multiplicative ℤ) →
    ∃ g : G, K.IsComplement' (Subgroup.zpowers g)

/-- The remaining case has no infinite perfect normal kernel with infinite cyclic quotient. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] [Group.ResiduallyFinite G] (h : ℕ),
    (∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ →
      VirtuallyNilpotentWithHirschBound (G ⧸ N) h) →
    (∃ K : Subgroup G, K.Normal ∧ Infinite K ∧ Group.IsPerfect K) →
    (∀ (K : Subgroup G) [K.Normal], Infinite K → Group.IsPerfect K →
      ¬ Nonempty ((G ⧸ K) ≃* Multiplicative ℤ)) →
    ∃ F : Subgroup G, F.FiniteIndex ∧
      ∃ (N : Subgroup F) (normal : N.Normal),
        letI := normal
        HasSplitInfinitePerfectSubgroup (F ⧸ N)

theorem split_cyclic : H1 := by
  intro G _ K _ he
  obtain ⟨e⟩ := he
  let f : G →* Multiplicative ℤ := e.toMonoidHom.comp (QuotientGroup.mk' K)
  have hf : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective K)
  obtain ⟨g, hg⟩ := hf (Multiplicative.ofAdd (1 : ℤ))
  have hp (n : ℤ) : f (g ^ n) = Multiplicative.ofAdd n := by
    rw [map_zpow, hg]
    apply Multiplicative.toAdd.injective
    rw [Int.toAdd_zpow]
    exact one_mul n
  have hk (x : G) : f x = 1 ↔ x ∈ K := by
    change e (QuotientGroup.mk' K x) = 1 ↔ x ∈ K
    rw [← e.map_one, e.injective.eq_iff]
    exact QuotientGroup.eq_one_iff x
  refine ⟨g, Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_⟩
  · rw [disjoint_iff_inf_le]
    intro x hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx.2
    have hn := (hk (g ^ n)).2 hx.1
    rw [hp] at hn
    have hn' : n = 0 := hn
    simp [hn']
  · apply Set.eq_univ_of_forall
    intro x
    let n : ℤ := Multiplicative.toAdd (f x)
    refine Set.mem_mul.mpr ⟨x * (g ^ n)⁻¹, (hk _).mp ?_, g ^ n,
      Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩, by simp⟩
    rw [map_mul, map_inv, hp]
    exact mul_inv_cancel _

private theorem split_of_equiv {A B : Type} [Group A] [Group B] (e : A ≃* B)
    (hs : HasSplitInfinitePerfectSubgroup A) : HasSplitInfinitePerfectSubgroup B := by
  obtain ⟨K, L, hN, hI, hP, hc⟩ := hs
  let K' := K.map e.toMonoidHom
  let L' := L.map e.toMonoidHom
  let ek : K ≃* K' := K.equivMapOfInjective e.toMonoidHom e.injective
  have : Group.IsPerfect K := hP
  refine ⟨K', L', Subgroup.Normal.map hN e.toMonoidHom e.surjective,
    Infinite.of_injective ek ek.injective, ?_, ?_⟩
  · exact Group.IsPerfect.ofSurjective (f := ek.toMonoidHom) ek.surjective
  · apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    · rw [disjoint_iff_inf_le]
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hx.1
      obtain ⟨b, hb, hab⟩ := Subgroup.mem_map.mp hx.2
      have hab' : b = a := e.injective hab
      have ha' : a = 1 := Subgroup.mem_bot.mp ((disjoint_iff_inf_le.mp hc.disjoint) ⟨ha, hab' ▸ hb⟩)
      simp [ha']
    · apply Set.eq_univ_of_forall
      intro x
      have hmul : (K : Set A) * (L : Set A) = Set.univ :=
        Subgroup.IsComplement.mul_eq (show Subgroup.IsComplement (K : Set A) (L : Set A) from hc)
      have hx : e.symm x ∈ (K : Set A) * (L : Set A) := by rw [hmul]; trivial
      obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hx
      exact Set.mem_mul.mpr ⟨e a, Subgroup.mem_map.mpr ⟨a, ha, rfl⟩,
        e b, Subgroup.mem_map.mpr ⟨b, hb, rfl⟩, by rw [← e.map_mul, hab, e.apply_symm_apply]⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_509760.main := by
  classical
  intro h1 h2 G _ _ _ h hquot hperf
  by_cases hs : ∃ (K : Subgroup G) (hn : K.Normal),
    letI := hn
    Infinite K ∧ Group.IsPerfect K ∧ Nonempty ((G ⧸ K) ≃* Multiplicative ℤ)
  · obtain ⟨K, hn, hi, hp, he⟩ := hs
    letI := hn
    obtain ⟨g, hg⟩ := h1 G K he
    refine ⟨⊤, inferInstance, ⊥, inferInstance, ?_⟩
    exact split_of_equiv (Subgroup.topEquiv.symm.trans QuotientGroup.quotientBot.symm)
      ⟨K, Subgroup.zpowers g, hn, hi, hp, hg⟩
  · apply h2 G h hquot hperf
    intro K hn hi hp he
    exact hs ⟨K, hn, hi, hp, he⟩

end OMA.R_mo_509760_R1
