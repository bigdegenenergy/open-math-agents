import OMAStatements.S_mo_509693

/-! Credit: @bigdegenenergy. -/

namespace OMA.R_mo_509693_R1

open OMA.S_mo_509693 (hasFiniteIndexLowerCentralSeries virtuallyNilpotentWithHirschBound)
open scoped Pointwise

universe u v

/-- In the just-infinite case a finite-index subgroup already has the desired
lower central series property, without passing to a quotient. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G],
    (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N.FiniteIndex) →
    (∃ K : Subgroup G, K.Normal ∧ Infinite K ∧ hasFiniteIndexLowerCentralSeries K) →
    ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧ Infinite H ∧ hasFiniteIndexLowerCentralSeries H

/-- The remaining lifting problem: when there is an infinite proper quotient,
find a subgroup mapping onto a finite-index part of the quotient by a qualifying
normal subgroup, with only a finite intersection with that normal subgroup. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] [Group.ResiduallyFinite G] (h : ℕ),
    (⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n) = ⊥ →
    (∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊥ →
      virtuallyNilpotentWithHirschBound (G ⧸ N) h) →
    (∃ K : Subgroup G, K.Normal ∧ Infinite K ∧ hasFiniteIndexLowerCentralSeries K) →
    (∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Infinite (G ⧸ N)) →
    ∃ K L : Subgroup G, K.Normal ∧ Infinite K ∧ hasFiniteIndexLowerCentralSeries K ∧
      Finite (K ⊓ L : Subgroup G) ∧ (K ⊔ L).FiniteIndex

theorem justInfiniteCase : H1 := by
  intro G _ hj ⟨K, hn, hi, hc⟩
  have hne : K ≠ ⊥ := by
    intro h
    subst K
    exact (not_infinite_iff_finite.mpr (inferInstance : Finite (⊥ : Subgroup G))) hi
  exact ⟨K, hn, hj K hn hne, hi, hc⟩

private theorem avoidFiniteSubgroup {G : Type u} [Group G] [Group.ResiduallyFinite G]
    (A : Subgroup G) [Finite A] :
    ∃ F : Subgroup G, F.FiniteIndex ∧ A ⊓ F = ⊥ := by
  classical
  have hex (a : {a : A // (a : G) ≠ 1}) :
      ∃ F : Subgroup G, F.FiniteIndex ∧ ((a : A) : G) ∉ F :=
    Group.residuallyFinite_iff_exists_finiteIndex.mp inferInstance _ a.property
  choose f hfi hf using hex
  refine ⟨⨅ a, f a, Subgroup.finiteIndex_iInf hfi, le_antisymm ?_ bot_le⟩
  intro x hx
  rw [Subgroup.mem_bot]
  by_contra hne
  exact hf ⟨⟨x, hx.1⟩, hne⟩ (Subgroup.mem_iInf.mp hx.2 _)

private theorem finiteIndex_join_restrict {G : Type u} [Group G]
    (K L F : Subgroup G) [K.Normal] [F.FiniteIndex] [(K ⊔ L).FiniteIndex] :
    (K ⊔ (L ⊓ F)).FiniteIndex := by
  let H := K ⊔ (L ⊓ F)
  let p := QuotientGroup.mk' K
  have hker : p.ker = K := QuotientGroup.ker_mk' K
  have hz : K.map p = ⊥ :=
    (congrArg (fun J : Subgroup G => J.map p) hker).symm.trans (Subgroup.map_ker_self p)
  have hmap : (K ⊔ L).map p = L.map p := by simp [Subgroup.map_sup, hz]
  have heq : (H.map p).comap p = H := by
    apply Subgroup.comap_map_eq_self
    rw [hker]
    exact le_sup_left
  have hrel : H.relIndex (K ⊔ L) = H.relIndex L := by
    rw [← heq, Subgroup.relIndex_comap, Subgroup.relIndex_comap, hmap]
  have hfL : (L ⊓ F).relIndex L ≠ 0 := by
    rw [Subgroup.inf_relIndex_left]
    exact (inferInstance : (F.subgroupOf L).FiniteIndex).index_ne_zero
  have hHL : H.relIndex L ≠ 0 :=
    ne_zero_of_dvd_ne_zero hfL
      (Subgroup.relIndex_dvd_of_le_left L (le_sup_right : L ⊓ F ≤ H))
  have hle : H ≤ K ⊔ L := sup_le_sup_left inf_le_left K
  refine ⟨?_⟩
  rw [← Subgroup.relIndex_mul_index hle, hrel]
  exact mul_ne_zero hHL Subgroup.FiniteIndex.index_ne_zero

private theorem lowerCentralFinite_of_equiv {A : Type u} {B : Type v} [Group A] [Group B]
    (e : A ≃* B) (hA : hasFiniteIndexLowerCentralSeries A) :
    hasFiniteIndexLowerCentralSeries B := by
  intro n
  have hm : ((⊤ : Subgroup A).lowerCentralSeries n).map (e : A →* B) =
      (⊤ : Subgroup B).lowerCentralSeries n := by
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _ e.surjective]
  rw [← hm, Subgroup.finiteIndex_iff, Subgroup.index_map_equiv]
  exact (hA n).index_ne_zero

private theorem subgroup_complement_of_disjoint {G : Type u} [Group G]
    (K L : Subgroup G) [K.Normal] (hd : K ⊓ L = ⊥) :
    (K.subgroupOf (K ⊔ L)).IsComplement' (L.subgroupOf (K ⊔ L)) := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · rw [disjoint_iff]
    apply le_antisymm _ bot_le
    intro x hx
    have hmem : (x : G) ∈ K ⊓ L := ⟨hx.1, hx.2⟩
    rw [hd, Subgroup.mem_bot] at hmem
    exact Subgroup.mem_bot.mpr (Subtype.ext hmem)
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨k, hk, l, hl, hkl⟩ := Subgroup.mem_sup_of_normal_left.mp x.property
    refine Set.mem_mul.mpr ⟨⟨k, (show K ≤ K ⊔ L from le_sup_left) hk⟩, hk,
      ⟨l, (show L ≤ K ⊔ L from le_sup_right) hl⟩, hl, ?_⟩
    exact Subtype.ext hkl

/-- The cyclic-series formulation of the Hirsch bound is invariant under group isomorphism. -/
private theorem hirschBound_comap {A : Type u} {B : Type v} [Group A] [Group B]
    (e : A ≃* B) {h : ℕ} (hb : virtuallyNilpotentWithHirschBound B h) :
    virtuallyNilpotentWithHirschBound A h := by
  classical
  obtain ⟨N, hidx, hnil, r, s, hs0, hsr, hle, hstep, hcard⟩ := hb
  letI : Group.IsNilpotent N := hnil
  let T := N.comap (e : A →* B)
  let d : T ≃* N := MulEquiv.ofBijective ((e : A →* B).subgroupComap N)
    ⟨fun _ _ he => Subtype.ext (e.injective (congrArg Subtype.val he)),
      MonoidHom.subgroupComap_surjective_of_surjective _ _ e.surjective⟩
  have hidxT : T.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_comap_of_surjective _ e.surjective]
    exact hidx.index_ne_zero
  have hnilT := Group.nilpotent_of_surjective (d.symm : N →* T) d.symm.surjective
  let t (i : ℕ) := (s i).comap (d : T →* N)
  have ht0 : t 0 = ⊤ := by simp [t, hs0]
  have htr : t r = ⊥ := by
    dsimp only [t]
    rw [hsr]
    exact MonoidHom.ker_eq_bot _ d.injective
  have hlet (i : Fin r) : t (i.val + 1) ≤ t i.val := Subgroup.comap_mono (hle i)
  choose hsN hsC using hstep
  letI srcNormal (i : Fin r) : ((s (i.val + 1)).subgroupOf (s i.val)).Normal := hsN i
  let d' (i : Fin r) : t i.val ≃* s i.val :=
    MulEquiv.ofBijective ((d : T →* N).subgroupComap (s i.val))
      ⟨fun _ _ he => Subtype.ext (d.injective (congrArg Subtype.val he)),
        MonoidHom.subgroupComap_surjective_of_surjective _ _ d.surjective⟩
  letI trgNormal (i : Fin r) : ((t (i.val + 1)).subgroupOf (t i.val)).Normal :=
    (hsN i).comap (d' i : t i.val →* s i.val)
  let qe (i : Fin r) :
      (t i.val ⧸ (t (i.val + 1)).subgroupOf (t i.val)) ≃*
        (s i.val ⧸ (s (i.val + 1)).subgroupOf (s i.val)) :=
    QuotientGroup.congr _ _ (d' i) (by
      have heq : (t (i.val + 1)).subgroupOf (t i.val) =
          ((s (i.val + 1)).subgroupOf (s i.val)).comap (d' i : t i.val →* s i.val) := rfl
      rw [heq]
      exact Subgroup.map_comap_eq_self_of_surjective
        (f := (d' i : t i.val →* s i.val)) (d' i).surjective _)
  refine ⟨T, hidxT, hnilT, r, t, ht0, htr, hlet, ?_, ?_⟩
  · intro i
    letI := hsC i
    exact ⟨trgNormal i, isCyclic_of_surjective (qe i).symm (qe i).symm.surjective⟩
  · exact (Nat.card_congr (Equiv.subtypeEquivRight fun i => (qe i).toEquiv.infinite_iff)).le.trans hcard

/-- Finite generation allows both hypotheses to be stated over small groups. -/
private theorem nearComplement_of_cases (h1 : H1) (h2 : H2)
    {G : Type u} [Group G] [Group.FG G] [Group.ResiduallyFinite G] (h : ℕ)
    (hnil : (⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n) = ⊥)
    (hq : ∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊥ →
      virtuallyNilpotentWithHirschBound (G ⧸ N) h)
    (hK : ∃ K : Subgroup G, K.Normal ∧ Infinite K ∧ hasFiniteIndexLowerCentralSeries K) :
    ∃ K L : Subgroup G, K.Normal ∧ Infinite K ∧ hasFiniteIndexLowerCentralSeries K ∧
      Finite (K ⊓ L : Subgroup G) ∧ (K ⊔ L).FiniteIndex := by
  classical
  obtain ⟨n, ⟨P⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp (inferInstance : Group.FG G)
  letI : Small.{0} G := small_of_surjective P.lift_val_surjective
  let S := Shrink.{0} G
  let e : G ≃* S := Shrink.mulEquiv.symm
  letI : Group.FG S := Group.fg_of_surjective (f := (e : G →* S)) e.surjective
  letI : Group.ResiduallyFinite S := Group.residuallyFinite_iff_exists_finiteIndex.mpr (by
    intro g hg
    have hne : e.symm g ≠ 1 := fun he => hg (e.symm.injective (he.trans e.symm.map_one.symm))
    obtain ⟨F, hF, hnF⟩ := Group.residuallyFinite_iff_exists_finiteIndex.mp inferInstance _ hne
    refine ⟨F.comap (e.symm : S →* G), ?_, hnF⟩
    rw [Subgroup.finiteIndex_iff, Subgroup.index_comap_of_surjective _ e.symm.surjective]
    exact hF.index_ne_zero)
  have hKS : ∃ K : Subgroup S, K.Normal ∧ Infinite K ∧ hasFiniteIndexLowerCentralSeries K := by
    obtain ⟨K, hnK, hiK, hcK⟩ := hK
    exact ⟨K.map (e : G →* S), hnK.map _ e.surjective,
      (e.subgroupMap K).toEquiv.infinite_iff.mp hiK,
      lowerCentralFinite_of_equiv (e.subgroupMap K) hcK⟩
  have lifts : ∃ K L : Subgroup S, K.Normal ∧ Infinite K ∧ hasFiniteIndexLowerCentralSeries K ∧
      Finite (K ⊓ L : Subgroup S) ∧ (K ⊔ L).FiniteIndex := by
    by_cases hj : ∀ N : Subgroup S, N.Normal → N ≠ ⊥ → N.FiniteIndex
    · obtain ⟨K, hnK, hidx, hi, hc⟩ := h1 S hj hKS
      refine ⟨K, ⊥, hnK, hi, hc, ?_, ?_⟩
      · rw [inf_bot_eq]
        infer_instance
      · simpa using hidx
    · have hlarge : ∃ N : Subgroup S, N.Normal ∧ N ≠ ⊥ ∧ Infinite (S ⧸ N) := by
        by_contra hn
        apply hj
        intro N hN hne
        exact Subgroup.finiteIndex_iff_finite_quotient.mpr
          (not_infinite_iff_finite.mp (fun hi => hn ⟨N, hN, hne, hi⟩))
      refine h2 S h ?_ ?_ hKS hlarge
      · have hm (i : ℕ) : ((⊤ : Subgroup G).lowerCentralSeries i).map (e : G →* S) =
            (⊤ : Subgroup S).lowerCentralSeries i := by
          rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _ e.surjective]
        simp_rw [← hm]
        rw [← Subgroup.map_iInf _ e.injective, hnil, Subgroup.map_bot]
      · intro N hN hne
        letI := hN
        let M := N.comap (e : G →* S)
        letI : M.Normal := hN.comap _
        have heq : M.map (e : G →* S) = N :=
          Subgroup.map_comap_eq_self_of_surjective e.surjective _
        have hneM : M ≠ ⊥ := by
          intro hm
          apply hne
          rw [← heq, hm, Subgroup.map_bot]
        exact hirschBound_comap (QuotientGroup.congr M N e heq).symm (hq M inferInstance hneM)
  obtain ⟨K, L, hNK, hiK, hcK, hiKL, hidxKL⟩ := lifts
  refine ⟨K.map (e.symm : S →* G), L.map (e.symm : S →* G), hNK.map _ e.symm.surjective,
    (e.symm.subgroupMap K).toEquiv.infinite_iff.mp hiK,
    lowerCentralFinite_of_equiv (e.symm.subgroupMap K) hcK, ?_, ?_⟩
  · rw [← Subgroup.map_inf K L _ e.symm.injective]
    exact (e.symm.subgroupMap (K ⊓ L)).toEquiv.finite_iff.mp hiKL
  · rw [← Subgroup.map_sup, Subgroup.finiteIndex_iff, Subgroup.index_map_equiv]
    exact hidxKL.index_ne_zero

theorem main : H1 → H2 → type_of% @OMA.S_mo_509693.main := by
  intro h1 h2 G _ _ _ h hnil hq hK
  obtain ⟨K, L, hnorm, hi, hc, hfinite, hKL⟩ := nearComplement_of_cases h1 h2 h hnil hq hK
  letI : K.Normal := hnorm
  letI : Finite (K ⊓ L : Subgroup G) := hfinite
  letI : (K ⊔ L).FiniteIndex := hKL
  obtain ⟨F, hF, hd⟩ := avoidFiniteSubgroup (K ⊓ L)
  letI : F.FiniteIndex := hF
  let L₀ := L ⊓ F
  let H := K ⊔ L₀
  have hidx : H.FiniteIndex := finiteIndex_join_restrict K L F
  have hdisj : K ⊓ L₀ = ⊥ := by simpa only [L₀, inf_assoc] using hd
  let A := K.subgroupOf H
  let B := L₀.subgroupOf H
  letI : A.Normal := Subgroup.normal_subgroupOf
  let e : A ≃* K := Subgroup.subgroupOfEquivOfLe le_sup_left
  have hiA : Infinite A := Infinite.of_injective e.symm e.symm.injective
  have hcA : hasFiniteIndexLowerCentralSeries A := lowerCentralFinite_of_equiv e.symm hc
  have hcomp : A.IsComplement' B := subgroup_complement_of_disjoint K L₀ hdisj
  let action : B →* MulAut A :=
    A.normalizerMonoidHom.comp (Subgroup.inclusion (A.normalizer_eq_top ▸ le_top))
  refine ⟨H, hidx, ⊥, inferInstance, A, B, inferInstance, inferInstance, action, hiA, hcA, ⟨?_⟩⟩
  exact QuotientGroup.quotientBot.trans (SemidirectProduct.mulEquivSubgroup hcomp).symm

end OMA.R_mo_509693_R1
