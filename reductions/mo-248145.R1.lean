import OMAStatements.S_mo_248145
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.FiniteAbelian.Basic

-- Credit: @bigdegenenergy
namespace OMA.R_mo_248145_R1

open OMA.S_mo_248145 (BaseFA ElemClosure IsLocallyFinite IsSQClosed)
open Group Subgroup

/-- The elementary closure of any base contained in an elementary closure stays in it. -/
def H1 : Prop :=
  ∀ (B D : ∀ (G : Type) [Group G], Prop),
    (∀ (G : Type) [Group G], D G → ElemClosure B G) →
    ∀ (G : Type) [Group G], ElemClosure D G → ElemClosure B G

/-- Local finiteness pulls back along embeddings and descends along surjections. -/
def H2 : Prop :=
  ∀ (G K : Type) [Group G] [Group K] (f : G →* K),
    (Function.Injective f → IsLocallyFinite K → IsLocallyFinite G) ∧
    (Function.Surjective f → IsLocallyFinite G → IsLocallyFinite K)

/-- The derived series puts solvable groups in the elementary amenable class. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G], Group.IsSolvable G → ElemClosure BaseFA G

/-- The finite groups underlying the separating examples. -/
def H4 : Prop :=
  (Group.IsNilpotent (DihedralGroup 4) ∧
    ∃ a b : DihedralGroup 4, a * b ≠ b * a) ∧
  (Group.IsSolvable (Equiv.Perm (Fin 3)) ∧
    ¬ Group.IsNilpotent (Equiv.Perm (Fin 3))) ∧
  ¬ Group.IsSolvable (Equiv.Perm (Fin 5))

section

private lemma base_mem (B : ∀ (G : Type) [Group G], Prop)
    (G : Type) [Group G] (h : B G) : ElemClosure B G := by
  intro C hB _ _ _ _ _
  exact hB G h

private lemma closure_sq (B : ∀ (G : Type) [Group G], Prop) :
    IsSQClosed (ElemClosure B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G K _ _ e h C hB hi hs hq he hu
    exact hi G K e (h C hB hi hs hq he hu)
  · intro G _ K h C hB hi hs hq he hu
    exact hs G K (h C hB hi hs hq he hu)
  · intro G _ N _ h C hB hi hs hq he hu
    exact hq G N (h C hB hi hs hq he hu)

private lemma absorption : H1 := by
  intro B D hD G _ h C hB hi hs hq he hu
  exact h C (fun K _ hk => hD K hk C hB hi hs hq he hu) hi hs hq he hu

private lemma finite_map {G K : Type} [Group G] [Group K] (f : G →* K)
    (P : Subgroup G) [Finite P] : Finite (P.map f) := by
  let F : P → P.map f := fun x => ⟨f x, Subgroup.mem_map_of_mem f x.property⟩
  apply Finite.of_surjective F
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

private lemma local_transport : H2 := by
  classical
  intro G K _ _ f
  constructor
  · intro hf h s
    have eq : (closure (s : Set G)).map f = closure (↑(s.image f) : Set K) := by
      rw [MonoidHom.map_closure, Finset.coe_image]
    let F : closure (s : Set G) → (closure (s : Set G)).map f :=
      fun x => ⟨f x, Subgroup.mem_map_of_mem f x.property⟩
    have : Finite ((closure (s : Set G)).map f) := eq.symm ▸ (h (s.image f))
    exact Finite.of_injective F (fun x y e => Subtype.ext (hf (congrArg Subtype.val e)))
  · intro hf h s
    let t := s.image (Function.surjInv hf)
    have eq : f '' (t : Set G) = (s : Set K) := by
      rw [Finset.coe_image, Set.image_image]
      rw [show (fun x : K => f (Function.surjInv hf x)) = id from
        funext (Function.rightInverse_surjInv hf), Set.image_id]
    have := h t
    rw [← eq, ← MonoidHom.map_closure]
    exact finite_map f (closure (t : Set G))

private lemma solvable_mem_aux :
    ∀ (n : ℕ) (G : Type) [Group G], derivedSeries G n = ⊥ → ElemClosure BaseFA G := by
  intro n
  induction n with
  | zero =>
    intro G _ hn
    rw [derivedSeries_zero] at hn
    apply base_mem
    exact Or.inr fun a b => by
      have ha : a ∈ (⊥ : Subgroup G) := hn ▸ Subgroup.mem_top a
      simp [Subgroup.mem_bot.mp ha]
  | succ n ih =>
    intro G _ hn C hb hi hs hq he hu
    let N := commutator G
    have hshift : ∀ k : ℕ, (derivedSeries N k).map (Subgroup.subtype N) =
        derivedSeries G (k + 1) := by
      intro k
      induction k with
      | zero =>
        rw [derivedSeries_zero N, ← MonoidHom.range_eq_map, N.range_subtype]
        rfl
      | succ k hk =>
        rw [derivedSeries_succ N k, Subgroup.map_commutator, hk, derivedSeries_succ G (k + 1)]
    have hN : derivedSeries N n = ⊥ :=
      (Subgroup.map_injective (Subgroup.subtype_injective N)) (by rw [hshift, hn, Subgroup.map_bot])
    apply he G N (ih N hN C hb hi hs hq he hu)
    have : IsMulCommutative (G ⧸ N) :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr (le_refl N)
    exact hb (G ⧸ N) (Or.inr fun a b => mul_comm' a b)

private lemma solvable_mem : H3 := by
  intro G _ hG
  obtain ⟨n, hn⟩ := hG.solvable
  exact solvable_mem_aux n G hn

set_option maxHeartbeats 1000000 in
private lemma finite_witnesses : H4 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, Equiv.Perm.not_isSolvable_fin_5⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply IsPGroup.isNilpotent (p := 2)
    exact IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; decide)
  · refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0, ?_⟩
    decide
  · let A := alternatingGroup (Fin 3)
    have hc : Nat.card A = 3 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]
      decide
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : IsCyclic A := isCyclic_of_prime_card hc
    have : Group.IsSolvable A := Group.isSolvable_of_comm (fun a b => mul_comm' a b)
    have hk : Equiv.Perm.sign.ker = A := alternatingGroup_eq_sign_ker.symm
    exact Group.isSolvable_of_ker_le_range A.subtype Equiv.Perm.sign (by rw [A.range_subtype, hk])
  · intro h
    apply Group.IsNilpotent.center_ne_bot (G := Equiv.Perm (Fin 3))
    apply le_antisymm ?_ bot_le
    intro p hp
    rw [Subgroup.mem_bot]
    have test : ∀ p : Equiv.Perm (Fin 3),
        Equiv.swap 0 1 * p = p * Equiv.swap 0 1 →
        Equiv.swap 1 2 * p = p * Equiv.swap 1 2 → p = 1 := by decide
    exact test p (Subgroup.mem_center_iff.mp hp _) (Subgroup.mem_center_iff.mp hp _)

private lemma sq_base : IsSQClosed BaseFA := by
  have transport : ∀ (G K : Type) [Group G] [Group K] (f : G →* K),
      Function.Surjective f → BaseFA G → BaseFA K := by
    intro G K _ _ f hf h
    rcases h with h | h
    · exact Or.inl (Finite.of_surjective f hf)
    · refine Or.inr ?_
      intro a b
      obtain ⟨a, rfl⟩ := hf a
      obtain ⟨b, rfl⟩ := hf b
      simpa only [map_mul] using congrArg f (h a b)
  refine ⟨?_, ?_, ?_⟩
  · intro G K _ _ e
    exact transport G K e.toMonoidHom e.surjective
  · intro G _ K h
    rcases h with h | h
    · exact Or.inl (Finite.of_injective K.subtype K.subtype_injective)
    · exact Or.inr (fun a b => Subtype.ext (h a b))
  · intro G _ N _
    exact transport G (G ⧸ N) (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

private lemma sq_nilpotent : IsSQClosed (fun G _ => Group.IsNilpotent G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G K _ _ e h
    exact Group.nilpotent_of_mulEquiv e
  · intro G _ K h
    infer_instance
  · intro G _ N _ h
    infer_instance

private lemma sq_solvable : IsSQClosed (fun G _ => Group.IsSolvable G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G K _ _ e h
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  · intro G _ K h
    infer_instance
  · intro G _ N _ h
    infer_instance

private lemma sq_local (ht : H2) : IsSQClosed IsLocallyFinite := by
  refine ⟨?_, ?_, ?_⟩
  · intro G K _ _ e
    exact (ht G K e.toMonoidHom).2 e.surjective
  · intro G _ K
    exact (ht K G K.subtype).1 K.subtype_injective
  · intro G _ N _
    exact (ht G (G ⧸ N) (QuotientGroup.mk' N)).2 (QuotientGroup.mk'_surjective N)

private lemma local_mem (G : Type) [Group G] (h : IsLocallyFinite G) :
    ElemClosure BaseFA G := by
  classical
  intro C hb hi hs hq he hu
  let F := fun s : Finset G => closure (s : Set G)
  apply hu G (Finset G) F
  · intro i j
    refine ⟨i ∪ j, closure_mono ?_, closure_mono ?_⟩
    · intro x hx
      exact Finset.mem_union_left j hx
    · intro x hx
      exact Finset.mem_union_right i hx
  · apply top_unique
    intro x _
    exact le_iSup F {x} (subset_closure (by simp))
  · exact fun i => hb (F i) (Or.inl (h i))

private lemma local_finite (G : Type) [Group G] [Finite G] : IsLocallyFinite G :=
  fun s => Finite.of_injective (closure (s : Set G)).subtype Subtype.val_injective

private lemma local_prod {G K : Type} [Group G] [Group K]
    (hG : IsLocallyFinite G) (hK : IsLocallyFinite K) : IsLocallyFinite (G × K) := by
  classical
  intro s
  let A := closure ((s.image Prod.fst : Finset G) : Set G)
  let B := closure ((s.image Prod.snd : Finset K) : Set K)
  have le : closure (s : Set (G × K)) ≤ A.prod B := by
    rw [closure_le]
    intro p hp
    exact ⟨subset_closure (Finset.mem_image_of_mem Prod.fst hp),
      subset_closure (Finset.mem_image_of_mem Prod.snd hp)⟩
  have : Finite A := hG _
  have : Finite B := hK _
  let f : closure (s : Set (G × K)) → A × B := fun x =>
    (⟨x.val.1, (le x.property).1⟩, ⟨x.val.2, (le x.property).2⟩)
  exact Finite.of_injective f
    (fun x y e => Subtype.ext (Prod.ext (congrArg (fun p : A × B => p.1.val) e)
      (congrArg (fun p : A × B => p.2.val) e)))

private lemma local_units : IsLocallyFinite (ℕ → ℤˣ) := by
  intro s
  apply CommGroup.finite_of_fg_isMulTorsion
  intro x
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨2, by decide, Subtype.ext (funext fun i => ?_)⟩
  change (x.val i) ^ 2 = 1
  rcases Int.units_eq_one_or (x.val i) with h | h <;> simp [h, pow_two]

private lemma infinite_units : Infinite (ℕ → ℤˣ) := by
  apply Infinite.of_injective (fun n i : ℕ => if i = n then (-1 : ℤˣ) else 1)
  intro m n e
  by_contra h
  have e' := congrFun e m
  simp only [if_neg h] at e'
  exact (by decide : (-1 : ℤˣ) ≠ 1) e'

private lemma not_base_prod {G K : Type} [Group G] [Group K] [Infinite G]
    (h : ∃ a b : K, a * b ≠ b * a) : ¬ BaseFA (G × K) := by
  rintro (hf | hc)
  · exact not_finite (G × K)
  · obtain ⟨a, b, hab⟩ := h
    exact hab (congrArg Prod.snd (hc (1, a) (1, b)))

private lemma noncomm_of_not_nilpotent {G : Type} [Group G]
    (h : ¬ Group.IsNilpotent G) : ∃ a b : G, a * b ≠ b * a := by
  classical
  by_contra hn
  push Not at hn
  let : CommGroup G := { ‹Group G› with mul_comm := hn }
  exact h inferInstance

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_248145.main := by
  intro h1 h2 h3 h4
  have mono : ∀ (B D : ∀ (G : Type) [Group G], Prop),
      (∀ (G : Type) [Group G], B G → D G) →
      ∀ (G : Type) [Group G], ElemClosure B G → ElemClosure D G := by
    intro B D h
    exact h1 D B (fun G _ hg => base_mem D G (h G hg))
  refine ⟨?_, mono, ⟨sq_base, sq_nilpotent, sq_solvable, sq_local h2⟩, ?_, ?_, ?_⟩
  · intro B
    refine ⟨base_mem B, ?_, closure_sq B⟩
    intro G _
    exact ⟨h1 B (ElemClosure B) (fun _ _ h => h) G, base_mem (ElemClosure B) G⟩
  · obtain ⟨⟨hd, hdc⟩, ⟨hs, hn⟩, h5⟩ := h4
    have := hd
    have := hs
    have := infinite_units
    have hsc := noncomm_of_not_nilpotent hn
    refine ⟨⟨inferInstance, not_base_prod hdc⟩,
      ⟨inferInstance, ?_, not_base_prod hsc⟩,
      ⟨local_prod local_units (local_finite _), not_base_prod hsc⟩,
      ⟨local_finite _, h5⟩⟩
    intro h
    exact hn (Group.nilpotent_of_surjective (MonoidHom.snd (Multiplicative ℤ) (Equiv.Perm (Fin 3)))
      (fun p => ⟨(1, p), rfl⟩))
  · intro G _
    exact ⟨h3 G, local_mem G⟩
  · have adjoin : ∀ (D : ∀ (G : Type) [Group G], Prop),
        (∀ (G : Type) [Group G], D G → ElemClosure BaseFA G) →
        ∀ (G : Type) [Group G],
          ElemClosure (fun K _ => BaseFA K ∨ D K) G ↔ ElemClosure BaseFA G := by
      intro D hD G _
      refine ⟨h1 BaseFA _ (fun K _ h => ?_) G, mono BaseFA _ (fun _ _ h => Or.inl h) G⟩
      exact h.elim (base_mem BaseFA K) (hD K)
    intro G _
    exact ⟨adjoin (fun K _ => Group.IsNilpotent K) (fun K _ h => h3 K inferInstance) G,
      adjoin (fun K _ => Group.IsSolvable K) h3 G,
      adjoin IsLocallyFinite local_mem G⟩

end OMA.R_mo_248145_R1
