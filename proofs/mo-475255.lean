import OMAStatements.S_mo_475255

open OMA.S_mo_475255
open Set Topology

namespace OMA.P_mo_475255

lemma compactSphere : CompactSpace SphereTwo := by
  have hI : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
  apply isCompact_iff_compactSpace.mp
  refine ((hI.prod hI).prod hI).of_isClosed_subset
    (isClosed_eq (by unfold sqRadius; fun_prop) continuous_const) ?_
  intro p hp
  change p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 = 1 at hp
  change ((-1 ≤ p.1.1 ∧ p.1.1 ≤ 1) ∧ (-1 ≤ p.1.2 ∧ p.1.2 ≤ 1)) ∧
    (-1 ≤ p.2 ∧ p.2 ≤ 1)
  have hx : p.1.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.1.2, sq_nonneg p.2]
  have hy : p.1.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.1.1, sq_nonneg p.2]
  have hz : p.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2]
  have bounds (x : ℝ) (h : x ^ 2 ≤ 1) : -1 ≤ x ∧ x ≤ 1 := by
    constructor
    · by_contra! h'
      nlinarith [sq_nonneg (x + 1)]
    · by_contra! h'
      nlinarith [sq_nonneg (x - 1)]
  exact ⟨⟨bounds _ hx, bounds _ hy⟩, bounds _ hz⟩

lemma project_injective : Function.Injective diskProject := by
  intro s t h
  have hxy : s.val.val.1 = t.val.val.1 := congrArg Subtype.val h
  have hs := s.val.property
  have ht := t.val.property
  rw [hxy] at hs
  have hz : s.val.val.2 ^ 2 = t.val.val.2 ^ 2 := by linarith
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext hxy
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with h | h
  · exact h
  · exact le_antisymm (by linarith [s.property, t.property])
      (by linarith [s.property, t.property])

lemma project_surjective : Function.Surjective diskProject := by
  intro p
  have hs := Real.sq_sqrt (sub_nonneg.mpr p.property)
  let s : South := ⟨⟨(p.val, -Real.sqrt (1 - sqRadius p.val)), by
    dsimp
    rw [neg_sq, hs]
    ring⟩, neg_nonpos.mpr (Real.sqrt_nonneg _)⟩
  exact ⟨s, Subtype.ext rfl⟩

lemma project_equator {s : South} (h : sqRadius (diskProject s).val = 1) :
    s.val.val.2 = 0 := by
  change sqRadius s.val.val.1 = 1 at h
  have hs := s.val.property
  nlinarith

end OMA.P_mo_475255

open OMA.P_mo_475255

theorem OMA.solution : type_of% @OMA.S_mo_475255.main := by
  classical
  intro e he hfront
  letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  letI : CompactSpace SphereTwo := compactSphere
  letI : CompactSpace South :=
    isCompact_iff_compactSpace.mp
      ((isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const).isCompact)
  letI : CompactSpace (Outside e) :=
    isCompact_iff_compactSpace.mp (isOpen_interior.isClosed_compl.isCompact)
  let f : (South × TorusTwo) ⊕ (Outside e × TorusTwo) → TorusTwo × TorusTwo :=
    Sum.elim (fun a => (e (diskProject a.1), a.2)) (fun b => (b.1.val, b.2))
  have hcont : Continuous f := by
    apply continuous_sum_dom.mpr
    have hp : Continuous diskProject := by
      unfold diskProject
      fun_prop
    exact ⟨(he.toIsEmbedding.continuous.comp (hp.comp continuous_fst)).prodMk continuous_snd,
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd⟩
  have hrel : ∀ a b, seam e a b → f a = f b := by
    rintro (⟨s,t⟩ | ⟨p,u⟩) (⟨s',t'⟩ | ⟨p',u'⟩) h
    · exact False.elim h
    · exact Prod.ext h.2.1 h.2.2
    · exact False.elim h
    · exact False.elim h
  have hrespect : ∀ a b, Relation.EqvGen (seam e) a b → f a = f b := by
    intro a b h
    induction h with
    | rel a b h => exact hrel a b h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hcross (s : South) (p : Outside e) (h : e (diskProject s) = p.val) :
      s.val.val.2 = 0 := by
    have hp : p.val ∈ frontier (range e) := by
      rw [he.isClosed_range.frontier_eq]
      exact ⟨⟨diskProject s, h⟩, p.property⟩
    rw [hfront] at hp
    obtain ⟨d, hd, hdp⟩ := hp
    have hsd : diskProject s = d := he.toIsEmbedding.injective (h.trans hdp.symm)
    exact project_equator (hsd ▸ hd)
  have hfiber : ∀ a b, f a = f b → Relation.EqvGen (seam e) a b := by
    rintro (⟨s,t⟩ | ⟨p,u⟩) (⟨s',t'⟩ | ⟨p',u'⟩) h
    · have hs : s = s' :=
        project_injective (he.toIsEmbedding.injective (congrArg Prod.fst h))
      have ht : t = t' := congrArg Prod.snd h
      subst s'
      subst t'
      exact .refl _
    · have hp : e (diskProject s) = p'.val := congrArg Prod.fst h
      exact .rel _ _ ⟨hcross s p' hp, hp, congrArg Prod.snd h⟩
    · have hp : e (diskProject s') = p.val := congrArg Prod.fst h.symm
      exact .symm _ _ (.rel _ _ ⟨hcross s' p hp, hp, congrArg Prod.snd h.symm⟩)
    · have hp : p = p' := Subtype.ext (congrArg Prod.fst h)
      have hu : u = u' := congrArg Prod.snd h
      subst p'
      subst u'
      exact .refl _
  let g : Quotient (Relation.EqvGen.setoid (seam e)) → TorusTwo × TorusTwo :=
    Quotient.lift f hrespect
  have hbij : Function.Bijective g := by
    constructor
    · intro a b hab
      obtain ⟨a, rfl⟩ := Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Quotient.mk_surjective b
      exact Quotient.sound (hfiber a b hab)
    · rintro ⟨p,t⟩
      by_cases hp : p ∈ interior (range e)
      · obtain ⟨d, hd⟩ := interior_subset hp
        obtain ⟨s, hs⟩ := project_surjective d
        exact ⟨Quotient.mk _ (Sum.inl (s,t)), Prod.ext ((congrArg e hs).trans hd) rfl⟩
      · exact ⟨Quotient.mk _ (Sum.inr (⟨p,hp⟩,t)), rfl⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hbij)
    (hcont.quotient_lift hrespect)⟩
