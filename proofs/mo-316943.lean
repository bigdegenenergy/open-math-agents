import OMAStatements.S_mo_316943

open OMA.S_mo_316943

namespace OMA.P_mo_316943

open Cardinal Heyting

abbrev I := Set OmegaTwo

def Good (s : Set (I × Bool)) : Prop :=
  (∀ i b c, (i, b) ∈ s → (i, c) ∈ s → b = c) ∧ #s ≤ #OmegaTwo

def P : Type := {s : Set (I × Bool) // Good s}

instance : PartialOrder P where
  le x y := y.1 ⊆ x.1
  le_refl x := Set.Subset.refl x.1
  le_trans _ _ _ h1 h2 := h2.trans h1
  le_antisymm _ _ h1 h2 := Subtype.ext (Set.Subset.antisymm h2 h1)

theorem le_def {x y : P} : x ≤ y ↔ y.1 ⊆ x.1 := Iff.rfl

abbrev L := LowerSet P

noncomputable instance cba : CompleteBooleanAlgebra (Regular L) where
  __ := (inferInstance : BooleanAlgebra (Regular L))
  sSup S := Regular.toRegular (sSup (Regular.val '' S))
  sInf S := Regular.toRegular (sInf (Regular.val '' S))
  isLUB_sSup S := by
    refine ⟨fun a ha => ?_, fun a h => ?_⟩
    · rw [← Regular.toRegular_coe a]
      exact Regular.toRegular.monotone (le_sSup (Set.mem_image_of_mem _ ha))
    · exact (Regular.gi.gc _ _).2 (sSup_le (by
        rintro _ ⟨b, hb, rfl⟩; exact Regular.coe_le_coe.2 (h hb)))
  isGLB_sInf S := by
    refine ⟨fun a ha => ?_, fun a h => ?_⟩
    · exact (Regular.gi.gc _ _).2 (sInf_le (Set.mem_image_of_mem _ ha))
    · rw [← Regular.toRegular_coe a]
      exact Regular.toRegular.monotone (le_sInf (by
        rintro _ ⟨b, hb, rfl⟩; exact Regular.coe_le_coe.2 (h hb)))

theorem hω : ℵ₀ ≤ #OmegaTwo := by
  rw [Cardinal.mk_toType, Ordinal.card_omega]
  exact Cardinal.aleph0_le_aleph _

def e : P := ⟨∅, by simp [Good]⟩

theorem union_good {ι : Type} (F : ι → P) (hc : ∀ i j, F i ≤ F j ∨ F j ≤ F i)
    (hs : #ι ≤ #OmegaTwo) : Good (⋃ i, (F i).1) := by
  refine ⟨?_, ?_⟩
  · intro a b c hb hc'
    simp only [Set.mem_iUnion] at hb hc'
    obtain ⟨i, hi⟩ := hb
    obtain ⟨j, hj⟩ := hc'
    rcases hc i j with h | h
    · exact (F i).2.1 a b c hi (h hj)
    · exact (F j).2.1 a b c (h hi) hj
  · calc #(⋃ i, (F i).1) ≤ sum fun i => #(F i).1 := Cardinal.mk_iUnion_le_sum_mk
      _ ≤ sum fun _ : ι => #OmegaTwo := Cardinal.sum_le_sum _ _ (fun i => (F i).2.2)
      _ = #ι * #OmegaTwo := Cardinal.sum_const' _ _
      _ ≤ #OmegaTwo * #OmegaTwo := by gcongr
      _ = #OmegaTwo := Cardinal.mul_eq_self hω

noncomputable def U {ι : Type} (F : ι → P) : P :=
  @dite _ (Good (⋃ i, (F i).1)) (Classical.dec _) (fun h => ⟨_, h⟩) (fun _ => e)

theorem U_le {ι : Type} (F : ι → P) (hc : ∀ i j, F i ≤ F j ∨ F j ≤ F i)
    (hs : #ι ≤ #OmegaTwo) (i : ι) : U F ≤ F i := by
  have hg := union_good F hc hs
  have hU : U F = ⟨_, hg⟩ := by unfold U; exact dif_pos hg
  rw [hU]
  exact Set.subset_iUnion (fun i => (F i).1) i

theorem not_both (D : L) (y : P) (h1 : y ∈ Dᶜ) (h2 : y ∈ Dᶜᶜ) : False := by
  have : y ∈ Dᶜ ⊓ Dᶜᶜ := LowerSet.mem_inf_iff.2 ⟨h1, h2⟩
  rw [inf_compl_eq_bot] at this
  exact LowerSet.notMem_bot this

theorem mem_compl_of (D : L) (y : P) (h : ∀ z ≤ y, z ∉ D) : y ∈ Dᶜ := by
  have : LowerSet.Iic y ≤ Dᶜ := by
    rw [le_compl_iff_disjoint_right, disjoint_iff]
    ext z
    simp only [LowerSet.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, LowerSet.coe_bot,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hz
    exact h z (LowerSet.mem_Iic_iff.1 hz)
  exact LowerSet.Iic_le.1 this

theorem dense_of (D : L) (y : P) (hy : y ∈ Dᶜᶜ) : ∃ z ≤ y, z ∈ D := by
  by_contra h
  push_neg at h
  exact not_both D y (mem_compl_of D y h) hy

theorem bot_lt_of_mem (q : Regular L) (x : P) (hx : x ∈ (q : L)) : ⊥ < q := by
  refine bot_lt_iff_ne_bot.2 (fun h => ?_)
  rw [h, Regular.coe_bot] at hx
  exact LowerSet.notMem_bot hx

theorem toReg_le (q : Regular L) (x : P) (hx : x ∈ (q : L)) :
    Regular.toRegular (LowerSet.Iic x) ≤ q :=
  (Regular.gi.gc _ _).2 (LowerSet.Iic_le.2 hx)

theorem mem_toReg (x : P) : x ∈ ((Regular.toRegular (LowerSet.Iic x) : Regular L) : L) := by
  rw [Regular.coe_toRegular]
  exact le_compl_compl (a := LowerSet.Iic x) (LowerSet.mem_Iic_iff.2 le_rfl)

theorem exists_mem (p : Regular L) (hp : ⊥ < p) : ∃ y, y ∈ (p : L) := by
  by_contra h
  push_neg at h
  apply hp.ne'
  apply Regular.coe_injective
  rw [Regular.coe_bot]
  ext y
  simp [h y]

end OMA.P_mo_316943

open OMA.P_mo_316943 Cardinal Heyting
theorem OMA.solution : type_of% @OMA.S_mo_316943.main := by
  classical
  refine ⟨Regular L, inferInstance, ?_, ?_, ?_⟩
  · refine nontrivial_of_lt (⊥ : Regular L) ⊤ (bot_lt_of_mem ⊤ e ?_)
    rw [Regular.coe_top]
    exact LowerSet.mem_top
  · intro p hp
    obtain ⟨y, hy⟩ := exists_mem p hp
    have hfresh : ∃ i : I, ∀ b, (i, b) ∉ y.1 := by
      by_contra h
      push_neg at h
      have hsurj : Function.Surjective (fun a : y.1 => a.1.1) := by
        intro i
        obtain ⟨b, hb⟩ := h i
        exact ⟨⟨(i, b), hb⟩, rfl⟩
      have h1 : #I ≤ #y.1 := Cardinal.mk_le_of_surjective hsurj
      have h2 : #OmegaTwo < #I := by
        rw [Cardinal.mk_set]; exact Cardinal.cantor _
      exact absurd (h1.trans y.2.2) (not_le.2 h2)
    obtain ⟨i, hi⟩ := hfresh
    let ex : Bool → P := fun b => ⟨insert (i, b) y.1, by
      refine ⟨?_, ?_⟩
      · intro j c d hc hd
        simp only [Set.mem_insert_iff, Prod.mk.injEq] at hc hd
        rcases hc with ⟨rfl, rfl⟩ | hc <;> rcases hd with ⟨hj, rfl⟩ | hd
        · rfl
        · exact absurd hd (hi _)
        · subst hj; exact absurd hc (hi _)
        · exact y.2.1 j c d hc hd
      · calc #(insert (i, b) y.1 : Set (I × Bool)) ≤ #y.1 + 1 := Cardinal.mk_insert_le
          _ ≤ #OmegaTwo + 1 := by gcongr; exact y.2.2
          _ = #OmegaTwo := Cardinal.add_one_eq hω⟩
    have hex0 : ∀ b, ex b ≤ y := fun b => Set.subset_insert _ _
    have hex0p : ∀ b, ex b ∈ (p : L) := fun b => (p : L).lower (hex0 b) hy
    refine ⟨Regular.toRegular (LowerSet.Iic (ex true)),
      bot_lt_of_mem _ _ (mem_toReg _), lt_of_le_of_ne (toReg_le p _ (hex0p true)) ?_⟩
    intro heq
    have h2 : ex false ∈ ((Regular.toRegular (LowerSet.Iic (ex true)) : Regular L) : L) := by
      rw [heq]; exact hex0p false
    rw [Regular.coe_toRegular] at h2
    refine not_both _ _ (mem_compl_of _ _ ?_) h2
    intro z hz hz2
    have hz2' : z ≤ ex true := LowerSet.mem_Iic_iff.1 hz2
    have a1 : (i, true) ∈ z.1 := hz2' (Set.mem_insert _ _)
    have a2 : (i, false) ∈ z.1 := hz (Set.mem_insert _ _)
    exact absurd (z.2.1 i _ _ a1 a2) (by decide)
  · intro p hp f hf
    obtain ⟨y₀, hy₀⟩ := exists_mem p hp
    let D : OmegaTwo → Set P := fun β => {z | ∃ n, z ∈ ((f β n : Regular L) : L)}
    have hdense : ∀ β, ∀ y ∈ (p : L), ∃ z ≤ y, z ∈ D β := by
      intro β y hy
      have hy' : y ∈ ((⨆ n, f β n : Regular L) : L) := by rw [(hf β).1]; exact hy
      change y ∈ ((Regular.toRegular (sSup (Regular.val '' Set.range (f β))) : Regular L) : L)
        at hy'
      rw [Regular.coe_toRegular] at hy'
      obtain ⟨z, hz, hzD⟩ := dense_of _ y hy'
      refine ⟨z, hz, ?_⟩
      rw [LowerSet.mem_sSup_iff] at hzD
      obtain ⟨s, ⟨_, ⟨n, rfl⟩, rfl⟩, hs⟩ := hzD
      exact ⟨n, hs⟩
    let step : OmegaTwo → (OmegaTwo → P) → P := fun β F =>
      if h : ∃ z, z ≤ U F ∧ z ∈ D β then h.choose else U F
    let seq : OmegaTwo → P := (wellFounded_lt (α := OmegaTwo)).fix
      (fun β ih => step β (fun γ => if h : γ < β then ih γ h else y₀))
    have hseq : ∀ β, seq β = step β (fun γ => if γ < β then seq γ else y₀) := by
      intro β
      rw [show seq β = _ from (wellFounded_lt (α := OmegaTwo)).fix_eq _ β]
      first | rfl | (congr 1; funext γ; split_ifs <;> rfl)
    have hclaim : ∀ β, seq β ≤ y₀ ∧ (∀ γ < β, seq β ≤ seq γ) ∧ seq β ∈ D β := by
      intro β
      induction β using (wellFounded_lt (α := OmegaTwo)).induction with
      | _ β ih =>
      let F : OmegaTwo → P := fun γ => if γ < β then seq γ else y₀
      have hc : ∀ γ δ, F γ ≤ F δ ∨ F δ ≤ F γ := by
        intro γ δ
        simp only [F]
        by_cases hγ : γ < β <;> by_cases hδ : δ < β <;> simp only [hγ, hδ, if_true, if_false]
        · rcases lt_trichotomy γ δ with h | h | h
          · exact Or.inr ((ih δ hδ).2.1 γ h)
          · subst h; exact Or.inl le_rfl
          · exact Or.inl ((ih γ hγ).2.1 δ h)
        · exact Or.inl (ih γ hγ).1
        · exact Or.inr (ih δ hδ).1
        · exact Or.inl le_rfl
      have hU : ∀ γ, U F ≤ F γ := U_le F hc le_rfl
      have hUy : U F ≤ y₀ := by
        have := hU β
        simpa [F] using this
      have hUp : U F ∈ (p : L) := (p : L).lower hUy hy₀
      have hex : ∃ z, z ≤ U F ∧ z ∈ D β := by
        obtain ⟨z, hz, hzD⟩ := hdense β _ hUp
        exact ⟨z, hz, hzD⟩
      have hsb : seq β = hex.choose := by
        rw [hseq β]
        simp only [step]
        rw [dif_pos hex]
      rw [hsb]
      refine ⟨hex.choose_spec.1.trans hUy, ?_, hex.choose_spec.2⟩
      intro γ hγ
      have := hex.choose_spec.1.trans (hU γ)
      simpa [F, hγ] using this
    have hcomp : ∀ γ δ, seq γ ≤ seq δ ∨ seq δ ≤ seq γ := by
      intro γ δ
      rcases lt_trichotomy γ δ with h | h | h
      · exact Or.inr ((hclaim δ).2.1 γ h)
      · subst h; exact Or.inl le_rfl
      · exact Or.inl ((hclaim γ).2.1 δ h)
    let x := U seq
    have hx : ∀ β, x ≤ seq β := U_le seq hcomp le_rfl
    have hne : Nonempty OmegaTwo := by
      rw [← Cardinal.mk_ne_zero_iff]
      exact (Cardinal.aleph0_pos.trans_le hω).ne'
    obtain ⟨β₀⟩ := hne
    have hxp : x ∈ (p : L) := (p : L).lower ((hx β₀).trans (hclaim β₀).1) hy₀
    have hxn : ∀ α, ∃ n, x ∈ ((f α n : Regular L) : L) := by
      intro α
      obtain ⟨n, hn⟩ := (hclaim α).2.2
      exact ⟨n, ((f α n : Regular L) : L).lower (hx α) hn⟩
    choose N hN using hxn
    refine ⟨fun α => {N α}, Regular.toRegular (LowerSet.Iic x),
      bot_lt_of_mem _ _ (mem_toReg _), toReg_le p _ hxp, ?_⟩
    intro α
    simp only [Finset.mem_singleton, iSup_iSup_eq_left]
    exact toReg_le _ _ (hN α)
