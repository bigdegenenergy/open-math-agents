import OMAStatements.S_mo_470913

/-! Proof of OMA.S_mo_470913.main. Credit: @bigdegenenergy. -/

namespace OMAProof470913

open Set

theorem supp_lemma {A B : Type*} (D : (A →₀ ℤ) →+ (B →₀ ℤ)) (x : A →₀ ℤ) (b : B)
    (h : D x b ≠ 0) : ∃ a, x a ≠ 0 ∧ D (Finsupp.single a 1) b ≠ 0 := by
  by_contra hne
  push_neg at hne
  apply h
  rw [← Finsupp.sum_single x, map_finsuppSum]
  unfold Finsupp.sum
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro a ha
  have hxa : x a ≠ 0 := Finsupp.mem_support_iff.mp ha
  show (D (Finsupp.single a (x a))) b = 0
  rw [← Finsupp.smul_single_one, map_zsmul, Finsupp.smul_apply, hne a hxa, smul_zero]

universe uu vv

theorem closed_lemma {X : Type uu} [TopologicalSpace X] {A B : Type vv}
    (U : A → Set X) (V : B → Set X) (D : (A →₀ ℤ) →+ (B →₀ ℤ))
    (hF : OMA.S_mo_470913.Faces U V D) (x : A →₀ ℤ) (S : Set X) (hS : IsClosed S)
    (hx : OMA.S_mo_470913.Inside U x S) (b : B) (hb : D x b ≠ 0) : V b ⊆ S := by
  obtain ⟨a, ha, hDa⟩ := supp_lemma D x b hb
  exact (hF a b hDa).trans (closure_minimal (hx a ha) hS)

end OMAProof470913

open OMAProof470913 in
theorem OMA.solution : type_of% @OMA.S_mo_470913.main := by
  intro X _ A B C U V D d f T t c z w hf ht0 htT hAd hFa hdD hDc hdz hz hw
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    rw [OMA.S_mo_470913.lowerCut, Finsupp.filter_apply] at ha
    split_ifs at ha with h
    · exact h
    · exact absurd rfl ha
  · intro a ha y hy
    rw [Finsupp.sub_apply, OMA.S_mo_470913.lowerCut, Finsupp.filter_apply] at ha
    split_ifs at ha with h
    · simp at ha
    · show t ≤ f y
      by_contra hlt
      push_neg at hlt
      apply h
      intro x hx
      show f x ≤ t
      by_contra hgt
      push_neg at hgt
      have hpc := (hAd a).1.image f hf.continuousOn
      have hmem : t ∈ f '' U a :=
        hpc.Icc_subset ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ ⟨hlt.le, hgt.le⟩
      obtain ⟨p, hp, hpt⟩ := hmem
      have := (hAd a).2 ⟨p, hp, hpt⟩ x hx
      linarith
  · intro l hl
    obtain ⟨hl1, hl2⟩ := hl
    show OMA.S_mo_470913.Inside V (D l + z) {x | f x = t} ∧ d (D l + z) = 0 ∧
      D l = (D l + z) - z ∧ D (c - l) = w - (D l + z)
    have heq : D l + z = w - D (c - l) := by
      rw [map_sub, hDc]; abel
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b hb p hp
      show f p = t
      have h1 : f p ≤ t := by
        rw [Finsupp.add_apply] at hb
        by_cases hz0 : z b = 0
        · rw [hz0, add_zero] at hb
          have := closed_lemma U V D hFa l {x | f x ≤ t}
            (isClosed_le hf continuous_const) hl1 b hb hp
          exact this
        · have : f p = 0 := hz b hz0 hp
          linarith
      have h2 : t ≤ f p := by
        rw [heq, Finsupp.sub_apply] at hb
        by_cases hw0 : w b = 0
        · rw [hw0, zero_sub, neg_ne_zero] at hb
          have := closed_lemma U V D hFa (c - l) {x | t ≤ f x}
            (isClosed_le continuous_const hf) hl2 b hb hp
          exact this
        · have : f p = T := hw b hw0 hp
          linarith
      exact le_antisymm h1 h2
    · rw [map_add, hdD, hdz, add_zero]
    · abel
    · rw [map_sub, hDc]; abel
  · intro s l r hst hl hr
    constructor
    · intro a ha p hp
      rw [Finsupp.sub_apply] at ha
      constructor
      · by_cases h : (c - l) a = 0
        · rw [Finsupp.sub_apply, sub_eq_zero] at h
          have hcr : (c - r) a ≠ 0 := by
            rw [Finsupp.sub_apply, sub_ne_zero]
            intro hc
            apply ha
            rw [← hc, h, sub_self]
          have : t ≤ f p := hr.2 a hcr hp
          linarith
        · exact hl.2 a h hp
      · by_cases h : r a = 0
        · have hla : l a ≠ 0 := by
            intro h'
            apply ha
            rw [h, h', sub_self]
          have : f p ≤ s := hl.1 a hla hp
          linarith
        · exact hr.1 a h hp
    · rw [map_sub]; abel
