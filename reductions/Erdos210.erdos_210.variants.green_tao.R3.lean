import FormalConjectures.ErdosProblems.«210»

/-!
# Green–Tao bound: the near-pencil reduction

Credit: @bigdegenenergy.
-/

namespace OMA.R_Erdos210_erdos_210_variants_green_tao_R3

open EuclideanGeometry
open scoped Classical

/-- Every noncollinear near-pencil has at least one ordinary line per point
other than the exceptional point. -/
def H1 : Prop :=
  ∀ (s : Finset ℝ²) (p : ℝ²), p ∈ s → ¬ Collinear ℝ (s : Set ℝ²) →
    Collinear ℝ (s.erase p : Set ℝ²) → s.card - 1 ≤ (ordinaryLines s).card

/-- The uniform large-cardinality bound for configurations that remain
noncollinear after any one point is removed. -/
def H2 : Prop :=
  ∃ N : ℕ, 3 ≤ N ∧ ∀ s : Finset ℝ², N ≤ s.card →
    ¬ Collinear ℝ (s : Set ℝ²) →
    (∀ p ∈ s, ¬ Collinear ℝ (s.erase p : Set ℝ²)) →
    s.card ≤ 2 * (ordinaryLines s).card

/-- Each point of the collinear deletion determines a distinct ordinary
line through the exceptional point. -/
theorem near_pencil_bound : H1 := by
  intro s p hp hnc hc
  have hout : p ∉ affineSpan ℝ (s.erase p : Set ℝ²) := by
    intro hm
    apply hnc
    have hi := (collinear_insert_iff_of_mem_affineSpan hm).2 hc
    simpa only [← Finset.coe_insert, Finset.insert_erase hp] using hi
  have unique_point (q : ℝ²) (hq : q ∈ s.erase p) (r : ℝ²)
      (hr : r ∈ s.erase p) (hrline : r ∈ line[ℝ, p, q]) : r = q := by
    by_contra hne
    have hsub : line[ℝ, r, q] ≤ affineSpan ℝ (s.erase p : Set ℝ²) :=
      affineSpan_le.mpr (by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact subset_affineSpan ℝ _ hr
        · exact subset_affineSpan ℝ _ hq)
    have heq : line[ℝ, r, q] = line[ℝ, p, q] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hrline (right_mem_affineSpan_pair _ _ _) hne
    exact hout (hsub (heq.symm ▸ left_mem_affineSpan_pair ℝ p q))
  have hinj : Set.InjOn (fun q : ℝ² => line[ℝ, p, q]) (s.erase p : Set ℝ²) := by
    intro q hq r hr heq
    change line[ℝ, p, q] = line[ℝ, p, r] at heq
    apply unique_point r hr q hq
    rw [← heq]
    exact right_mem_affineSpan_pair ℝ p q
  have hlines : (s.erase p).image (fun q => line[ℝ, p, q]) ⊆ ordinaryLines s := by
    intro L hL
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨hqp, hqs⟩ := Finset.mem_erase.mp hq
    apply mem_ordinaryLines.mpr
    refine ⟨⟨p, hp, q, hqs, hqp.symm, rfl⟩, ?_⟩
    have hf : s.filter (fun r => r ∈ line[ℝ, p, q]) = {p, q} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hrs, hrline⟩
        by_cases he : r = p
        · exact Or.inl he
        · exact Or.inr (unique_point q hq r (Finset.mem_erase.mpr ⟨he, hrs⟩) hrline)
      · rintro (he | he)
        · subst r
          exact ⟨hp, left_mem_affineSpan_pair ℝ p q⟩
        · subst r
          exact ⟨hqs, right_mem_affineSpan_pair ℝ p q⟩
    rw [hf]
    simp [hqp.symm]
  calc
    s.card - 1 = (s.erase p).card := (Finset.card_erase_of_mem hp).symm
    _ = ((s.erase p).image (fun q => line[ℝ, p, q])).card :=
      (Finset.card_image_iff.mpr hinj).symm
    _ ≤ (ordinaryLines s).card := Finset.card_le_card hlines

theorem main : H1 → H2 → type_of% @Erdos210.erdos_210.variants.green_tao := by
  intro hnear hrest
  apply Erdos210.green_tao_iff.mpr
  obtain ⟨N, hN, hrest⟩ := hrest
  refine ⟨N, hN, ?_⟩
  intro s hs hnc
  by_cases h : ∃ p ∈ s, Collinear ℝ (s.erase p : Set ℝ²)
  · obtain ⟨p, hp, hc⟩ := h
    have hb := hnear s p hp hnc hc
    omega
  · exact hrest s hs hnc (fun p hp hc => h ⟨p, hp, hc⟩)

end OMA.R_Erdos210_erdos_210_variants_green_tao_R3
