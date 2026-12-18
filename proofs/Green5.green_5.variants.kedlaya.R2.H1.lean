import OMAReductions.R_Green5_green_5_variants_kedlaya_R2
import Mathlib.GroupTheory.Index

/-! # A product-free half of a group with an index-two subgroup -/

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_Green5_green_5_variants_kedlaya_R2.H1 := by
  classical
  intro G _ _ K hK
  let S : Finset G := Finset.univ.filter (fun x => x ∉ K)
  have hmem (x : G) : x ∈ (S : Set G) ↔ x ∉ K := by
    simp [S]
  refine ⟨S, ?_, ?_⟩
  · rw [isProductFree_iff]
    intro a ha b hb hab
    have ha' := (hmem a).mp ha
    have hb' := (hmem b).mp hb
    exact (hmem (a * b)).mp hab
      ((Subgroup.mul_mem_iff_of_index_two hK).mpr ⟨fun h => (ha' h).elim,
        fun h => (hb' h).elim⟩)
  · let _ : Fintype K := Fintype.ofFinite K
    have hcard := K.index_mul_card
    rw [hK, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
      (fun x => x ∈ K)
    rw [← Fintype.card_subtype (fun x => x ∈ K), Finset.card_univ] at hsplit
    change Fintype.card K + S.card = Fintype.card G at hsplit
    omega
