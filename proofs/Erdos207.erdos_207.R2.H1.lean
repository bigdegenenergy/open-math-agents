import OMAReductions.R_Erdos207_erdos_207_R2

/- Credit: @bigdegenenergy. -/

open Finset

namespace Erdos207AffineProof

private lemma triple_zero (k : ℕ) (x : Fin k → ZMod 3) : x + x + x = 0 := by
  funext i
  change x i + x i + x i = 0
  calc
    _ = (3 : ZMod 3) * x i := by ring
    _ = 0 := by rw [show (3 : ZMod 3) = 0 by decide, zero_mul]

/-- Use the zero-sum triples of the affine space, with vertices relabeled by `Fin`. -/
private lemma affine_design (k : ℕ) :
    ∃ H : Finset (Finset (Fin (3 ^ k))), H.IsBlockDesign 2 3 := by
  classical
  let V := Fin (3 ^ k)
  let e : V ≃ (Fin k → ZMod 3) := Fintype.equivOfCardEq (by simp [V])
  let H : Finset (Finset V) := (univ.powersetCard 3).filter
    (fun A ↦ ∑ v ∈ A, e v = 0)
  have hmem (A : Finset V) : A ∈ H ↔ A.card = 3 ∧ ∑ v ∈ A, e v = 0 := by
    simp [H]
  refine ⟨H, fun A hA ↦ ((hmem A).1 hA).1, ?_⟩
  intro S hS
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hS
  let z := e.symm (-(e x + e y))
  have hsum : e x + e y + e z = 0 := by simp [z]
  have hzy : z ≠ y := by
    intro h
    apply hxy
    apply e.injective
    apply add_left_cancel (a := e y + e y)
    calc
      e y + e y + e x = e x + e y + e z := by rw [h]; ac_rfl
      _ = 0 := hsum
      _ = e y + e y + e y := (triple_zero k (e y)).symm
  have hzx : z ≠ x := by
    intro h
    apply hxy.symm
    apply e.injective
    apply add_left_cancel (a := e x + e x)
    calc
      e x + e x + e y = e x + e y + e z := by rw [h]; ac_rfl
      _ = 0 := hsum
      _ = e x + e x + e x := (triple_zero k (e x)).symm
  refine ⟨{z, x, y}, ⟨(hmem _).2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact card_eq_three.mpr ⟨z, x, y, hzx, hzy, hxy, rfl⟩
  · simpa [sum_insert, hzx, hzy, hxy, add_comm, add_left_comm, add_assoc] using hsum
  · exact subset_insert _ _
  · rintro A ⟨hA, hsub⟩
    obtain ⟨hcard, hzero⟩ := (hmem A).1 hA
    have hdiff : (A \ {x, y}).card = 1 := by
      rw [card_sdiff_of_subset hsub, hcard, hS]
    obtain ⟨w, hw⟩ := card_eq_one.mp hdiff
    have hwp : w ∈ A \ {x, y} := by rw [hw]; exact mem_singleton_self _
    have hwne := (mem_sdiff.mp hwp).2
    have hwx : w ≠ x := by simpa using fun h : w = x ↦ hwne (by simp [h])
    have hwy : w ≠ y := by simpa using fun h : w = y ↦ hwne (by simp [h])
    have hdecomp := sdiff_union_of_subset hsub
    rw [hw, singleton_union] at hdecomp
    rw [← hdecomp] at hzero ⊢
    have hwzero : e x + e y + e w = 0 := by
      simpa [sum_insert, hwx, hwy, hxy, add_comm, add_left_comm, add_assoc] using hzero
    rw [show w = z from e.injective (add_left_cancel (hwzero.trans hsum.symm))]

private lemma small_families {V : Type*} [DecidableEq V] {H : Finset (Finset V)}
    (hH : H.IsBlockDesign 2 3) (E : Finset (Finset V)) (hE : E ⊆ H)
    (hlo : 2 ≤ E.card) (hhi : E.card ≤ 3) : E.card + 3 ≤ (E.biUnion id).card := by
  have hinter {A B : Finset V} (hA : A ∈ H) (hB : B ∈ H) (hne : A ≠ B) :
      (A ∩ B).card ≤ 1 := by
    by_contra! h
    obtain ⟨S, hS, hc⟩ := le_card_iff_exists_subset_card.mp (show 2 ≤ (A ∩ B).card by omega)
    obtain ⟨C, _, hu⟩ := hH.2 S hc
    exact hne ((hu A ⟨hA, hS.trans inter_subset_left⟩).trans
      (hu B ⟨hB, hS.trans inter_subset_right⟩).symm)
  have hcases : E.card = 2 ∨ E.card = 3 := by omega
  rcases hcases with hc | hc
  · obtain ⟨A, B, hne, rfl⟩ := card_eq_two.mp hc
    have hA := hE (show A ∈ ({A, B} : Finset _) by simp)
    have hB := hE (show B ∈ ({A, B} : Finset _) by simp)
    rw [hc, biUnion_insert, singleton_biUnion]
    change 2 + 3 ≤ (A ∪ B).card
    have := card_union_add_card_inter A B
    have := hinter hA hB hne
    have := hH.1 A hA
    have := hH.1 B hB
    omega
  · obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := card_eq_three.mp hc
    have hA := hE (show A ∈ ({A, B, C} : Finset _) by simp)
    have hB := hE (show B ∈ ({A, B, C} : Finset _) by simp)
    have hC := hE (show C ∈ ({A, B, C} : Finset _) by simp)
    rw [hc, biUnion_insert, biUnion_insert, singleton_biUnion]
    change 3 + 3 ≤ (A ∪ (B ∪ C)).card
    have hI : (A ∩ (B ∪ C)).card ≤ 2 := by
      rw [inter_union_distrib_left]
      exact (card_union_le _ _).trans (Nat.add_le_add (hinter hA hB hAB) (hinter hA hC hAC))
    have := card_union_add_card_inter A (B ∪ C)
    have := card_union_add_card_inter B C
    have := hinter hB hC hBC
    have := hH.1 A hA
    have := hH.1 B hB
    have := hH.1 C hC
    omega

end Erdos207AffineProof

theorem OMA.solution : OMA.R_Erdos207_erdos_207_R2.H1 := by
  intro k
  obtain ⟨H, hH⟩ := Erdos207AffineProof.affine_design k
  exact ⟨H, hH, fun E hE ↦ Erdos207AffineProof.small_families hH E hE⟩
