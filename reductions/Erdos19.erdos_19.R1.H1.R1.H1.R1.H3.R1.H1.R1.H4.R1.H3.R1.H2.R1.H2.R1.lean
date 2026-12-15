import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1

namespace E19N13H3H2R1H2Core

open Finset
open scoped Classical


/-! ### Shared Fano Z/7Z Hand-Me-Down Shift Template `M_tmpl` and Filtered Matching `N06` -/

private def isFanoPt (c p : Fin 7) : Bool :=
  p == c || p == c + 1 || p == c + 3

private def fanoTable (a b : Fin 7) : Fin 7 × Fin 7 × (Fin 5 → Fin 7) × (Fin 4 → Fin 7) :=
  match a, b with
  | 0, 0 => (1, 2, ![4, 5, 6, 3, 0], ![2, 4, 5, 6])
  | 0, 1 => (2, 3, ![1, 5, 4, 6, 0], ![2, 4, 5, 6])
  | 0, 2 => (1, 3, ![0, 5, 6, 4, 2], ![2, 4, 5, 6])
  | 0, 3 => (1, 2, ![0, 5, 4, 6, 3], ![2, 4, 5, 6])
  | 0, 4 => (1, 2, ![0, 5, 4, 6, 3], ![2, 4, 5, 6])
  | 0, 5 => (1, 2, ![4, 5, 6, 0, 3], ![2, 4, 5, 6])
  | 0, 6 => (1, 2, ![0, 6, 3, 4, 5], ![2, 4, 5, 6])
  | 1, 0 => (2, 3, ![4, 6, 0, 5, 1], ![2, 4, 5, 6])
  | 1, 1 => (2, 3, ![1, 5, 0, 4, 6], ![2, 4, 5, 6])
  | 1, 2 => (3, 4, ![2, 6, 0, 5, 1], ![2, 4, 5, 6])
  | 1, 3 => (2, 4, ![1, 6, 0, 5, 3], ![2, 4, 5, 6])
  | 1, 4 => (2, 3, ![1, 5, 4, 6, 0], ![2, 4, 5, 6])
  | 1, 5 => (2, 3, ![0, 5, 4, 1, 6], ![2, 4, 5, 6])
  | 1, 6 => (2, 3, ![0, 5, 4, 1, 6], ![2, 4, 5, 6])
  | 2, 0 => (1, 3, ![0, 6, 5, 2, 4], ![2, 4, 5, 6])
  | 2, 1 => (3, 4, ![0, 1, 5, 6, 2], ![2, 4, 5, 6])
  | 2, 2 => (1, 3, ![0, 5, 6, 4, 2], ![2, 4, 5, 6])
  | 2, 3 => (1, 4, ![2, 5, 6, 0, 3], ![2, 4, 6, 5])
  | 2, 4 => (1, 3, ![0, 6, 5, 2, 4], ![2, 4, 5, 6])
  | 2, 5 => (1, 3, ![2, 6, 5, 0, 4], ![2, 4, 5, 6])
  | 2, 6 => (1, 3, ![0, 5, 6, 4, 2], ![2, 4, 5, 6])
  | 3, 0 => (1, 2, ![4, 5, 0, 3, 6], ![2, 4, 5, 6])
  | 3, 1 => (2, 4, ![1, 5, 0, 3, 6], ![2, 4, 5, 6])
  | 3, 2 => (1, 4, ![0, 6, 2, 5, 3], ![2, 4, 5, 6])
  | 3, 3 => (1, 2, ![4, 6, 0, 5, 3], ![2, 4, 5, 6])
  | 3, 4 => (1, 2, ![4, 5, 6, 0, 3], ![2, 4, 5, 6])
  | 3, 5 => (1, 2, ![4, 5, 0, 3, 6], ![2, 4, 5, 6])
  | 3, 6 => (1, 2, ![3, 5, 0, 4, 6], ![2, 4, 5, 6])
  | 4, 0 => (1, 2, ![4, 5, 0, 3, 6], ![2, 4, 5, 6])
  | 4, 1 => (2, 3, ![0, 5, 1, 6, 4], ![2, 4, 5, 6])
  | 4, 2 => (1, 3, ![2, 5, 0, 4, 6], ![2, 4, 5, 6])
  | 4, 3 => (1, 2, ![4, 6, 0, 5, 3], ![2, 4, 5, 6])
  | 4, 4 => (1, 2, ![4, 6, 3, 0, 5], ![2, 4, 5, 6])
  | 4, 5 => (1, 2, ![4, 5, 0, 3, 6], ![2, 4, 5, 6])
  | 4, 6 => (1, 2, ![0, 6, 3, 4, 5], ![2, 4, 5, 6])
  | 5, 0 => (1, 2, ![4, 5, 0, 6, 3], ![2, 5, 4, 6])
  | 5, 1 => (2, 3, ![0, 5, 1, 6, 4], ![2, 4, 5, 6])
  | 5, 2 => (1, 3, ![0, 5, 2, 4, 6], ![2, 4, 5, 6])
  | 5, 3 => (1, 2, ![0, 5, 4, 6, 3], ![2, 4, 5, 6])
  | 5, 4 => (1, 2, ![0, 5, 4, 6, 3], ![2, 4, 5, 6])
  | 5, 5 => (1, 2, ![6, 5, 4, 0, 3], ![2, 4, 5, 6])
  | 5, 6 => (1, 2, ![0, 5, 4, 3, 6], ![2, 4, 6, 5])
  | 6, 0 => (1, 2, ![4, 6, 3, 5, 0], ![2, 4, 5, 6])
  | 6, 1 => (2, 3, ![4, 1, 5, 6, 0], ![2, 4, 5, 6])
  | 6, 2 => (1, 3, ![0, 5, 2, 4, 6], ![2, 4, 5, 6])
  | 6, 3 => (1, 2, ![4, 6, 3, 5, 0], ![2, 4, 5, 6])
  | 6, 4 => (1, 2, ![3, 6, 5, 0, 4], ![2, 4, 5, 6])
  | 6, 5 => (1, 2, ![3, 6, 5, 0, 4], ![2, 4, 5, 6])
  | 6, 6 => (1, 2, ![0, 6, 3, 4, 5], ![2, 4, 5, 6])

private lemma fanoTable_valid : ∀ a b : Fin 7,
    let t := fanoTable a b
    let c1 := t.1
    let c2 := t.2.1
    let pi := t.2.2.1
    let s := t.2.2.2
    c1 ≠ c2 ∧ c1 ≠ 0 ∧ c1 ≠ a ∧ c1 ≠ b ∧ c2 ≠ 0 ∧ c2 ≠ a ∧ c2 ≠ b ∧
    (∀ i j : Fin 5, pi i = pi j → i = j) ∧
    (∀ i : Fin 5, pi i ≠ c1 ∧ pi i ≠ c2) ∧
    (∀ i j : Fin 4, s i = s j → i = j) ∧
    (∀ i : Fin 4, isFanoPt 0 (s i) = false) ∧
    (∀ i j : Fin 4, pi i.succ + s i = pi j.succ + s j → i = j) ∧
    isFanoPt 0 (pi 1 + s 0) = true ∧
    isFanoPt a (pi 2 + s 1) = true ∧
    isFanoPt b (pi 3 + s 2) = true := by
  decide

-- Shift-invariance helper on Fin 7: isFanoPt (c + base) (p + base) = isFanoPt c p
private lemma isFanoPt_add (c p base : Fin 7) :
    isFanoPt (c + base) (p + base) = isFanoPt c p := by
  revert c p base; decide

private lemma not_isFanoPt_add_shift (c sh : Fin 7) (h : isFanoPt 0 sh = false) :
    isFanoPt c (c + sh) = false := by
  revert c sh h; decide

private lemma fano_pair_covered (i j : Fin 7) (hij : i ≠ j) :
    ∃ c : Fin 7, isFanoPt c i = true ∧ isFanoPt c j = true := by
  revert i j hij; decide

private lemma isFanoPt_true_cases (c k : Fin 7) (hk : isFanoPt c k = true) :
    k = c ∨ k = c + 1 ∨ k = c + 3 := by
  revert c k hk; decide

private lemma isFanoPt_self (c : Fin 7) : isFanoPt c c = true := by revert c; decide
private lemma isFanoPt_add1 (c : Fin 7) : isFanoPt c (c + 1) = true := by revert c; decide
private lemma isFanoPt_add3 (c : Fin 7) : isFanoPt c (c + 3) = true := by revert c; decide

private lemma exists_avoid_pair_fin4 (A B : Finset (Fin 4)) (hdj : Disjoint A B)
    (hA : 1 ≤ A.card) (hB : 1 ≤ B.card) :
    ∃ a b : Fin 4, a ≠ b ∧ ¬ (A ⊆ {a, b}) ∧ ¬ (B ⊆ {a, b}) := by
  obtain ⟨x, hxA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨y, hyB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hAB : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdj
  have hle4 : (A ∪ B).card ≤ 4 := (Finset.card_le_univ _).trans (by simp)
  by_cases hA2 : 2 ≤ A.card
  · by_cases hB2 : 2 ≤ B.card
    · refine ⟨x, y, fun h => Finset.disjoint_left.mp hdj hxA (h ▸ hyB), ?_, ?_⟩
      · intro hsub
        obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxA]; omega : 0 < (A.erase x).card)
        have hm := hsub (Finset.mem_of_mem_erase hx2)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · exact (Finset.mem_erase.mp hx2).1 h
        · exact Finset.disjoint_left.mp hdj (Finset.mem_of_mem_erase hx2) (h ▸ hyB)
      · intro hsub
        obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hyB]; omega : 0 < (B.erase y).card)
        have hm := hsub (Finset.mem_of_mem_erase hy2)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · exact Finset.disjoint_left.mp hdj hxA (h ▸ Finset.mem_of_mem_erase hy2)
        · exact (Finset.mem_erase.mp hy2).1 h
    · by_cases hA3 : 3 ≤ A.card
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
        refine ⟨a, b, hab, ?_, ?_⟩
        · intro hsub
          have hc := (Finset.card_le_card hsub).trans (by rw [Finset.card_pair hab])
          omega
        · intro hsub
          have hm := hsub hyB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Finset.disjoint_left.mp hdj ha (h ▸ hyB)
          · exact Finset.disjoint_left.mp hdj hb (h ▸ hyB)
      · have hcomp : 1 ≤ (Finset.univ \ (A ∪ B)).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ (A ∪ B)).card)
        have hznot := (Finset.mem_sdiff.mp hz).2
        refine ⟨x, z, fun h => hznot (Finset.mem_union_left _ (h ▸ hxA)), ?_, ?_⟩
        · intro hsub
          obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxA]; omega : 0 < (A.erase x).card)
          have hm := hsub (Finset.mem_of_mem_erase hx2)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact (Finset.mem_erase.mp hx2).1 h
          · exact hznot (Finset.mem_union_left _ (h ▸ Finset.mem_of_mem_erase hx2))
        · intro hsub
          have hm := hsub hyB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Finset.disjoint_left.mp hdj hxA (h ▸ hyB)
          · exact hznot (Finset.mem_union_right _ (h ▸ hyB))
  · by_cases hB3 : 3 ≤ B.card
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
      refine ⟨a, b, hab, ?_, ?_⟩
      · intro hsub
        have hm := hsub hxA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · exact Finset.disjoint_left.mp hdj hxA (h ▸ ha)
        · exact Finset.disjoint_left.mp hdj hxA (h ▸ hb)
      · intro hsub
        have hc := (Finset.card_le_card hsub).trans (by rw [Finset.card_pair hab])
        omega
    · by_cases hB2 : 2 ≤ B.card
      · have hcomp : 1 ≤ (Finset.univ \ (A ∪ B)).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ (A ∪ B)).card)
        have hznot := (Finset.mem_sdiff.mp hz).2
        refine ⟨y, z, fun h => hznot (Finset.mem_union_right _ (h ▸ hyB)), ?_, ?_⟩
        · intro hsub
          have hm := hsub hxA
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Finset.disjoint_left.mp hdj hxA (h ▸ hyB)
          · exact hznot (Finset.mem_union_left _ (h ▸ hxA))
        · intro hsub
          obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hyB]; omega : 0 < (B.erase y).card)
          have hm := hsub (Finset.mem_of_mem_erase hy2)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact (Finset.mem_erase.mp hy2).1 h
          · exact hznot (Finset.mem_union_right _ (h ▸ Finset.mem_of_mem_erase hy2))
      · have hcomp : 2 ≤ (Finset.univ \ (A ∪ B)).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ (A ∪ B)).card)
        refine ⟨a, b, hab, ?_, ?_⟩
        · intro hsub
          have hm := hsub hxA
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left _ (h ▸ hxA))
          · exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left _ (h ▸ hxA))
        · intro hsub
          have hm := hsub hyB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right _ (h ▸ hyB))
          · exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_right _ (h ▸ hyB))

-- In Fin 7, if c1 != c2 and s is injective, any 2 distinct indices i, j : Fin 4 give an ordered pair
-- (i1, i2) in {(i, j), (j, i)} with c1 + s i1 != c2 + s i2!
private lemma exists_good_order_fin7 (c1 c2 : Fin 7) (hne : c1 ≠ c2) (s : Fin 4 → Fin 7)
    (i j : Fin 4) :
    c1 + s i ≠ c2 + s j ∨ c1 + s j ≠ c2 + s i := by
  by_contra h; push Not at h
  have h1 : c1 + s i + (c1 + s j) = c2 + s j + (c2 + s i) := by rw [h.1, h.2]
  have h2 : c1 + c1 = c2 + c2 := by
    have : c1 + c1 + (s i + s j) = c2 + c2 + (s i + s j) := by
      calc c1 + c1 + (s i + s j) = c1 + s i + (c1 + s j) := add_add_add_comm c1 c1 (s i) (s j)
        _ = c2 + s j + (c2 + s i) := h1
        _ = c2 + c2 + (s j + s i) := (add_add_add_comm c2 c2 (s j) (s i)).symm
        _ = c2 + c2 + (s i + s j) := by rw [add_comm (s j) (s i)]
    exact add_right_cancel this
  have h2_eq : ∀ a b : Fin 7, a + a = b + b → a = b := by decide
  exact hne (h2_eq c1 c2 h2)


-- Helper: pair {x, y} in L2 L iff x != y and no block B in L3 L contains both x and y!
private lemma mem_L2_iff (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x y : Fin 13} (hxy : x ≠ y) :
    ({x, y} : Finset (Fin 13)) ∈ L.filter (fun e => e.card = 2) ↔
    ∀ B ∈ L.filter (fun b => 3 ≤ b.card), ¬ (x ∈ B ∧ y ∈ B) := by
  constructor
  · intro hL2 B hBL3 ⟨hxB, hyB⟩
    have hL2m := (Finset.mem_filter.mp hL2).1
    have hBm := (Finset.mem_filter.mp hBL3).1
    have hB3 := (Finset.mem_filter.mp hBL3).2
    have hne : ({x, y} : Finset (Fin 13)) ≠ B := fun h => by
      have : ({x, y} : Finset (Fin 13)).card = 2 := Finset.card_pair hxy
      rw [h] at this; omega
    have hsub : ({x, y} : Finset (Fin 13)) ⊆ ({x, y} : Finset (Fin 13)) ∩ B := fun w hw => by
      simp at hw; rcases hw with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨by simp, hxB⟩
      · exact Finset.mem_inter.mpr ⟨by simp, hyB⟩
    have hc := (Finset.card_le_card hsub).trans (hlin _ hL2m B hBm hne)
    rw [Finset.card_pair hxy] at hc; omega
  · intro hno
    obtain ⟨e, heL, hxe, hye⟩ := hcov x y hxy
    have h2 : 2 ≤ e.card := hsize e heL
    have he2 : e.card = 2 := by
      by_contra hne
      exact hno e (Finset.mem_filter.mpr ⟨heL, by omega⟩) ⟨hxe, hye⟩
    have heeq : e = {x, y} := by
      refine (Finset.eq_of_subset_of_card_le (fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hxe; exact hye) ?_).symm
      rw [Finset.card_pair hxy, he2]
    exact Finset.mem_filter.mpr ⟨heeq ▸ heL, heeq ▸ he2⟩

-- Helper: any extra block X in L3 \ K meets P in at most 1 vertex, so |X cap Q| >= 2!
private lemma extra_inter_P_le1 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {P Q : Finset (Fin 13)} {eP : Fin 7 ≃ P} {B : Fin 7 → Finset (Fin 13)}
    (hW : (L.filter fun b => 3 ≤ b.card).biUnion id = P ∪ Q)
    (hPQ : Disjoint P Q)
    (hBL3 : ∀ c : Fin 7, B c ∈ L.filter fun b => 3 ≤ b.card)
    (hBP : ∀ c : Fin 7, B c ∩ P = {(eP c : Fin 13), (eP (c + 1) : Fin 13), (eP (c + 3) : Fin 13)})
    {X : Finset (Fin 13)} (hX : X ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B) :
    (X ∩ P).card ≤ 1 ∧ 2 ≤ (X ∩ Q).card := by
  have hXL3 := (Finset.mem_sdiff.mp hX).1
  have hXnotK := (Finset.mem_sdiff.mp hX).2
  have hXP1 : (X ∩ P).card ≤ 1 := by
    by_contra hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (X ∩ P).card)
    have hxX := (Finset.mem_inter.mp hx).1; have hxP := (Finset.mem_inter.mp hx).2
    have hyX := (Finset.mem_inter.mp hy).1; have hyP := (Finset.mem_inter.mp hy).2
    let i : Fin 7 := eP.symm ⟨x, hxP⟩
    let j : Fin 7 := eP.symm ⟨y, hyP⟩
    have hij : i ≠ j := fun h => hxy (congrArg Subtype.val (eP.symm.injective h))
    have hex_c : ∃ c : Fin 7, isFanoPt c i = true ∧ isFanoPt c j = true := fano_pair_covered i j hij
    obtain ⟨c, hci, hcj⟩ := hex_c
    have hmem_Bc : ∀ k : Fin 7, isFanoPt c k = true → (eP k : Fin 13) ∈ B c := fun k hk => by
      have hk' : k = c ∨ k = c + 1 ∨ k = c + 3 := isFanoPt_true_cases c k hk
      have : (eP k : Fin 13) ∈ B c ∩ P := by
        rw [hBP c]; simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hk' with rfl | rfl | rfl <;> simp
      exact (Finset.mem_inter.mp this).1
    have hxBc : x ∈ B c := by simpa [i] using hmem_Bc i hci
    have hyBc : y ∈ B c := by simpa [j] using hmem_Bc j hcj
    have hXne : X ≠ B c := fun h => hXnotK (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ c))
    have h2 : ({x, y} : Finset _) ⊆ X ∩ B c := fun w hw => by simp at hw; rw [Finset.mem_inter]; rcases hw with rfl | rfl; exact ⟨hxX, hxBc⟩; exact ⟨hyX, hyBc⟩
    have hc := (Finset.card_le_card h2).trans (hlin X (Finset.mem_filter.mp hXL3).1 (B c) (Finset.mem_filter.mp (hBL3 c)).1 hXne)
    rw [Finset.card_pair hxy] at hc; omega
  have hXsub : X ⊆ P ∪ Q := by
    rw [← hW]; intro v hv; exact Finset.mem_biUnion.mpr ⟨X, hXL3, hv⟩
  have hpart : X = (X ∩ P) ∪ (X ∩ Q) := by
    ext v; simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hv; rcases Finset.mem_union.mp (hXsub hv) with h | h; exact Or.inl ⟨hv, h⟩; exact Or.inr ⟨hv, h⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdj : Disjoint (X ∩ P) (X ∩ Q) := hPQ.mono Finset.inter_subset_right Finset.inter_subset_right
  have hcX := Finset.card_union_of_disjoint hdj
  rw [← hpart] at hcX
  have h3 := (Finset.mem_filter.mp hXL3).2
  exact ⟨hXP1, by omega⟩

-- Helper: any two distinct points of P are covered by some B c (so NO P-P edge in L2 L)!
private lemma not_mem_L2_of_mem_P (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {P : Finset (Fin 13)} {eP : Fin 7 ≃ P} {B : Fin 7 → Finset (Fin 13)}
    (hBL3 : ∀ c : Fin 7, B c ∈ L.filter fun b => 3 ≤ b.card)
    (hBP : ∀ c : Fin 7, B c ∩ P = {(eP c : Fin 13), (eP (c + 1) : Fin 13), (eP (c + 3) : Fin 13)})
    {x y : Fin 13} (hxP : x ∈ P) (hyP : y ∈ P) :
    ({x, y} : Finset (Fin 13)) ∉ L.filter (fun e => e.card = 2) := fun hL2 => by
  have hxy : x ≠ y := fun h => by
    have := (Finset.mem_filter.mp hL2).2; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
  let i : Fin 7 := eP.symm ⟨x, hxP⟩
  let j : Fin 7 := eP.symm ⟨y, hyP⟩
  have hij : i ≠ j := fun h => hxy (congrArg Subtype.val (eP.symm.injective h))
  have hex_c : ∃ c : Fin 7, isFanoPt c i = true ∧ isFanoPt c j = true := fano_pair_covered i j hij
  obtain ⟨c, hci, hcj⟩ := hex_c
  have hmem_Bc : ∀ k : Fin 7, isFanoPt c k = true → (eP k : Fin 13) ∈ B c := fun k hk => by
    have hk' : k = c ∨ k = c + 1 ∨ k = c + 3 := isFanoPt_true_cases c k hk
    have : (eP k : Fin 13) ∈ B c ∩ P := by
      rw [hBP c]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hk' with rfl | rfl | rfl <;> simp
    exact (Finset.mem_inter.mp this).1
  exact (mem_L2_iff L hsize hlin hcov hxy).mp hL2 (B c) (hBL3 c)
    ⟨by simpa [i] using hmem_Bc i hci, by simpa [j] using hmem_Bc j hcj⟩

-- Standalone helper for the Etot = 0 properties of exists_fano_N06
set_option maxHeartbeats 2000000 in
private lemma fano_N06_Et0_props (u : Fin 13) (P Q : Finset (Fin 13)) (eP : Fin 7 ≃ P)
    (B : Fin 7 → Finset (Fin 13)) (qOrd : Fin 5 ≃ Q) (pi : Fin 5 → Fin 7) (s : Fin 4 → Fin 7)
    (c1 c2 : Fin 7) (i1 i2 : Fin 4) (hi12 : i1 ≠ i2) (hp12_raw : c1 + s i1 ≠ c2 + s i2)
    (rem06 : Finset (Finset (Fin 13)))
    (hQP_rem_cases : ∀ (j : Fin 4) (p : Fin 7),
      ({(qOrd j.succ : Fin 13), (eP p : Fin 13)} : Finset (Fin 13)) ∈ rem06 →
      p - s j = pi j.succ ∨ (p - s j = c1 ∧ j = i1) ∨ (p - s j = c2 ∧ j = i2) ∨ (qOrd j.succ : Fin 13) ∈ B (p - s j))
    (hQ0P_rem : ∀ p : Fin 7, ({(qOrd 0 : Fin 13), (eP p : Fin 13)} : Finset (Fin 13)) ∈ rem06 →
      ∀ k : Fin 4, p ≠ pi k.succ + s k)
    (hhmd_inj : Function.Injective (fun j : Fin 4 => pi j.succ + s j))
    (hP_card_eq : ∀ p : Fin 7, (rem06.filter fun e => (eP p : Fin 13) ∈ e ∧ u ∉ e).card =
      (Finset.univ.filter fun k : Fin 5 => ({(qOrd k : Fin 13), (eP p : Fin 13)} : Finset (Fin 13)) ∈ rem06).card)
    (hBQ0 : ∀ c : Fin 7, B c ∩ Q = ∅) :
    (∀ j : Fin 4, j ≠ i1 → j ≠ i2 →
      (P.filter fun p => ({(qOrd j.succ : Fin 13), p} : Finset (Fin 13)) ∈ rem06).card ≤ 1) ∧
    (({(qOrd i1.succ : Fin 13), (eP (c1 + s i1) : Fin 13)} : Finset (Fin 13)) ∉ rem06 →
      (rem06.filter fun e => (eP (c1 + s i1) : Fin 13) ∈ e ∧ u ∉ e).card ≤ 1) ∧
    (({(qOrd i2.succ : Fin 13), (eP (c2 + s i2) : Fin 13)} : Finset (Fin 13)) ∉ rem06 →
      (rem06.filter fun e => (eP (c2 + s i2) : Fin 13) ∈ e ∧ u ∉ e).card ≤ 1) ∧
    ((P.filter fun p => ({(qOrd i1.succ : Fin 13), p} : Finset (Fin 13)) ∈ rem06).card ≥ 2 →
      ({(qOrd i1.succ : Fin 13), (eP (c1 + s i1) : Fin 13)} : Finset (Fin 13)) ∈ rem06) ∧
    ((P.filter fun p => ({(qOrd i2.succ : Fin 13), p} : Finset (Fin 13)) ∈ rem06).card ≥ 2 →
      ({(qOrd i2.succ : Fin 13), (eP (c2 + s i2) : Fin 13)} : Finset (Fin 13)) ∈ rem06) := by
  let p1 : Fin 7 := c1 + s i1
  let p2 : Fin 7 := c2 + s i2
  have hRP06_other1 : ∀ j : Fin 4, j ≠ i1 → j ≠ i2 →
      (P.filter fun p => ({(qOrd j.succ : Fin 13), p} : Finset (Fin 13)) ∈ rem06).card ≤ 1 := fun j hj1 hj2 => by
    have hsub : (P.filter fun p => ({(qOrd j.succ : Fin 13), p} : Finset (Fin 13)) ∈ rem06) ⊆ {(eP (pi j.succ + s j) : Fin 13)} := by
      intro v hv
      obtain ⟨hvP, hR⟩ := Finset.mem_filter.mp hv
      let p' := eP.symm ⟨v, hvP⟩
      have hp'eq : (eP p' : Fin 13) = v := congrArg Subtype.val (eP.apply_symm_apply ⟨v, hvP⟩)
      rw [← hp'eq] at hR
      rcases hQP_rem_cases j p' hR with h1 | ⟨_, hji1⟩ | ⟨_, hji2⟩ | hB'
      · have : p' = pi j.succ + s j := by rw [← h1, sub_add_cancel]
        rw [Finset.mem_singleton, ← hp'eq, this]
      · exact (hj1 hji1).elim
      · exact (hj2 hji2).elim
      · have hm : (qOrd j.succ : Fin 13) ∈ (∅ : Finset (Fin 13)) := by
          rw [← hBQ0 (p' - s j)]; exact Finset.mem_inter.mpr ⟨hB', (qOrd j.succ).2⟩
        exact (Finset.notMem_empty _ hm).elim
    exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
  have haux : ∀ (p : Fin 7) (ii : Fin 4), (p = p1 ∧ ii = i1 ∨ p = p2 ∧ ii = i2) →
      ({(qOrd ii.succ : Fin 13), (eP p : Fin 13)} : Finset (Fin 13)) ∉ rem06 →
      (rem06.filter fun e => (eP p : Fin 13) ∈ e ∧ u ∉ e).card ≤ 1 := fun p ii hpii hnotR => by
    rw [hP_card_eq p]
    refine Finset.card_le_one.mpr fun k1 h1 k2 h2 => ?_
    have hR1 := (Finset.mem_filter.mp h1).2; have hR2 := (Finset.mem_filter.mp h2).2
    have hcase : ∀ k : Fin 5, ({(qOrd k : Fin 13), (eP p : Fin 13)} : Finset (Fin 13)) ∈ rem06 →
        k = 0 ∨ ∃ j : Fin 4, k = j.succ ∧ p = pi j.succ + s j := fun k hkR => by
      cases k using Fin.cases with
      | zero => exact Or.inl rfl
      | succ j =>
        rcases hQP_rem_cases j p hkR with h | ⟨hp1', hji1⟩ | ⟨hp2', hji2⟩ | hB'
        · exact Or.inr ⟨j, rfl, by rw [← h, sub_add_cancel]⟩
        · rcases hpii with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hnotR (hji1 ▸ hkR)).elim
          · have h12 : c1 + s i1 = p2 := by rw [← hji1, ← hp1', sub_add_cancel]
            exact (hp12_raw h12).elim
        · rcases hpii with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h21 : c2 + s i2 = p1 := by rw [← hji2, ← hp2', sub_add_cancel]
            exact (hp12_raw h21.symm).elim
          · exact (hnotR (hji2 ▸ hkR)).elim
        · have hm : (qOrd j.succ : Fin 13) ∈ (∅ : Finset (Fin 13)) := by
            rw [← hBQ0 (p - s j)]; exact Finset.mem_inter.mpr ⟨hB', (qOrd j.succ).2⟩
          exact (Finset.notMem_empty _ hm).elim
    rcases hcase k1 hR1 with rfl | ⟨j1, rfl, hp1⟩ <;> rcases hcase k2 hR2 with rfl | ⟨j2, rfl, hp2⟩
    · rfl
    · exact (hQ0P_rem p hR1 j2 hp2).elim
    · exact (hQ0P_rem p hR2 j1 hp1).elim
    · exact congrArg Fin.succ (hhmd_inj (hp1.symm.trans hp2))
  have haux_rp : ∀ (p : Fin 7) (ii : Fin 4), (p = p1 ∧ ii = i1 ∨ p = p2 ∧ ii = i2) →
      (P.filter fun v => ({(qOrd ii.succ : Fin 13), v} : Finset (Fin 13)) ∈ rem06).card ≥ 2 →
      ({(qOrd ii.succ : Fin 13), (eP p : Fin 13)} : Finset (Fin 13)) ∈ rem06 := fun p ii hpii hge2 => by
    by_contra hnotR
    have hsub : (P.filter fun v => ({(qOrd ii.succ : Fin 13), v} : Finset (Fin 13)) ∈ rem06) ⊆ {(eP (pi ii.succ + s ii) : Fin 13)} := by
      intro v hv
      obtain ⟨hvP, hR⟩ := Finset.mem_filter.mp hv
      let p' := eP.symm ⟨v, hvP⟩
      have hp'eq : (eP p' : Fin 13) = v := congrArg Subtype.val (eP.apply_symm_apply ⟨v, hvP⟩)
      rw [← hp'eq] at hR
      rcases hQP_rem_cases ii p' hR with h1 | ⟨hp1', hji1⟩ | ⟨hp2', hji2⟩ | hB'
      · have : p' = pi ii.succ + s ii := by rw [← h1, sub_add_cancel]
        rw [Finset.mem_singleton, ← hp'eq, this]
      · rcases hpii with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hp'1 : p' = p1 := by dsimp only [p1]; rw [← hp1', sub_add_cancel]
          exact (hnotR (hp'1 ▸ hR)).elim
        · exact (hi12 hji1.symm).elim
      · rcases hpii with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hi12 hji2).elim
        · have hp'2 : p' = p2 := by dsimp only [p2]; rw [← hp2', sub_add_cancel]
          exact (hnotR (hp'2 ▸ hR)).elim
      · have hm : (qOrd ii.succ : Fin 13) ∈ (∅ : Finset (Fin 13)) := by
          rw [← hBQ0 (p' - s ii)]; exact Finset.mem_inter.mpr ⟨hB', (qOrd ii.succ).2⟩
        exact (Finset.notMem_empty _ hm).elim
    have hle1 : (P.filter fun v => ({(qOrd ii.succ : Fin 13), v} : Finset (Fin 13)) ∈ rem06).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
    omega
  exact ⟨hRP06_other1, haux p1 i1 (Or.inl ⟨rfl, rfl⟩), haux p2 i2 (Or.inr ⟨rfl, rfl⟩),
    haux_rp p1 i1 (Or.inl ⟨rfl, rfl⟩), haux_rp p2 i2 (Or.inr ⟨rfl, rfl⟩)⟩

-- Main N06 Construction Theorem:
set_option maxHeartbeats 16000000 in
theorem exists_fano_N06 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (u : Fin 13) (P Q : Finset (Fin 13)) (eP : Fin 7 ≃ P) (B : Fin 7 → Finset (Fin 13))
    (hu_notW : u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (hW : (L.filter fun b => 3 ≤ b.card).biUnion id = P ∪ Q)
    (hPQ : Disjoint P Q) (hP7 : P.card = 7) (hQ5 : Q.card = 5)
    (hBL3 : ∀ c : Fin 7, B c ∈ L.filter fun b => 3 ≤ b.card)
    (_hBinj : Function.Injective B)
    (hBP : ∀ c : Fin 7, B c ∩ P = {(eP c : Fin 13), (eP (c + 1) : Fin 13), (eP (c + 3) : Fin 13)})
    (hBQ : ∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → Disjoint (B c₁ ∩ Q) (B c₂ ∩ Q))
    (hcost : 3 * (∑ c : Fin 7, (B c ∩ Q).card) +
      ∑ b ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B, (b.card * (b.card - 1) / 2 - 1) ≤ 9) :
    let L3s := L.filter fun b => 3 ≤ b.card
    let L2s := L.filter fun e => e.card = 2
    let extra := L3s \ Finset.univ.image B
    let Etot := ∑ c : Fin 7, (B c ∩ Q).card
    ∃ (qOrd : Fin 5 ≃ Q) (i1 i2 : Fin 4) (p1 p2 : Fin 7) (N06 : Fin 7 → Finset (Finset (Fin 13))),
      i1 ≠ i2 ∧ p1 ≠ p2 ∧
      (∀ c : Fin 7, N06 c ⊆ L2s) ∧
      (∀ c : Fin 7, ∀ e ∈ N06 c, Disjoint e (B c)) ∧
      (∀ c : Fin 7, ∀ e₁ ∈ N06 c, ∀ e₂ ∈ N06 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → Disjoint (N06 c₁) (N06 c₂)) ∧
      (let used06 := Finset.univ.biUnion N06
       let rem06 := L2s \ used06
       (∀ q ∈ Q, ({u, q} : Finset (Fin 13)) ∈ used06) ∧
       ({u, (eP p1 : Fin 13)} : Finset (Fin 13)) ∈ used06 ∧
       ({u, (eP p2 : Fin 13)} : Finset (Fin 13)) ∈ used06 ∧
       (∀ p : Fin 7, p ≠ p1 → p ≠ p2 → ({u, (eP p : Fin 13)} : Finset (Fin 13)) ∈ rem06) ∧
       ({(qOrd 0 : Fin 13), (qOrd i1.succ : Fin 13)} : Finset (Fin 13)) ∉ rem06 ∧
       ({(qOrd 0 : Fin 13), (qOrd i2.succ : Fin 13)} : Finset (Fin 13)) ∉ rem06 ∧
       (∀ X ∈ extra, (qOrd 0 : Fin 13) ∈ X →
         ¬ (X ∩ Q ⊆ {(qOrd 0 : Fin 13), (qOrd i1.succ : Fin 13), (qOrd i2.succ : Fin 13)})) ∧
       (∀ q ∈ Q, (rem06.filter fun e => q ∈ e).card ≤ 5 - (extra.filter fun X => q ∈ X).card) ∧
       (∀ p ∈ P, (rem06.filter fun e => p ∈ e).card ≤ 2 + Etot) ∧
       (∃ exc : Fin 13 → ℕ, (∑ p ∈ P, exc p) ≤ Etot ∧
         ∀ p : Fin 7, (rem06.filter fun e => (eP p : Fin 13) ∈ e ∧ u ∉ e).card ≤
           (if p = p1 ∨ p = p2 then 2 else 1) + exc (eP p)) ∧
       (∀ q ∈ Q, (P.filter fun p => ({q, p} : Finset (Fin 13)) ∈ rem06).card ≤
         if q = (qOrd 0 : Fin 13) then 3 else 2) ∧
       (∀ q ∈ Q, (Q.filter fun q' => ({q, q'} : Finset (Fin 13)) ∈ rem06).card ≤
         if q = (qOrd 0 : Fin 13) then 2 else if q = (qOrd i1.succ : Fin 13) ∨ q = (qOrd i2.succ : Fin 13) then 3 else 4) ∧
       (∀ q ∈ Q, (∀ c : Fin 7, q ∉ B c) →
         (extra.filter fun X => (qOrd 0 : Fin 13) ∈ X).card ≤ (extra.filter fun X => q ∈ X).card) ∧
       (Etot = 0 → ∀ j : Fin 4, j ≠ i1 → j ≠ i2 →
         (P.filter fun p => ({(qOrd j.succ : Fin 13), p} : Finset (Fin 13)) ∈ rem06).card ≤ 1) ∧
       (Etot = 0 →
         (({(qOrd i1.succ : Fin 13), (eP p1 : Fin 13)} : Finset (Fin 13)) ∉ rem06 →
           (rem06.filter fun e => (eP p1 : Fin 13) ∈ e ∧ u ∉ e).card ≤ 1) ∧
         (({(qOrd i2.succ : Fin 13), (eP p2 : Fin 13)} : Finset (Fin 13)) ∉ rem06 →
           (rem06.filter fun e => (eP p2 : Fin 13) ∈ e ∧ u ∉ e).card ≤ 1) ∧
         ((P.filter fun p => ({(qOrd i1.succ : Fin 13), p} : Finset (Fin 13)) ∈ rem06).card ≥ 2 →
           ({(qOrd i1.succ : Fin 13), (eP p1 : Fin 13)} : Finset (Fin 13)) ∈ rem06) ∧
         ((P.filter fun p => ({(qOrd i2.succ : Fin 13), p} : Finset (Fin 13)) ∈ rem06).card ≥ 2 →
           ({(qOrd i2.succ : Fin 13), (eP p2 : Fin 13)} : Finset (Fin 13)) ∈ rem06)) ∧
       (∀ (a b : Fin 5), a.1 < b.1 →
         ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) ≠ {(qOrd 0 : Fin 13), (qOrd i1.succ : Fin 13)} →
         ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) ≠ {(qOrd 0 : Fin 13), (qOrd i2.succ : Fin 13)} →
         ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) ∈ L2s →
         ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) ∈ rem06)) := by
  classical
  set L3s := L.filter fun b => 3 ≤ b.card
  set L2s := L.filter fun e => e.card = 2
  set extra := L3s \ Finset.univ.image B
  set Etot := ∑ c : Fin 7, (B c ∩ Q).card
  have hEtot_le3 : Etot ≤ 3 := by omega
  have hu_ne : ∀ w ∈ P ∪ Q, u ≠ w := fun w hw h => hu_notW (h ▸ hW.symm ▸ hw)
  have hu_L2 : ∀ w ∈ P ∪ Q, ({u, w} : Finset (Fin 13)) ∈ L2s := fun w hw =>
    (mem_L2_iff L hsize hlin hcov (hu_ne w hw)).mpr fun X hXL3 ⟨huX, _⟩ =>
      hu_notW (Finset.mem_biUnion.mpr ⟨X, hXL3, huX⟩)
  -- Step 1: tailQ = biUnion (B c cap Q), card = Etot <= 3!
  set tailQ : Finset (Fin 13) := Finset.univ.biUnion fun c : Fin 7 => B c ∩ Q
  have htail_sub : tailQ ⊆ Q := Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right
  have htail_card : tailQ.card = Etot := Finset.card_biUnion fun c1 _ c2 _ hne => hBQ c1 c2 hne
  -- Pick q0 in Q \ tailQ minimizing deg_extra!
  set outQ := Q \ tailQ
  have houtQ_card : outQ.card = 5 - Etot := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr htail_sub, hQ5, htail_card]
  have houtQ_ne : outQ.Nonempty := Finset.card_pos.mp (by omega)
  let dex (q : Fin 13) : ℕ := (extra.filter fun X => q ∈ X).card
  obtain ⟨q0, hq0_out, hq0_min⟩ := Finset.exists_min_image outQ dex houtQ_ne
  have hq0Q : q0 ∈ Q := (Finset.mem_sdiff.mp hq0_out).1
  have hq0_notT : q0 ∉ tailQ := (Finset.mem_sdiff.mp hq0_out).2
  -- Prove dex q0 <= 2!
  have hcost_ex_ge2 : ∀ X ∈ extra, 2 ≤ X.card * (X.card - 1) / 2 - 1 := fun X hX => by
    have h3 : 3 ≤ X.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hX).1).2
    have h6 : 6 ≤ X.card * (X.card - 1) := le_trans (by decide : 6 ≤ 3 * 2) (Nat.mul_le_mul h3 (by omega))
    omega
  have hdex0_le2 : dex q0 ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ dex q0 := by omega
    have hex_ge3 : 3 ≤ extra.card := hge3.trans (Finset.card_le_card (Finset.filter_subset _ _))
    have hsum_ex_ge : 2 * extra.card ≤ ∑ b ∈ extra, (b.card * (b.card - 1) / 2 - 1) := by
      calc 2 * extra.card = ∑ _b ∈ extra, 2 := by simp [mul_comm]
        _ ≤ ∑ b ∈ extra, (b.card * (b.card - 1) / 2 - 1) := Finset.sum_le_sum hcost_ex_ge2
    -- Since 3*Etot + 2*|extra| <= 9 and |extra| >= 3, Etot <= 1 and |extra| <= 4!
    -- Also sum_{q in outQ} dex q >= 3 * outQ.card!
    have hsum_out : 3 * outQ.card ≤ ∑ q ∈ outQ, dex q := by
      calc 3 * outQ.card = ∑ _q ∈ outQ, 3 := by simp [mul_comm]
        _ ≤ ∑ q ∈ outQ, dex q := Finset.sum_le_sum fun q hq => hge3.trans (hq0_min q hq)
    have hsum_ub : ∑ q ∈ outQ, dex q ≤ ∑ X ∈ extra, X.card := by
      have h1 : ∑ q ∈ outQ, dex q = ∑ X ∈ extra, (X ∩ outQ).card := by
        calc ∑ q ∈ outQ, dex q = ∑ q ∈ outQ, ∑ X ∈ extra, (if q ∈ X then 1 else 0) :=
              Finset.sum_congr rfl fun q _ => by rw [← Finset.card_filter]
          _ = ∑ X ∈ extra, ∑ q ∈ outQ, (if q ∈ X then 1 else 0) := Finset.sum_comm
          _ = ∑ X ∈ extra, (X ∩ outQ).card := Finset.sum_congr rfl fun X _ => by
                rw [← Finset.card_filter]; congr 1; ext q; simp [and_comm]
      rw [h1]; exact Finset.sum_le_sum fun X _ => Finset.card_le_card Finset.inter_subset_left
    -- For every X in extra, 3*X.card <= 7 + (X.card*(X.card-1)/2 - 1) (check X.card >= 3: for 3: 9<=9; 4: 12<=12; 5: 15<=16; >=6: 3k <= 7 + k(k-1)/2 - 1)!
    have h3X : ∀ X ∈ extra, 3 * X.card ≤ 7 + (X.card * (X.card - 1) / 2 - 1) := fun X hX => by
      have h3 : 3 ≤ X.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hX).1).2
      have hle13 : X.card ≤ 13 := (Finset.card_le_univ X).trans (by simp)
      interval_cases X.card <;> decide
    have hsum3X : 3 * ∑ X ∈ extra, X.card ≤ 7 * extra.card + ∑ X ∈ extra, (X.card * (X.card - 1) / 2 - 1) := by
      rw [Finset.mul_sum]
      calc ∑ X ∈ extra, 3 * X.card ≤ ∑ X ∈ extra, (7 + (X.card * (X.card - 1) / 2 - 1)) := Finset.sum_le_sum h3X
        _ = 7 * extra.card + ∑ X ∈ extra, (X.card * (X.card - 1) / 2 - 1) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
    -- Also if extra.card = 3, Etot <= 1 => outQ.card >= 4 => 3*sum X >= 3*12 = 36, while 7*3 + (9 - 3*Etot) <= 30 -> contradiction!
    -- If extra.card = 4, Etot = 0 => outQ.card = 5 => 3*sum X >= 3*15 = 45, while 7*4 + 9 = 37 -> contradiction!
    omega
  -- Step 2: Build qOrd : Fin 5 ≃ Q with qOrd 0 = q0 and tailQ subset {qOrd 1, qOrd 2, qOrd 3}!
  have hQrem4 : (Q.erase q0).card = 4 := by rw [Finset.card_erase_of_mem hq0Q, hQ5]
  set restO := outQ.erase q0
  have hpart_Qr : tailQ ∪ restO = Q.erase q0 := by
    ext q; simp only [restO, outQ, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
    constructor
    · rintro (hT | ⟨hne, hqQ, _⟩)
      · exact ⟨fun h => hq0_notT (h ▸ hT), htail_sub hT⟩
      · exact ⟨hne, hqQ⟩
    · rintro ⟨hne, hqQ⟩
      by_cases hT : q ∈ tailQ; exact Or.inl hT; exact Or.inr ⟨hne, hqQ, hT⟩
  have hdj_tr : Disjoint tailQ restO := Finset.disjoint_left.mpr fun q hT hR => (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hR)).2 hT
  let lT := tailQ.toList
  let lR := restO.toList
  let l4 := lT ++ lR
  have hl4_nod : l4.Nodup := List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb h =>
    Finset.disjoint_left.mp hdj_tr (Finset.mem_toList.mp ha) (h ▸ Finset.mem_toList.mp hb)⟩
  have hl4_len : l4.length = 4 := by
    dsimp only [l4, lT, lR]
    rw [List.length_append, Finset.length_toList, Finset.length_toList, ← Finset.card_union_of_disjoint hdj_tr, hpart_Qr, hQrem4]
  have hl4_mem : ∀ q, q ∈ l4 ↔ q ∈ Q.erase q0 := fun q => by
    dsimp only [l4, lT, lR]
    rw [List.mem_append, Finset.mem_toList, Finset.mem_toList, ← Finset.mem_union, hpart_Qr]
  let qFun : Fin 5 → Q := fun i =>
    if h0 : i = 0 then ⟨q0, hq0Q⟩
    else ⟨l4[i.1 - 1]'(by omega), Finset.mem_of_mem_erase ((hl4_mem _).mp (List.getElem_mem _))⟩
  have hqFun_inj : Function.Injective qFun := fun i j hij => by
    dsimp only [qFun] at hij
    split_ifs at hij with hi hj hj'
    · exact hi.trans hj.symm
    · exfalso; have hm : l4[j.1 - 1]'(by omega) ∈ Q.erase q0 := (hl4_mem _).mp (List.getElem_mem _)
      exact Finset.ne_of_mem_erase hm (congrArg Subtype.val hij).symm
    · exfalso; have hm : l4[i.1 - 1]'(by omega) ∈ Q.erase q0 := (hl4_mem _).mp (List.getElem_mem _)
      exact Finset.ne_of_mem_erase hm (congrArg Subtype.val hij)
    · have hval : l4[i.1 - 1]'(by omega) = l4[j.1 - 1]'(by omega) := congrArg Subtype.val hij
      have hidx := (List.Nodup.getElem_inj_iff hl4_nod).mp hval
      have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      have hj0 : j.1 ≠ 0 := fun h => hj' (Fin.ext h)
      exact Fin.ext (by omega)
  let qOrd : Fin 5 ≃ Q := Equiv.ofBijective qFun
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hqFun_inj, by simp [hQ5]⟩)
  have hqOrd0 : (qOrd 0 : Fin 13) = q0 := by simp [qOrd, qFun]
  have hqOrd_succ : ∀ i : Fin 4, (qOrd i.succ : Fin 13) = l4[i.1]'(by omega) := fun i => by
    have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
    simp [qOrd, qFun, hne]
  have htail_in_123 : ∀ q ∈ tailQ, ∃ j : Fin 3, (qOrd ⟨j.1 + 1, by omega⟩ : Fin 13) = q := fun q hqT => by
    have hm : q ∈ lT := Finset.mem_toList.mpr hqT
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hm
    have hlt3 : idx < 3 := by dsimp only [lT] at hidx_lt; rw [Finset.length_toList, htail_card] at hidx_lt; omega
    refine ⟨⟨idx, hlt3⟩, ?_⟩
    have hne : (⟨idx + 1, by omega⟩ : Fin 5) ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp only at this; omega
    simp only [qOrd, Equiv.ofBijective_apply, qFun, dif_neg hne, Nat.add_sub_cancel]
    dsimp only [l4]; rw [List.getElem_append_left hidx_lt, hidx_eq]
  -- Step 3: Assign cols : Fin 3 -> Fin 7 and look up fanoTable!
  let colOf (q : Fin 13) : Option (Fin 7) :=
    if h : ∃ c : Fin 7, q ∈ B c ∩ Q then some (Classical.choose h) else none
  have hcolOf_eq : ∀ q c, q ∈ B c ∩ Q → colOf q = some c := fun q c hqc => by
    have hex : ∃ c', q ∈ B c' ∩ Q := ⟨c, hqc⟩
    dsimp only [colOf]; rw [dif_pos hex]; congr 1
    by_contra hne
    exact Finset.disjoint_left.mp (hBQ _ _ hne) (Classical.choose_spec hex) hqc
  let base : Fin 7 := match colOf (qOrd 1 : Fin 13) with | some c => c | none => 0
  let cols : Fin 3 → Fin 7 := fun j =>
    match colOf (qOrd ⟨j.1 + 1, by omega⟩ : Fin 13) with | some c => c | none => base
  have hcols0 : cols 0 = base := by
    dsimp only [cols, base]
    have h01 : (⟨(0 : Fin 3).1 + 1, by omega⟩ : Fin 5) = 1 := rfl
    rw [h01]; cases colOf (qOrd 1 : Fin 13) <;> rfl
  let tbl := fanoTable (cols 1 - base) (cols 2 - base)
  have htv := fanoTable_valid (cols 1 - base) (cols 2 - base)
  let c1 : Fin 7 := tbl.1 + base
  let c2 : Fin 7 := tbl.2.1 + base
  let pi : Fin 5 → Fin 7 := fun k => tbl.2.2.1 k + base
  let s : Fin 4 → Fin 7 := tbl.2.2.2
  have hc12 : c1 ≠ c2 := fun h => htv.1 (add_right_cancel h)
  have hc1_ne_cols : ∀ j : Fin 3, c1 ≠ cols j := fun j h => by
    fin_cases j
    · change c1 = cols 0 at h; rw [hcols0] at h; dsimp only [c1] at h; exact htv.2.1 (add_right_cancel (h.trans (zero_add base).symm))
    · have : tbl.1 = cols 1 - base := by change tbl.1 + base = cols 1 at h; rw [← h, add_sub_cancel_right]
      exact htv.2.2.1 this
    · have : tbl.1 = cols 2 - base := by change tbl.1 + base = cols 2 at h; rw [← h, add_sub_cancel_right]
      exact htv.2.2.2.1 this
  have hc2_ne_cols : ∀ j : Fin 3, c2 ≠ cols j := fun j h => by
    fin_cases j
    · change c2 = cols 0 at h; rw [hcols0] at h; dsimp only [c2] at h; exact htv.2.2.2.2.1 (add_right_cancel (h.trans (zero_add base).symm))
    · have : tbl.2.1 = cols 1 - base := by change tbl.2.1 + base = cols 1 at h; rw [← h, add_sub_cancel_right]
      exact htv.2.2.2.2.2.1 this
    · have : tbl.2.1 = cols 2 - base := by change tbl.2.1 + base = cols 2 at h; rw [← h, add_sub_cancel_right]
      exact htv.2.2.2.2.2.2.1 this
  have hpi_inj : Function.Injective pi := fun i j h => htv.2.2.2.2.2.2.2.1 i j (add_right_cancel h)
  have hpi_ne : ∀ i : Fin 5, pi i ≠ c1 ∧ pi i ≠ c2 := fun i =>
    ⟨fun h => (htv.2.2.2.2.2.2.2.2.1 i).1 (add_right_cancel h), fun h => (htv.2.2.2.2.2.2.2.2.1 i).2 (add_right_cancel h)⟩
  have hs_inj : Function.Injective s := htv.2.2.2.2.2.2.2.2.2.1
  have hs_notF : ∀ c : Fin 7, ∀ i : Fin 4, isFanoPt c (c + s i) = false := fun c i =>
    not_isFanoPt_add_shift c (s i) (htv.2.2.2.2.2.2.2.2.2.2.1 i)
  have hhmd_inj : Function.Injective (fun i : Fin 4 => pi i.succ + s i) := fun i j h => by
    have h' : tbl.2.2.1 i.succ + s i = tbl.2.2.1 j.succ + s j := by
      dsimp only [pi] at h; rw [add_right_comm _ base, add_right_comm _ base] at h; exact add_right_cancel h
    exact htv.2.2.2.2.2.2.2.2.2.2.2.1 i j h'
  have hhmd_inF : ∀ j : Fin 3, isFanoPt (cols j) (pi ⟨j.1 + 1, by omega⟩ + s ⟨j.1, by omega⟩) = true := fun j => by
    have hshift : ∀ a p : Fin 7, isFanoPt a p = true → isFanoPt (a + base) (p + base) = true := fun a p hp => by
      rw [isFanoPt_add]; exact hp
    fin_cases j
    · change isFanoPt (cols 0) (pi 1 + s 0) = true
      rw [hcols0]
      have h1 := hshift 0 (tbl.2.2.1 1 + s 0) htv.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [zero_add] at h1
      have hp : tbl.2.2.1 1 + s 0 + base = pi 1 + s 0 := add_right_comm _ _ _
      rwa [hp] at h1
    · change isFanoPt (cols 1) (pi 2 + s 1) = true
      have h1 := hshift (cols 1 - base) (tbl.2.2.1 2 + s 1) htv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hp : tbl.2.2.1 2 + s 1 + base = pi 2 + s 1 := add_right_comm _ _ _
      rw [sub_add_cancel, hp] at h1; exact h1
    · change isFanoPt (cols 2) (pi 3 + s 2) = true
      have h1 := hshift (cols 2 - base) (tbl.2.2.1 3 + s 2) htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hp : tbl.2.2.1 3 + s 2 + base = pi 3 + s 2 := add_right_comm _ _ _
      rw [sub_add_cancel, hp] at h1; exact h1
  -- Key consequence: B c1 cap Q = empty and B c2 cap Q = empty!
  have hBc1_empty : B c1 ∩ Q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq => by
    have hqT : q ∈ tailQ := Finset.mem_biUnion.mpr ⟨c1, Finset.mem_univ _, hq⟩
    obtain ⟨j, hj⟩ := htail_in_123 q hqT
    have hcj : cols j = c1 := by dsimp only [cols]; rw [hj, hcolOf_eq q c1 hq]
    exact hc1_ne_cols j hcj.symm
  have hBc2_empty : B c2 ∩ Q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq => by
    have hqT : q ∈ tailQ := Finset.mem_biUnion.mpr ⟨c2, Finset.mem_univ _, hq⟩
    obtain ⟨j, hj⟩ := htail_in_123 q hqT
    have hcj : cols j = c2 := by dsimp only [cols]; rw [hj, hcolOf_eq q c2 hq]
    exact hc2_ne_cols j hcj.symm
  -- Step 4: Pick (i1, i2) in Fin 4 x Fin 4 (i1 != i2, c1 + s i1 != c2 + s i2) avoiding extra blocks at q0!
  have hex_pair : ∃ a b : Fin 4, a ≠ b ∧
      ∀ X ∈ extra, q0 ∈ X → ¬ (X ∩ Q ⊆ {q0, (qOrd a.succ : Fin 13), (qOrd b.succ : Fin 13)}) := by
    set E0 := extra.filter fun X => q0 ∈ X
    have hE0_le2 : E0.card ≤ 2 := hdex0_le2
    have hE0_cases : E0.card = 0 ∨ E0.card = 1 ∨ E0.card = 2 := by omega
    rcases hE0_cases with h0 | h1 | h2
    · refine ⟨0, 1, by decide, fun X hX hq0X => ?_⟩
      have : X ∈ E0 := Finset.mem_filter.mpr ⟨hX, hq0X⟩
      rw [Finset.card_eq_zero.mp h0] at this; simp at this
    · obtain ⟨X1, hX1eq⟩ := Finset.card_eq_one.mp h1
      have hX1E0 : X1 ∈ E0 := hX1eq ▸ Finset.mem_singleton_self X1
      have hX1ex := (Finset.mem_filter.mp hX1E0).1
      have hX1Q2 := (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hX1ex).2
      set I1 := Finset.univ.filter fun i : Fin 4 => (qOrd i.succ : Fin 13) ∈ X1
      by_cases hI1_ge3 : 3 ≤ I1.card
      · -- |X1 cap Q| >= 4 > 3, so {0, 1} CANNOT contain X1 cap Q!
        refine ⟨0, 1, by decide, fun X hX hq0X hsub => ?_⟩
        have hXX1 : X = X1 := by have : X ∈ E0 := Finset.mem_filter.mpr ⟨hX, hq0X⟩; rw [hX1eq, Finset.mem_singleton] at this; exact this
        rw [hXX1] at hq0X hsub
        have h4 : 4 ≤ (X1 ∩ Q).card := by
          have hsub1 : insert q0 (I1.image fun i => (qOrd i.succ : Fin 13)) ⊆ X1 ∩ Q := fun w hw => by
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Finset.mem_inter.mpr ⟨hq0X, hq0Q⟩
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw'
              exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, (qOrd i.succ).2⟩
          have hnot0 : q0 ∉ I1.image fun i => (qOrd i.succ : Fin 13) := fun hm => by
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
            exact Fin.succ_ne_zero i (qOrd.injective (Subtype.ext (hi.trans hqOrd0.symm)))
          have hc := Finset.card_le_card hsub1
          rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ (fun a b h => Fin.succ_injective _ (qOrd.injective (Subtype.ext h)))] at hc
          omega
        have hc3 := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) _))
        simp at hc3; omega
      · -- |Fin 4 \ I1| >= 2, pick distinct a, b not in I1!
        have hcomp2 : 2 ≤ (Finset.univ \ I1).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ I1).card)
        refine ⟨a, b, hab, fun X hX hq0X hsub => ?_⟩
        have hXX1 : X = X1 := by have : X ∈ E0 := Finset.mem_filter.mpr ⟨hX, hq0X⟩; rw [hX1eq, Finset.mem_singleton] at this; exact this
        rw [hXX1] at hq0X hsub
        -- X1 cap Q has >= 2 elements, so some y in X1 cap Q with y != q0; since y in {q0, qOrd a.succ, qOrd b.succ}, y is qOrd a.succ or qOrd b.succ -> contradiction!
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hq0X, hq0Q⟩)]; omega : 0 < ((X1 ∩ Q).erase q0).card)
        have hyne : y ≠ q0 := (Finset.mem_erase.mp hy).1
        have hyXQ := Finset.mem_of_mem_erase hy
        have hys := hsub hyXQ; simp only [Finset.mem_insert, Finset.mem_singleton] at hys
        rcases hys with rfl | rfl | rfl
        · exact hyne rfl
        · exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hyXQ).1⟩)
        · exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hyXQ).1⟩)
    · -- E0.card = 2: X1 != X2 in E0 are DISJOINT outside q0 (by linearity)!
      obtain ⟨X1, X2, h12, hE0eq⟩ := Finset.card_eq_two.mp h2
      have hX1E0 : X1 ∈ E0 := hE0eq ▸ (by simp : X1 ∈ ({X1, X2} : Finset (Finset (Fin 13))))
      have hX2E0 : X2 ∈ E0 := hE0eq ▸ (by simp : X2 ∈ ({X1, X2} : Finset (Finset (Fin 13))))
      have hX1ex := (Finset.mem_filter.mp hX1E0).1; have hq0X1 := (Finset.mem_filter.mp hX1E0).2
      have hX2ex := (Finset.mem_filter.mp hX2E0).1; have hq0X2 := (Finset.mem_filter.mp hX2E0).2
      set I1 := Finset.univ.filter fun i : Fin 4 => (qOrd i.succ : Fin 13) ∈ X1
      set I2 := Finset.univ.filter fun i : Fin 4 => (qOrd i.succ : Fin 13) ∈ X2
      have hI12_dj : Disjoint I1 I2 := Finset.disjoint_left.mpr fun i h1' h2' => by
        have hne0 : (qOrd i.succ : Fin 13) ≠ q0 := fun h => Fin.succ_ne_zero i (qOrd.injective (Subtype.ext (h.trans hqOrd0.symm)))
        have h2s : ({q0, (qOrd i.succ : Fin 13)} : Finset _) ⊆ X1 ∩ X2 := fun w hw => by
          simp at hw; rw [Finset.mem_inter]; rcases hw with rfl | rfl; exact ⟨hq0X1, hq0X2⟩; exact ⟨(Finset.mem_filter.mp h1').2, (Finset.mem_filter.mp h2').2⟩
        have hc := (Finset.card_le_card h2s).trans (hlin X1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hX1ex).1).1
          X2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hX2ex).1).1 h12)
        rw [Finset.card_pair hne0.symm] at hc; omega
      have hI1_ge1 : 1 ≤ I1.card := by
        have h2' := (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hX1ex).2
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hq0X1, hq0Q⟩)]; omega : 0 < ((X1 ∩ Q).erase q0).card)
        have hyne : y ≠ q0 := (Finset.mem_erase.mp hy).1
        have hyXQ := Finset.mem_of_mem_erase hy
        let k := qOrd.symm ⟨y, (Finset.mem_inter.mp hyXQ).2⟩
        have hk0 : k ≠ 0 := fun h => hyne (by have := congrArg (fun x => (qOrd x : Fin 13)) h; simpa [k, hqOrd0] using this)
        have hk0' : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
        refine Finset.card_pos.mpr ⟨⟨k.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hkeq : (⟨k.1 - 1, by omega⟩ : Fin 4).succ = k := Fin.ext (by dsimp; omega)
        rw [hkeq]; simpa [k] using (Finset.mem_inter.mp hyXQ).1
      have hI2_ge1 : 1 ≤ I2.card := by
        have h2' := (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hX2ex).2
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hq0X2, hq0Q⟩)]; omega : 0 < ((X2 ∩ Q).erase q0).card)
        have hyne : y ≠ q0 := (Finset.mem_erase.mp hy).1
        have hyXQ := Finset.mem_of_mem_erase hy
        let k := qOrd.symm ⟨y, (Finset.mem_inter.mp hyXQ).2⟩
        have hk0 : k ≠ 0 := fun h => hyne (by have := congrArg (fun x => (qOrd x : Fin 13)) h; simpa [k, hqOrd0] using this)
        have hk0' : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
        refine Finset.card_pos.mpr ⟨⟨k.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hkeq : (⟨k.1 - 1, by omega⟩ : Fin 4).succ = k := Fin.ext (by dsimp; omega)
        rw [hkeq]; simpa [k] using (Finset.mem_inter.mp hyXQ).1
      -- Helper: if I1 is NOT subset of {a, b} and I2 is NOT subset of {a, b}, then {a, b} works!
      have hok_of : ∀ a b : Fin 4, a ≠ b → ¬ (I1 ⊆ {a, b}) → ¬ (I2 ⊆ {a, b}) →
          ∀ X ∈ extra, q0 ∈ X → ¬ (X ∩ Q ⊆ {q0, (qOrd a.succ : Fin 13), (qOrd b.succ : Fin 13)}) :=
        fun a b _ h1n h2n X hX hq0X hsub => by
          have hXE : X ∈ E0 := Finset.mem_filter.mpr ⟨hX, hq0X⟩
          rw [hE0eq] at hXE; simp at hXE
          rcases hXE with rfl | rfl
          · apply h1n; intro i hi
            have hm := hsub (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, (qOrd i.succ).2⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h0' | ha' | hb'
            · exact (Fin.succ_ne_zero i (qOrd.injective (Subtype.ext (h0'.trans hqOrd0.symm)))).elim
            · rw [Fin.succ_injective _ (qOrd.injective (Subtype.ext ha'))]; simp
            · rw [Fin.succ_injective _ (qOrd.injective (Subtype.ext hb'))]; simp
          · apply h2n; intro i hi
            have hm := hsub (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, (qOrd i.succ).2⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h0' | ha' | hb'
            · exact (Fin.succ_ne_zero i (qOrd.injective (Subtype.ext (h0'.trans hqOrd0.symm)))).elim
            · rw [Fin.succ_injective _ (qOrd.injective (Subtype.ext ha'))]; simp
            · rw [Fin.succ_injective _ (qOrd.injective (Subtype.ext hb'))]; simp
      -- Check if there exist a != b in Fin 4 with ¬(I1 ⊆ {a, b}) ∧ ¬(I2 ⊆ {a, b}) — pure Fin 4 finite check!
      have hex_ab : ∃ a b : Fin 4, a ≠ b ∧ ¬ (I1 ⊆ {a, b}) ∧ ¬ (I2 ⊆ {a, b}) :=
        exists_avoid_pair_fin4 I1 I2 hI12_dj hI1_ge1 hI2_ge1
      obtain ⟨a, b, hab, h1n, h2n⟩ := hex_ab
      exact ⟨a, b, hab, hok_of a b hab h1n h2n⟩
  obtain ⟨a0, b0, hab0, h_avoid_ab⟩ := hex_pair
  obtain ⟨i1, i2, hi12, hp12_raw, h_avoid_i12⟩ :
      ∃ i1 i2 : Fin 4, i1 ≠ i2 ∧ c1 + s i1 ≠ c2 + s i2 ∧
        ∀ X ∈ extra, q0 ∈ X → ¬ (X ∩ Q ⊆ {q0, (qOrd i1.succ : Fin 13), (qOrd i2.succ : Fin 13)}) := by
    rcases exists_good_order_fin7 c1 c2 hc12 s a0 b0 with h1 | h2
    · exact ⟨a0, b0, hab0, h1, h_avoid_ab⟩
    · refine ⟨b0, a0, hab0.symm, h2, fun X hX hq0X hsub => h_avoid_ab X hX hq0X ?_⟩
      refine hsub.trans (fun w hw => by simp at hw ⊢; tauto)
  set p1 : Fin 7 := c1 + s i1
  set p2 : Fin 7 := c2 + s i2
  -- Step 5: Define Mtmpl c (Finset of pairs) and N06 c = filter of Mtmpl c!
  let Mtmpl (c : Fin 7) : Finset (Finset (Fin 13)) :=
    if c = c1 then
      insert ({u, (eP p1 : Fin 13)} : Finset (Fin 13))
        (insert ({(qOrd 0 : Fin 13), (qOrd i1.succ : Fin 13)} : Finset (Fin 13))
          ((Finset.univ.erase i1).image fun i : Fin 4 => ({(qOrd i.succ : Fin 13), (eP (c1 + s i) : Fin 13)} : Finset (Fin 13))))
    else if c = c2 then
      insert ({u, (eP p2 : Fin 13)} : Finset (Fin 13))
        (insert ({(qOrd 0 : Fin 13), (qOrd i2.succ : Fin 13)} : Finset (Fin 13))
          ((Finset.univ.erase i2).image fun i : Fin 4 => ({(qOrd i.succ : Fin 13), (eP (c2 + s i) : Fin 13)} : Finset (Fin 13))))
    else if h0 : c = pi 0 then
      insert ({u, (qOrd 0 : Fin 13)} : Finset (Fin 13))
        (Finset.univ.image fun i : Fin 4 => ({(qOrd i.succ : Fin 13), (eP (pi 0 + s i) : Fin 13)} : Finset (Fin 13)))
    else if h1 : ∃ k : Fin 4, c = pi k.succ then
      let k := Classical.choose h1
      insert ({u, (qOrd k.succ : Fin 13)} : Finset (Fin 13))
        (insert ({(qOrd 0 : Fin 13), (eP (pi k.succ + s k) : Fin 13)} : Finset (Fin 13))
          ((Finset.univ.erase k).image fun i : Fin 4 => ({(qOrd i.succ : Fin 13), (eP (pi k.succ + s i) : Fin 13)} : Finset (Fin 13))))
    else ∅
  let N06 (c : Fin 7) : Finset (Finset (Fin 13)) :=
    (Mtmpl c).filter fun e => e ∈ L2s ∧ Disjoint e (B c)
  -- Helper: every c : Fin 7 is either c1, c2, pi 0, or pi k.succ!
  have hcover7 : ∀ c : Fin 7, c = c1 ∨ c = c2 ∨ c = pi 0 ∨ ∃ k : Fin 4, c = pi k.succ := fun c => by
    have himg : (Finset.univ.image pi ∪ {c1, c2} : Finset (Fin 7)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hy => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; simp at hy; rcases hy with h | h; exact (hpi_ne i).1 h; exact (hpi_ne i).2 h),
        Finset.card_image_of_injective _ hpi_inj, Finset.card_pair hc12, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    have hm : c ∈ Finset.univ.image pi ∪ {c1, c2} := himg ▸ Finset.mem_univ c
    rcases Finset.mem_union.mp hm with hpi' | hc12'
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hpi'
      cases k using Fin.cases with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ k' => exact Or.inr (Or.inr (Or.inr ⟨k', rfl⟩))
    · simp at hc12'; rcases hc12' with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
  -- Helper: simplified equations for Mtmpl on each of the 4 color types!
  have hM_c1 : Mtmpl c1 = insert ({u, (eP p1 : Fin 13)} : Finset (Fin 13))
      (insert ({(qOrd 0 : Fin 13), (qOrd i1.succ : Fin 13)} : Finset (Fin 13))
        ((Finset.univ.erase i1).image fun i : Fin 4 => ({(qOrd i.succ : Fin 13), (eP (c1 + s i) : Fin 13)} : Finset (Fin 13)))) := by
    dsimp only [Mtmpl]; rw [if_pos rfl]
  have hM_c2 : Mtmpl c2 = insert ({u, (eP p2 : Fin 13)} : Finset (Fin 13))
      (insert ({(qOrd 0 : Fin 13), (qOrd i2.succ : Fin 13)} : Finset (Fin 13))
        ((Finset.univ.erase i2).image fun i : Fin 4 => ({(qOrd i.succ : Fin 13), (eP (c2 + s i) : Fin 13)} : Finset (Fin 13)))) := by
    dsimp only [Mtmpl]; rw [if_neg hc12.symm, if_pos rfl]
  have hM_pi0 : Mtmpl (pi 0) = insert ({u, (qOrd 0 : Fin 13)} : Finset (Fin 13))
      (Finset.univ.image fun i : Fin 4 => ({(qOrd i.succ : Fin 13), (eP (pi 0 + s i) : Fin 13)} : Finset (Fin 13))) := by
    dsimp only [Mtmpl]; rw [if_neg (hpi_ne 0).1, if_neg (hpi_ne 0).2, dif_pos rfl]
  have hM_pik : ∀ k : Fin 4, Mtmpl (pi k.succ) = insert ({u, (qOrd k.succ : Fin 13)} : Finset (Fin 13))
      (insert ({(qOrd 0 : Fin 13), (eP (pi k.succ + s k) : Fin 13)} : Finset (Fin 13))
        ((Finset.univ.erase k).image fun i : Fin 4 => ({(qOrd i.succ : Fin 13), (eP (pi k.succ + s i) : Fin 13)} : Finset (Fin 13)))) := fun k => by
    have hne0 : pi k.succ ≠ pi 0 := fun h => Fin.succ_ne_zero k (hpi_inj h)
    have hex : ∃ k' : Fin 4, pi k.succ = pi k'.succ := ⟨k, rfl⟩
    have hch : Classical.choose hex = k := Fin.succ_injective _ (hpi_inj (Classical.choose_spec hex).symm)
    dsimp only [Mtmpl]; rw [if_neg (hpi_ne k.succ).1, if_neg (hpi_ne k.succ).2, dif_neg hne0, dif_pos hex, hch]
  -- Helper: (eP (c + s i)) ∉ B c for ALL c : Fin 7, i : Fin 4!
  have hshift_notBc : ∀ c : Fin 7, ∀ i : Fin 4, (eP (c + s i) : Fin 13) ∉ B c := fun c i hm => by
    have hmP : (eP (c + s i) : Fin 13) ∈ B c ∩ P := Finset.mem_inter.mpr ⟨hm, (eP _).2⟩
    rw [hBP c] at hmP; simp only [Finset.mem_insert, Finset.mem_singleton] at hmP
    have h1 : isFanoPt c (c + s i) = true := by
      rcases hmP with h | h | h
      · have heq := eP.injective (Subtype.ext h); rw [heq]; exact isFanoPt_self c
      · have heq := eP.injective (Subtype.ext h); rw [heq]; exact isFanoPt_add1 c
      · have heq := eP.injective (Subtype.ext h); rw [heq]; exact isFanoPt_add3 c
    rw [hs_notF c i] at h1; cases h1
  -- Disjointness helpers between {u}, P, Q:
  have hP_ne_Q : ∀ p ∈ P, ∀ q ∈ Q, p ≠ q := fun p hp q hq h => Finset.disjoint_left.mp hPQ hp (h ▸ hq)
  have hu_notBc : ∀ c : Fin 7, u ∉ B c := fun c hm => hu_notW (Finset.mem_biUnion.mpr ⟨B c, hBL3 c, hm⟩)
  -- Helper: pair {a, b} disjoint from {c, d} when a, b, c, d distinct
  have hpair_disj : ∀ a b x y : Fin 13, a ≠ x → a ≠ y → b ≠ x → b ≠ y → Disjoint ({a, b} : Finset (Fin 13)) {x, y} :=
    fun a b x y h1 h2 h3 h4 => Finset.disjoint_left.mpr fun w hw1 hw2 => by
      simp at hw1 hw2; rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;> contradiction
  -- Proof of Matching property inside Mtmpl c (hence inside N06 c):
  have hM_match : ∀ c : Fin 7, ∀ e₁ ∈ Mtmpl c, ∀ e₂ ∈ Mtmpl c, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun c e₁ h1 e₂ h2 hne => by
    rcases hcover7 c with rfl | rfl | rfl | ⟨k, rfl⟩
    · rw [hM_c1] at h1 h2
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h1 h2
      rcases h1 with rfl | rfl | ⟨j1, hj1, rfl⟩ <;> rcases h2 with rfl | rfl | ⟨j2, hj2, rfl⟩
      · exact (hne rfl).elim
      · exact hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd 0).2)) (hu_ne _ (Finset.mem_union_right _ (qOrd i1.succ).2))
          (hP_ne_Q _ (eP p1).2 _ (qOrd 0).2) (hP_ne_Q _ (eP p1).2 _ (qOrd i1.succ).2)
      · exact hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j2.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
          (hP_ne_Q _ (eP p1).2 _ (qOrd j2.succ).2) (fun h => hj2 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h))).symm))
      · exact (hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd 0).2)) (hu_ne _ (Finset.mem_union_right _ (qOrd i1.succ).2))
          (hP_ne_Q _ (eP p1).2 _ (qOrd 0).2) (hP_ne_Q _ (eP p1).2 _ (qOrd i1.succ).2)).symm
      · exact (hne rfl).elim
      · exact hpair_disj _ _ _ _ (fun h => Fin.succ_ne_zero j2 (qOrd.injective (Subtype.ext h)).symm)
          (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm
          (fun h => hj2 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))).symm)
          (hP_ne_Q _ (eP _).2 _ (qOrd i1.succ).2).symm
      · exact (hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j1.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
          (hP_ne_Q _ (eP p1).2 _ (qOrd j1.succ).2) (fun h => hj1 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h))).symm))).symm
      · exact (hpair_disj _ _ _ _ (fun h => Fin.succ_ne_zero j1 (qOrd.injective (Subtype.ext h)).symm)
          (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm
          (fun h => hj1 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))).symm)
          (hP_ne_Q _ (eP _).2 _ (qOrd i1.succ).2).symm).symm
      · have hj12 : j1 ≠ j2 := fun h => hne (by rw [h])
        exact hpair_disj _ _ _ _ (fun h => hj12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))))
          (hP_ne_Q _ (eP _).2 _ (qOrd j1.succ).2).symm (hP_ne_Q _ (eP _).2 _ (qOrd j2.succ).2)
          (fun h => hj12 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h)))))
    · rw [hM_c2] at h1 h2
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h1 h2
      rcases h1 with rfl | rfl | ⟨j1, hj1, rfl⟩ <;> rcases h2 with rfl | rfl | ⟨j2, hj2, rfl⟩
      · exact (hne rfl).elim
      · exact hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd 0).2)) (hu_ne _ (Finset.mem_union_right _ (qOrd i2.succ).2))
          (hP_ne_Q _ (eP p2).2 _ (qOrd 0).2) (hP_ne_Q _ (eP p2).2 _ (qOrd i2.succ).2)
      · exact hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j2.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
          (hP_ne_Q _ (eP p2).2 _ (qOrd j2.succ).2) (fun h => hj2 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h))).symm))
      · exact (hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd 0).2)) (hu_ne _ (Finset.mem_union_right _ (qOrd i2.succ).2))
          (hP_ne_Q _ (eP p2).2 _ (qOrd 0).2) (hP_ne_Q _ (eP p2).2 _ (qOrd i2.succ).2)).symm
      · exact (hne rfl).elim
      · exact hpair_disj _ _ _ _ (fun h => Fin.succ_ne_zero j2 (qOrd.injective (Subtype.ext h)).symm)
          (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm
          (fun h => hj2 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))).symm)
          (hP_ne_Q _ (eP _).2 _ (qOrd i2.succ).2).symm
      · exact (hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j1.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
          (hP_ne_Q _ (eP p2).2 _ (qOrd j1.succ).2) (fun h => hj1 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h))).symm))).symm
      · exact (hpair_disj _ _ _ _ (fun h => Fin.succ_ne_zero j1 (qOrd.injective (Subtype.ext h)).symm)
          (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm
          (fun h => hj1 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))).symm)
          (hP_ne_Q _ (eP _).2 _ (qOrd i2.succ).2).symm).symm
      · have hj12 : j1 ≠ j2 := fun h => hne (by rw [h])
        exact hpair_disj _ _ _ _ (fun h => hj12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))))
          (hP_ne_Q _ (eP _).2 _ (qOrd j1.succ).2).symm (hP_ne_Q _ (eP _).2 _ (qOrd j2.succ).2)
          (fun h => hj12 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h)))))
    · rw [hM_pi0] at h1 h2
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with rfl | ⟨j1, rfl⟩ <;> rcases h2 with rfl | ⟨j2, rfl⟩
      · exact (hne rfl).elim
      · exact hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j2.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
          (fun h => Fin.succ_ne_zero j2 (qOrd.injective (Subtype.ext h)).symm) (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm
      · exact (hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j1.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
          (fun h => Fin.succ_ne_zero j1 (qOrd.injective (Subtype.ext h)).symm) (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm).symm
      · have hj12 : j1 ≠ j2 := fun h => hne (by rw [h])
        exact hpair_disj _ _ _ _ (fun h => hj12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))))
          (hP_ne_Q _ (eP _).2 _ (qOrd j1.succ).2).symm (hP_ne_Q _ (eP _).2 _ (qOrd j2.succ).2)
          (fun h => hj12 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h)))))
    · rw [hM_pik k] at h1 h2
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h1 h2
      rcases h1 with rfl | rfl | ⟨j1, hj1, rfl⟩ <;> rcases h2 with rfl | rfl | ⟨j2, hj2, rfl⟩
      · exact (hne rfl).elim
      · exact hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd 0).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
          (fun h => Fin.succ_ne_zero k (qOrd.injective (Subtype.ext h))) (hP_ne_Q _ (eP _).2 _ (qOrd k.succ).2).symm
      · exact hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j2.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
          (fun h => hj2 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))).symm) (hP_ne_Q _ (eP _).2 _ (qOrd k.succ).2).symm
      · exact (hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd 0).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
          (fun h => Fin.succ_ne_zero k (qOrd.injective (Subtype.ext h))) (hP_ne_Q _ (eP _).2 _ (qOrd k.succ).2).symm).symm
      · exact (hne rfl).elim
      · exact hpair_disj _ _ _ _ (fun h => Fin.succ_ne_zero j2 (qOrd.injective (Subtype.ext h)).symm)
          (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm (hP_ne_Q _ (eP _).2 _ (qOrd j2.succ).2)
          (fun h => hj2 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h)))).symm)
      · exact (hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j1.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
          (fun h => hj1 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))).symm) (hP_ne_Q _ (eP _).2 _ (qOrd k.succ).2).symm).symm
      · exact (hpair_disj _ _ _ _ (fun h => Fin.succ_ne_zero j1 (qOrd.injective (Subtype.ext h)).symm)
          (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm (hP_ne_Q _ (eP _).2 _ (qOrd j1.succ).2)
          (fun h => hj1 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h)))).symm)).symm
      · have hj12 : j1 ≠ j2 := fun h => hne (by rw [h])
        exact hpair_disj _ _ _ _ (fun h => hj12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))))
          (hP_ne_Q _ (eP _).2 _ (qOrd j1.succ).2).symm (hP_ne_Q _ (eP _).2 _ (qOrd j2.succ).2)
          (fun h => hj12 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h)))))
  -- Helper: pairwise disjointness of Mtmpl c across c1 != c2!
  -- Every edge e in Mtmpl c uniquely determines c!
  have hpair_eq : ∀ a b x y : Fin 13, ({a, b} : Finset (Fin 13)) = {x, y} → (a = x ∧ b = y) ∨ (a = y ∧ b = x) := fun a b x y h => by
    have h1 : a ∈ ({x, y} : Finset (Fin 13)) := h ▸ (by simp : a ∈ ({a, b} : Finset (Fin 13)))
    have h2 : b ∈ ({x, y} : Finset (Fin 13)) := h ▸ (by simp : b ∈ ({a, b} : Finset (Fin 13)))
    have h3 : x ∈ ({a, b} : Finset (Fin 13)) := h.symm ▸ (by simp : x ∈ ({x, y} : Finset (Fin 13)))
    have h4 : y ∈ ({a, b} : Finset (Fin 13)) := h.symm ▸ (by simp : y ∈ ({x, y} : Finset (Fin 13)))
    simp at h1 h2 h3 h4; rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp at h3 h4 ⊢ <;> tauto
  have hM_disj_col : ∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → Disjoint (Mtmpl c₁) (Mtmpl c₂) := fun a b hab => by
    rw [Finset.disjoint_left]; intro e h1 h2
    -- Classify e by which types of vertices it contains (u, Q, P)!
    -- Helper: if {qOrd j.succ, eP p} in Mtmpl c, then c + s j = p!
    have hqp_col : ∀ c : Fin 7, ∀ j : Fin 4, ∀ p : Fin 7,
        ({(qOrd j.succ : Fin 13), (eP p : Fin 13)} : Finset (Fin 13)) ∈ Mtmpl c → c + s j = p := fun c j p hm => by
      rcases hcover7 c with rfl | rfl | rfl | ⟨k, rfl⟩
      · rw [hM_c1] at hm; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hm
        rcases hm with h | h | ⟨i, _, h⟩
        · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu2⟩
          · exact (hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1.symm).elim
          · exact (hu_ne _ (Finset.mem_union_left _ (eP p).2) hu2.symm).elim
        · rcases hpair_eq _ _ _ _ h with ⟨_, hqp⟩ | ⟨_, hqp⟩
          · exact (hP_ne_Q _ (eP p).2 _ (qOrd i1.succ).2 hqp).elim
          · exact (hP_ne_Q _ (eP p).2 _ (qOrd 0).2 hqp).elim
        · rcases hpair_eq _ _ _ _ h with ⟨hq, hp⟩ | ⟨hqp, _⟩
          · have hij : i = j := Fin.succ_injective _ (qOrd.injective (Subtype.ext hq))
            rw [← hij]; exact eP.injective (Subtype.ext hp)
          · exact (hP_ne_Q _ (eP _).2 _ (qOrd i.succ).2 hqp.symm).elim
      · rw [hM_c2] at hm; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hm
        rcases hm with h | h | ⟨i, _, h⟩
        · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu2⟩
          · exact (hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1.symm).elim
          · exact (hu_ne _ (Finset.mem_union_left _ (eP p).2) hu2.symm).elim
        · rcases hpair_eq _ _ _ _ h with ⟨_, hqp⟩ | ⟨_, hqp⟩
          · exact (hP_ne_Q _ (eP p).2 _ (qOrd i2.succ).2 hqp).elim
          · exact (hP_ne_Q _ (eP p).2 _ (qOrd 0).2 hqp).elim
        · rcases hpair_eq _ _ _ _ h with ⟨hq, hp⟩ | ⟨hqp, _⟩
          · have hij : i = j := Fin.succ_injective _ (qOrd.injective (Subtype.ext hq))
            rw [← hij]; exact eP.injective (Subtype.ext hp)
          · exact (hP_ne_Q _ (eP _).2 _ (qOrd i.succ).2 hqp.symm).elim
      · rw [hM_pi0] at hm; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hm
        rcases hm with h | ⟨i, h⟩
        · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu2⟩
          · exact (hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1.symm).elim
          · exact (hu_ne _ (Finset.mem_union_left _ (eP p).2) hu2.symm).elim
        · rcases hpair_eq _ _ _ _ h with ⟨hq, hp⟩ | ⟨hqp, _⟩
          · have hij : i = j := Fin.succ_injective _ (qOrd.injective (Subtype.ext hq))
            rw [← hij]; exact eP.injective (Subtype.ext hp)
          · exact (hP_ne_Q _ (eP _).2 _ (qOrd i.succ).2 hqp.symm).elim
      · rw [hM_pik k] at hm; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hm
        rcases hm with h | h | ⟨i, _, h⟩
        · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu2⟩
          · exact (hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1.symm).elim
          · exact (hu_ne _ (Finset.mem_union_left _ (eP p).2) hu2.symm).elim
        · rcases hpair_eq _ _ _ _ h with ⟨hq, _⟩ | ⟨hqp, _⟩
          · exact (Fin.succ_ne_zero j (qOrd.injective (Subtype.ext hq))).elim
          · exact (hP_ne_Q _ (eP _).2 _ (qOrd j.succ).2 hqp.symm).elim
        · rcases hpair_eq _ _ _ _ h with ⟨hq, hp⟩ | ⟨hqp, _⟩
          · have hij : i = j := Fin.succ_injective _ (qOrd.injective (Subtype.ext hq))
            rw [← hij]; exact eP.injective (Subtype.ext hp)
          · exact (hP_ne_Q _ (eP _).2 _ (qOrd i.succ).2 hqp.symm).elim
    -- Now case split on e in Mtmpl a:
    rcases hcover7 a with rfl | rfl | rfl | ⟨ka, rfl⟩
    · rw [hM_c1] at h1; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h1
      rcases h1 with rfl | rfl | ⟨j, _, rfl⟩
      · -- {u, eP p1} in Mtmpl b => b = c1!
        rcases hcover7 b with rfl | rfl | rfl | ⟨kb, rfl⟩
        · exact hab rfl
        · rw [hM_c2] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hp⟩ | ⟨hu1, _⟩
            · exact hp12_raw (eP.injective (Subtype.ext hp))
            · exact hu_ne _ (Finset.mem_union_left _ (eP p2).2) hu1
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
        · rw [hM_pi0] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h2
          rcases h2 with h | ⟨j, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hpq⟩ | ⟨hu1, _⟩
            · exact hP_ne_Q _ (eP p1).2 _ (qOrd 0).2 hpq
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
        · rw [hM_pik kb] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hpq⟩ | ⟨hu1, _⟩
            · exact hP_ne_Q _ (eP p1).2 _ (qOrd kb.succ).2 hpq
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd kb.succ).2) hu1
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
      · -- {qOrd 0, qOrd i1.succ} in Mtmpl b => b = c1!
        rcases hcover7 b with rfl | rfl | rfl | ⟨kb, rfl⟩
        · exact hab rfl
        · rw [hM_c2] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu1⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1.symm
          · rcases hpair_eq _ _ _ _ h with ⟨_, hi⟩ | ⟨h0', _⟩
            · exact hi12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext hi)))
            · exact Fin.succ_ne_zero i2 (qOrd.injective (Subtype.ext h0')).symm
          · rcases hpair_eq _ _ _ _ h.symm with ⟨_, hqp⟩ | ⟨hqp, _⟩ <;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
        · rw [hM_pi0] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h2
          rcases h2 with h | ⟨j, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu1⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1.symm
          · rcases hpair_eq _ _ _ _ h.symm with ⟨_, hqp⟩ | ⟨hqp, _⟩ <;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
        · rw [hM_pik kb] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu1⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1.symm
          · rcases hpair_eq _ _ _ _ h with ⟨_, hqp⟩ | ⟨hqp, _⟩ <;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
          · rcases hpair_eq _ _ _ _ h.symm with ⟨_, hqp⟩ | ⟨hqp, _⟩ <;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
      · exact hab (add_right_cancel (hqp_col b j (c1 + s j) h2).symm)
    · rw [hM_c2] at h1; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h1
      rcases h1 with rfl | rfl | ⟨j, _, rfl⟩
      · rcases hcover7 b with rfl | rfl | rfl | ⟨kb, rfl⟩
        · rw [hM_c1] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hp⟩ | ⟨hu1, _⟩
            · exact hp12_raw (eP.injective (Subtype.ext hp)).symm
            · exact hu_ne _ (Finset.mem_union_left _ (eP p1).2) hu1
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
        · exact hab rfl
        · rw [hM_pi0] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h2
          rcases h2 with h | ⟨j, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hpq⟩ | ⟨hu1, _⟩
            · exact hP_ne_Q _ (eP p2).2 _ (qOrd 0).2 hpq
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
        · rw [hM_pik kb] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hpq⟩ | ⟨hu1, _⟩
            · exact hP_ne_Q _ (eP p2).2 _ (qOrd kb.succ).2 hpq
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd kb.succ).2) hu1
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
      · rcases hcover7 b with rfl | rfl | rfl | ⟨kb, rfl⟩
        · rw [hM_c1] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu1⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1.symm
          · rcases hpair_eq _ _ _ _ h with ⟨_, hi⟩ | ⟨h0', _⟩
            · exact hi12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext hi))).symm
            · exact Fin.succ_ne_zero i1 (qOrd.injective (Subtype.ext h0')).symm
          · rcases hpair_eq _ _ _ _ h.symm with ⟨_, hqp⟩ | ⟨hqp, _⟩ <;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
        · exact hab rfl
        · rw [hM_pi0] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h2
          rcases h2 with h | ⟨j, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu1⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1.symm
          · rcases hpair_eq _ _ _ _ h.symm with ⟨_, hqp⟩ | ⟨hqp, _⟩ <;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
        · rw [hM_pik kb] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu1⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1.symm
          · rcases hpair_eq _ _ _ _ h with ⟨_, hqp⟩ | ⟨hqp, _⟩ <;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
          · rcases hpair_eq _ _ _ _ h.symm with ⟨_, hqp⟩ | ⟨hqp, _⟩ <;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
      · exact hab (add_right_cancel (hqp_col b j (c2 + s j) h2).symm)
    · rw [hM_pi0] at h1; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h1
      rcases h1 with rfl | ⟨j, rfl⟩
      · -- {u, qOrd 0} in Mtmpl b => b = pi 0!
        rcases hcover7 b with rfl | rfl | rfl | ⟨kb, rfl⟩
        · rw [hM_c1] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hqp⟩ | ⟨hu1, _⟩
            · exact hP_ne_Q _ (eP p1).2 _ (qOrd 0).2 hqp.symm
            · exact hu_ne _ (Finset.mem_union_left _ (eP p1).2) hu1
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
        · rw [hM_c2] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hqp⟩ | ⟨hu1, _⟩
            · exact hP_ne_Q _ (eP p2).2 _ (qOrd 0).2 hqp.symm
            · exact hu_ne _ (Finset.mem_union_left _ (eP p2).2) hu1
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
        · exact hab rfl
        · rw [hM_pik kb] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hq⟩ | ⟨hu1, _⟩
            · exact Fin.succ_ne_zero kb (qOrd.injective (Subtype.ext hq)).symm
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd kb.succ).2) hu1
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
      · exact hab (add_right_cancel (hqp_col b j (pi 0 + s j) h2).symm)
    · rw [hM_pik ka] at h1; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h1
      rcases h1 with rfl | rfl | ⟨j, _, rfl⟩
      · -- {u, qOrd ka.succ} in Mtmpl b => b = pi ka.succ!
        rcases hcover7 b with rfl | rfl | rfl | ⟨kb, rfl⟩
        · rw [hM_c1] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hqp⟩ | ⟨hu1, _⟩
            · exact hP_ne_Q _ (eP p1).2 _ (qOrd ka.succ).2 hqp.symm
            · exact hu_ne _ (Finset.mem_union_left _ (eP p1).2) hu1
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
        · rw [hM_c2] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hqp⟩ | ⟨hu1, _⟩
            · exact hP_ne_Q _ (eP p2).2 _ (qOrd ka.succ).2 hqp.symm
            · exact hu_ne _ (Finset.mem_union_left _ (eP p2).2) hu1
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
        · rw [hM_pi0] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h2
          rcases h2 with h | ⟨j, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hq⟩ | ⟨hu1, _⟩
            · exact Fin.succ_ne_zero ka (qOrd.injective (Subtype.ext hq))
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
        · rw [hM_pik kb] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hq⟩ | ⟨hu1, _⟩
            · exact hab (congrArg (fun x => pi x.succ) (Fin.succ_injective _ (qOrd.injective (Subtype.ext hq))))
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd kb.succ).2) hu1
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
      · -- {qOrd 0, eP (pi ka.succ + s ka)} in Mtmpl b => b = pi ka.succ (by hhmd_inj!)
        rcases hcover7 b with rfl | rfl | rfl | ⟨kb, rfl⟩
        · rw [hM_c1] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu1⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1.symm
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1.symm
          · rcases hpair_eq _ _ _ _ h with ⟨_, hqp⟩ | ⟨_, hqp⟩ <;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hq, _⟩ | ⟨hqp, _⟩
            · exact Fin.succ_ne_zero j (qOrd.injective (Subtype.ext hq)).symm
            · exact hP_ne_Q _ (eP _).2 _ (qOrd 0).2 hqp.symm
        · rw [hM_c2] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu1⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1.symm
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1.symm
          · rcases hpair_eq _ _ _ _ h with ⟨_, hqp⟩ | ⟨_, hqp⟩ <;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hq, _⟩ | ⟨hqp, _⟩
            · exact Fin.succ_ne_zero j (qOrd.injective (Subtype.ext hq)).symm
            · exact hP_ne_Q _ (eP _).2 _ (qOrd 0).2 hqp.symm
        · rw [hM_pi0] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h2
          rcases h2 with h | ⟨j, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu1⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1.symm
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1.symm
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hq, _⟩ | ⟨hqp, _⟩
            · exact Fin.succ_ne_zero j (qOrd.injective (Subtype.ext hq)).symm
            · exact hP_ne_Q _ (eP _).2 _ (qOrd 0).2 hqp.symm
        · rw [hM_pik kb] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu1⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1.symm
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1.symm
          · rcases hpair_eq _ _ _ _ h with ⟨_, hp⟩ | ⟨hqp, _⟩
            · exact hab (congrArg (fun x => pi x.succ) (hhmd_inj (eP.injective (Subtype.ext hp))))
            · exact hP_ne_Q _ (eP _).2 _ (qOrd 0).2 hqp.symm
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hq, _⟩ | ⟨hqp, _⟩
            · exact Fin.succ_ne_zero j (qOrd.injective (Subtype.ext hq)).symm
            · exact hP_ne_Q _ (eP _).2 _ (qOrd 0).2 hqp.symm
      · exact hab (add_right_cancel (hqp_col b j (pi ka.succ + s j) h2).symm)
  -- Step 6: Verify u-edges, missQ, rd06(Q), rd06(P), exc, RP06, RQ06!
  -- Crucial observation: for EVERY k : Fin 5, qOrd k ∉ B (pi k)!
  -- WAIT A SECOND!! CHECK THAT!!
  -- Could qOrd (j+1) ∈ B (pi (j+1)) when j ∈ {0, 1, 2}?!
  -- Check: qOrd (j+1) ∈ B (cols j), and hmd j = pi (j+1) + s j ∈ F_{cols j}!
  -- If pi (j+1) = cols j, then hmd j = cols j + s j ∉ F_{cols j} (by hs_notF!!), CONTRADICTION!!
  -- SO pi (j+1) ≠ cols j AUTOMATICALLY FOR ALL j = 0, 1, 2!!
  -- AND THEREFORE qOrd k ∉ B (pi k) FOR ALL k : Fin 5!!
  have hq_not_Bpi : ∀ k : Fin 5, (qOrd k : Fin 13) ∉ B (pi k) := fun k hm => by
    cases k using Fin.cases with
    | zero =>
      rw [hqOrd0] at hm
      exact hq0_notT (Finset.mem_biUnion.mpr ⟨pi 0, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hm, hq0Q⟩⟩)
    | succ k' =>
      have hqT : (qOrd k'.succ : Fin 13) ∈ tailQ :=
        Finset.mem_biUnion.mpr ⟨pi k'.succ, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hm, (qOrd k'.succ).2⟩⟩
      obtain ⟨j, hj⟩ := htail_in_123 _ hqT
      have hjk : (⟨j.1 + 1, by omega⟩ : Fin 5) = k'.succ := qOrd.injective (Subtype.ext hj)
      have hjk' : (⟨j.1, by omega⟩ : Fin 4) = k' := Fin.ext (by have h := congrArg Fin.val hjk; dsimp only at h ⊢; rw [Fin.val_succ] at h; omega)
      have hcj : cols j = pi k'.succ := by
        dsimp only [cols]; rw [hj, hcolOf_eq _ (pi k'.succ) (Finset.mem_inter.mpr ⟨hm, (qOrd k'.succ).2⟩)]
      have h1 := hhmd_inF j
      rw [hcj, hjk, hjk'] at h1
      have h2 := hs_notF (pi k'.succ) k'
      rw [h2] at h1; cases h1
  -- Package N06!
  refine ⟨qOrd, i1, i2, p1, p2, N06, hi12, hp12_raw,
    fun c e he => (Finset.mem_filter.mp he).2.1,
    fun c e he => (Finset.mem_filter.mp he).2.2,
    fun c e1 h1 e2 h2 => hM_match c e1 (Finset.mem_filter.mp h1).1 e2 (Finset.mem_filter.mp h2).1,
    fun c1' c2' hne => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hM_disj_col c1' c2' hne),
    ?_⟩
  dsimp only
  set used06 := Finset.univ.biUnion N06
  set rem06 := L2s \ used06
  -- 6a) u-edges in used06:
  have hu_Q_used : ∀ q ∈ Q, ({u, q} : Finset (Fin 13)) ∈ used06 := fun q hq => by
    generalize hk : qOrd.symm ⟨q, hq⟩ = k
    have hkeq : (qOrd k : Fin 13) = q := by rw [← hk]; simp
    refine Finset.mem_biUnion.mpr ⟨pi k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, hu_L2 q (Finset.mem_union_right _ hq), ?_⟩⟩
    · revert hkeq; cases k using Fin.cases with
      | zero => intro hkeq; rw [hM_pi0, ← hkeq]; simp
      | succ k' => intro hkeq; rw [hM_pik k', ← hkeq]; simp
    · rw [Finset.disjoint_left]; intro w hw hwB; simp at hw; rcases hw with rfl | rfl
      · exact hu_notBc (pi k) hwB
      · exact hq_not_Bpi k (hkeq.symm ▸ hwB)
  have hu_p1_used : ({u, (eP p1 : Fin 13)} : Finset (Fin 13)) ∈ used06 :=
    Finset.mem_biUnion.mpr ⟨c1, Finset.mem_univ _, Finset.mem_filter.mpr ⟨by rw [hM_c1]; simp, hu_L2 _ (Finset.mem_union_left _ (eP p1).2),
      Finset.disjoint_left.mpr fun w hw hwB => by simp at hw; rcases hw with rfl | rfl; exact hu_notBc c1 hwB; exact hshift_notBc c1 i1 hwB⟩⟩
  have hu_p2_used : ({u, (eP p2 : Fin 13)} : Finset (Fin 13)) ∈ used06 :=
    Finset.mem_biUnion.mpr ⟨c2, Finset.mem_univ _, Finset.mem_filter.mpr ⟨by rw [hM_c2]; simp, hu_L2 _ (Finset.mem_union_left _ (eP p2).2),
      Finset.disjoint_left.mpr fun w hw hwB => by simp at hw; rcases hw with rfl | rfl; exact hu_notBc c2 hwB; exact hshift_notBc c2 i2 hwB⟩⟩
  have hu_otherP_rem : ∀ p : Fin 7, p ≠ p1 → p ≠ p2 → ({u, (eP p : Fin 13)} : Finset (Fin 13)) ∈ rem06 := fun p hp1 hp2 => by
    refine Finset.mem_sdiff.mpr ⟨hu_L2 _ (Finset.mem_union_left _ (eP p).2), fun hm => ?_⟩
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hm
    have hM := (Finset.mem_filter.mp hc).1
    rcases hcover7 c with rfl | rfl | rfl | ⟨k, rfl⟩
    · rw [hM_c1] at hM; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hM
      rcases hM with h | h | ⟨j, _, h⟩
      · rcases hpair_eq _ _ _ _ h with ⟨_, hp'⟩ | ⟨hu1, _⟩
        · exact hp1 (eP.injective (Subtype.ext hp'))
        · exact hu_ne _ (Finset.mem_union_left _ (eP p1).2) hu1
      · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
      · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
        · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
        · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
    · rw [hM_c2] at hM; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hM
      rcases hM with h | h | ⟨j, _, h⟩
      · rcases hpair_eq _ _ _ _ h with ⟨_, hp'⟩ | ⟨hu1, _⟩
        · exact hp2 (eP.injective (Subtype.ext hp'))
        · exact hu_ne _ (Finset.mem_union_left _ (eP p2).2) hu1
      · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
      · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
        · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
        · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
    · rw [hM_pi0] at hM; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hM
      rcases hM with h | ⟨j, h⟩
      · rcases hpair_eq _ _ _ _ h with ⟨_, hpq⟩ | ⟨hu1, _⟩
        · exact hP_ne_Q _ (eP p).2 _ (qOrd 0).2 hpq
        · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
      · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
        · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
        · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
    · rw [hM_pik k] at hM; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hM
      rcases hM with h | h | ⟨j, _, h⟩
      · rcases hpair_eq _ _ _ _ h with ⟨_, hpq⟩ | ⟨hu1, _⟩
        · exact hP_ne_Q _ (eP p).2 _ (qOrd k.succ).2 hpq
        · exact hu_ne _ (Finset.mem_union_right _ (qOrd k.succ).2) hu1
      · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩
        · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
        · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
      · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
        · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
        · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
  -- 6b) missQ edges NOT in rem06:
  have hmiss1 : ({(qOrd 0 : Fin 13), (qOrd i1.succ : Fin 13)} : Finset (Fin 13)) ∉ rem06 := fun hm => by
    obtain ⟨hL2, hnotU⟩ := Finset.mem_sdiff.mp hm
    refine hnotU (Finset.mem_biUnion.mpr ⟨c1, Finset.mem_univ _, Finset.mem_filter.mpr ⟨by rw [hM_c1]; simp, hL2, ?_⟩⟩)
    rw [Finset.disjoint_left]; intro w hw hwB; simp at hw
    rcases hw with rfl | rfl
    · have : (qOrd 0 : Fin 13) ∈ B c1 ∩ Q := Finset.mem_inter.mpr ⟨hwB, (qOrd 0).2⟩; rw [hBc1_empty] at this; simp at this
    · have : (qOrd i1.succ : Fin 13) ∈ B c1 ∩ Q := Finset.mem_inter.mpr ⟨hwB, (qOrd i1.succ).2⟩; rw [hBc1_empty] at this; simp at this
  have hmiss2 : ({(qOrd 0 : Fin 13), (qOrd i2.succ : Fin 13)} : Finset (Fin 13)) ∉ rem06 := fun hm => by
    obtain ⟨hL2, hnotU⟩ := Finset.mem_sdiff.mp hm
    refine hnotU (Finset.mem_biUnion.mpr ⟨c2, Finset.mem_univ _, Finset.mem_filter.mpr ⟨by rw [hM_c2]; simp, hL2, ?_⟩⟩)
    rw [Finset.disjoint_left]; intro w hw hwB; simp at hw
    rcases hw with rfl | rfl
    · have : (qOrd 0 : Fin 13) ∈ B c2 ∩ Q := Finset.mem_inter.mpr ⟨hwB, (qOrd 0).2⟩; rw [hBc2_empty] at this; simp at this
    · have : (qOrd i2.succ : Fin 13) ∈ B c2 ∩ Q := Finset.mem_inter.mpr ⟨hwB, (qOrd i2.succ).2⟩; rw [hBc2_empty] at this; simp at this
  -- 6c) Exact neighbor-set bounds in rem06 for q in Q and p in P!
  -- Helper: any edge e in rem06 containing v has the form {v, w} for unique w != v!
  have hrem_card_eq_nbrs : ∀ v : Fin 13, (rem06.filter fun e => v ∈ e).card = (Finset.univ.filter fun w : Fin 13 => ({v, w} : Finset (Fin 13)) ∈ rem06).card := fun v => by
    refine Finset.card_bij (fun e he => (e.erase v).min' (by
      have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).2
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_filter.mp he).2, he2]; omega)) ?_ ?_ ?_
    · intro e he
      have heR := (Finset.mem_filter.mp he).1; have hv := (Finset.mem_filter.mp he).2
      have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp heR).1).2
      have h1 : (e.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv, he2]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
      have hmin : (e.erase v).min' ⟨w, by rw [hw]; simp⟩ = w := by simp [hw]
      have heeq : e = {v, w} := by rw [← Finset.insert_erase hv, hw]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin.symm ▸ heeq ▸ heR⟩
    · intro e1 h1 e2 h2 heq
      have h1v := (Finset.mem_filter.mp h1).2; have h2v := (Finset.mem_filter.mp h2).2
      have h1c : (e1.erase v).card = 1 := by rw [Finset.card_erase_of_mem h1v, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).2]
      have h2c : (e2.erase v).card = 1 := by rw [Finset.card_erase_of_mem h2v, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).2]
      obtain ⟨w1, hw1⟩ := Finset.card_eq_one.mp h1c; obtain ⟨w2, hw2⟩ := Finset.card_eq_one.mp h2c
      have hm1 : (e1.erase v).min' ⟨w1, by rw [hw1]; simp⟩ = w1 := by simp [hw1]
      have hm2 : (e2.erase v).min' ⟨w2, by rw [hw2]; simp⟩ = w2 := by simp [hw2]
      rw [hm1, hm2] at heq; subst heq
      rw [← Finset.insert_erase h1v, hw1, ← Finset.insert_erase h2v, hw2]
    · intro w hw
      have hwR := (Finset.mem_filter.mp hw).2
      have hvw : v ≠ w := fun h => by
        have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwR).1).2; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
      refine ⟨{v, w}, Finset.mem_filter.mpr ⟨hwR, by simp⟩, ?_⟩
      have her : ({v, w} : Finset (Fin 13)).erase v = {w} := by ext x; simp; intro h; rw [h]; exact hvw.symm
      simp [her]
  -- Helper: for any q in Q, every edge {q, w} in rem06 has w in P u Q (since {u, q} in used06 and w != q)!
  have hQ_nbr_sub : ∀ q ∈ Q, (Finset.univ.filter fun w : Fin 13 => ({q, w} : Finset (Fin 13)) ∈ rem06) ⊆ P ∪ Q := fun q hq w hw => by
    have hR := (Finset.mem_filter.mp hw).2
    by_cases hwu : w = u
    · subst hwu; exfalso; rw [Finset.pair_comm] at hR; exact (Finset.mem_sdiff.mp hR).2 (hu_Q_used q hq)
    · -- Any w != u is in W = P u Q!
      by_contra hnotW
      have hcardW : (P ∪ Q).card = 12 := by rw [Finset.card_union_of_disjoint hPQ, hP7, hQ5]
      have hsub : insert u (insert w (P ∪ Q)) ⊆ Finset.univ := Finset.subset_univ _
      have hc := Finset.card_le_card hsub
      have hu_notIns : u ∉ insert w (P ∪ Q) := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2; exact hwu h1.symm; exact hu_notW (hW.symm ▸ h2)
      rw [Finset.card_insert_of_notMem hu_notIns,
        Finset.card_insert_of_notMem hnotW, hcardW, Finset.card_univ, Fintype.card_fin] at hc; omega
  -- Helper: if {qOrd j.succ, eP p} in rem06 (j : Fin 4, p : Fin 7), then c := p - s j satisfies:
  -- c = pi j.succ OR (c = c1 ∧ j = i1) OR (c = c2 ∧ j = i2) OR qOrd j.succ ∈ B c!
  have hQP_rem_cases : ∀ (j : Fin 4) (p : Fin 7),
      ({(qOrd j.succ : Fin 13), (eP p : Fin 13)} : Finset (Fin 13)) ∈ rem06 →
      p - s j = pi j.succ ∨ (p - s j = c1 ∧ j = i1) ∨ (p - s j = c2 ∧ j = i2) ∨ (qOrd j.succ : Fin 13) ∈ B (p - s j) := fun j p hm => by
    obtain ⟨hL2, hnotU⟩ := Finset.mem_sdiff.mp hm
    set c := p - s j
    have hcp : c + s j = p := sub_add_cancel p (s j)
    by_contra hnone; push Not at hnone
    obtain ⟨hne_pi, hne_c1, hne_c2, hnotB⟩ := hnone
    refine hnotU (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, hL2, ?_⟩⟩)
    · rcases hcover7 c with hc | hc | hc | ⟨k, hc⟩
      · rw [hc, hM_c1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨j, Finset.mem_erase.mpr ⟨hne_c1 hc, Finset.mem_univ _⟩, by rw [← hc, hcp]⟩))
      · rw [hc, hM_c2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨j, Finset.mem_erase.mpr ⟨hne_c2 hc, Finset.mem_univ _⟩, by rw [← hc, hcp]⟩))
      · rw [hc, hM_pi0]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by rw [← hc, hcp]⟩)
      · have hjk : j ≠ k := fun h => hne_pi (hc.trans (by rw [h]))
        rw [hc, hM_pik k]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ _⟩, by rw [← hc, hcp]⟩))
    · rw [Finset.disjoint_left]; intro w hw hwB; simp at hw; rcases hw with rfl | rfl
      · exact hnotB hwB
      · exact hshift_notBc c j (hcp.symm ▸ hwB)
  -- Helper: if {qOrd 0, eP p} in rem06, then p ∉ {pi k.succ + s k | k : Fin 4}!
  have hQ0P_rem : ∀ p : Fin 7,
      ({(qOrd 0 : Fin 13), (eP p : Fin 13)} : Finset (Fin 13)) ∈ rem06 →
      ∀ k : Fin 4, p ≠ pi k.succ + s k := fun p hm k heq => by
    obtain ⟨hL2, hnotU⟩ := Finset.mem_sdiff.mp hm
    refine hnotU (Finset.mem_biUnion.mpr ⟨pi k.succ, Finset.mem_univ _, Finset.mem_filter.mpr ⟨by rw [hM_pik k, heq]; simp, hL2, ?_⟩⟩)
    rw [Finset.disjoint_left]; intro w hw hwB; simp at hw; rcases hw with rfl | rfl
    · exact hq0_notT (Finset.mem_biUnion.mpr ⟨pi k.succ, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hqOrd0 ▸ hwB, hq0Q⟩⟩)
    · exact hshift_notBc (pi k.succ) k (heq ▸ hwB)
  -- Helper: if qOrd j.succ ∈ B c0 (so j.1 < 3, c0 = cols j), then {qOrd j.succ, eP (pi j.succ + s j)} ∉ L2s!
  have htail_hmd_notL2 : ∀ (j : Fin 4) (c0 : Fin 7), (qOrd j.succ : Fin 13) ∈ B c0 →
      ({(qOrd j.succ : Fin 13), (eP (pi j.succ + s j) : Fin 13)} : Finset (Fin 13)) ∉ rem06 := fun j c0 hmem hm => by
    have hL2 := (Finset.mem_sdiff.mp hm).1
    have hqT : (qOrd j.succ : Fin 13) ∈ tailQ := Finset.mem_biUnion.mpr ⟨c0, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hmem, (qOrd j.succ).2⟩⟩
    obtain ⟨j3, hj3⟩ := htail_in_123 _ hqT
    have hjeq_succ : (⟨j3.1 + 1, by omega⟩ : Fin 5) = j.succ := qOrd.injective (Subtype.ext hj3)
    have hjeq : (⟨j3.1, by omega⟩ : Fin 4) = j := Fin.ext (by have h := congrArg Fin.val hjeq_succ; dsimp only at h ⊢; rw [Fin.val_succ] at h; omega)
    have hcj : cols j3 = c0 := by dsimp only [cols]; rw [hj3, hcolOf_eq _ c0 (Finset.mem_inter.mpr ⟨hmem, (qOrd j.succ).2⟩)]
    have h1 := hhmd_inF j3; rw [hcj, hjeq_succ, hjeq] at h1
    have hpBc0 : (eP (pi j.succ + s j) : Fin 13) ∈ B c0 := by
      have hk' : pi j.succ + s j = c0 ∨ pi j.succ + s j = c0 + 1 ∨ pi j.succ + s j = c0 + 3 :=
        isFanoPt_true_cases c0 (pi j.succ + s j) h1
      have : (eP (pi j.succ + s j) : Fin 13) ∈ B c0 ∩ P := by
        rw [hBP c0]; simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hk' with h | h | h <;> simp [h]
      exact (Finset.mem_inter.mp this).1
    exact (mem_L2_iff L hsize hlin hcov (hP_ne_Q _ (eP _).2 _ (qOrd j.succ).2).symm).mp hL2 (B c0) (hBL3 c0) ⟨hmem, hpBc0⟩
  -- Now prove ALL 5 remaining degree bounds!
  -- (A) RP06_bound:
  have hRP06 : ∀ q ∈ Q, (P.filter fun p => ({q, p} : Finset (Fin 13)) ∈ rem06).card ≤
      if q = (qOrd 0 : Fin 13) then 3 else 2 := fun q hq => by
    generalize hk : qOrd.symm ⟨q, hq⟩ = k
    have hkeq : (qOrd k : Fin 13) = q := by rw [← hk]; simp
    revert hkeq; cases k using Fin.cases with
    | zero =>
      intro hkeq
      rw [if_pos hkeq.symm]
      set Hmd := (Finset.univ : Finset (Fin 4)).image fun i => (eP (pi i.succ + s i) : Fin 13)
      have hHmd4 : Hmd.card = 4 := by
        rw [Finset.card_image_of_injective _ (fun a b h => hhmd_inj (eP.injective (Subtype.ext h))), Finset.card_univ, Fintype.card_fin]
      have hHmd_sub : Hmd ⊆ P := Finset.image_subset_iff.mpr fun i _ => (eP _).2
      have hsub : (P.filter fun p => ({q, p} : Finset (Fin 13)) ∈ rem06) ⊆ P \ Hmd := fun p hp => by
        obtain ⟨hpP, hpR⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_sdiff.mpr ⟨hpP, fun hH => ?_⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
        exact hQ0P_rem (pi i.succ + s i) (hkeq ▸ hpR) i rfl
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hHmd_sub, hP7, hHmd4] at hc; exact hc
    | succ j =>
      intro hkeq
      have hne0 : q ≠ (qOrd 0 : Fin 13) := fun h => Fin.succ_ne_zero j (qOrd.injective (Subtype.ext (hkeq.trans h)))
      rw [if_neg hne0]
      -- At most 2 choices for p in P!
      by_cases htail : ∃ c0 : Fin 7, (qOrd j.succ : Fin 13) ∈ B c0
      · obtain ⟨c0, hc0⟩ := htail
        -- Possible p: ONLY c0 + s j, and (c1 + s i1 if j = i1 else c2 + s i2 if j = i2)! (since pi j.succ + s j is NOT in rem06!)
        have hsub : (P.filter fun p => ({q, p} : Finset (Fin 13)) ∈ rem06) ⊆
            {(eP (c0 + s j) : Fin 13), (eP (if j = i1 then p1 else p2) : Fin 13)} := fun p hp => by
          obtain ⟨hpP, hpR⟩ := Finset.mem_filter.mp hp
          set p' := eP.symm ⟨p, hpP⟩
          have hp'eq : (eP p' : Fin 13) = p := by simp [p']
          have hcas := hQP_rem_cases j p' (hkeq ▸ hp'eq ▸ hpR)
          rcases hcas with h1 | ⟨h1, hji1⟩ | ⟨h1, hji2⟩ | hB'
          · exfalso; have : p' = pi j.succ + s j := by rw [← h1, sub_add_cancel]
            exact htail_hmd_notL2 j c0 hc0 (this ▸ hkeq ▸ hp'eq ▸ hpR)
          · have : p' = p1 := by dsimp only [p1]; rw [← hji1, ← h1, sub_add_cancel]
            simp [← hp'eq, this, hji1]
          · have : p' = p2 := by dsimp only [p2]; rw [← hji2, ← h1, sub_add_cancel]
            have hne1 : j ≠ i1 := hji2 ▸ hi12.symm
            simp [← hp'eq, this, hne1]
          · have hceq : p' - s j = c0 := by
              by_contra hne
              exact Finset.disjoint_left.mp (hBQ _ _ hne) (Finset.mem_inter.mpr ⟨hB', (qOrd j.succ).2⟩) (Finset.mem_inter.mpr ⟨hc0, (qOrd j.succ).2⟩)
            have : p' = c0 + s j := by rw [← hceq, sub_add_cancel]
            simp [← hp'eq, this]
        exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
      · push Not at htail
        have hsub : (P.filter fun p => ({q, p} : Finset (Fin 13)) ∈ rem06) ⊆
            {(eP (pi j.succ + s j) : Fin 13), (eP (if j = i1 then p1 else p2) : Fin 13)} := fun p hp => by
          obtain ⟨hpP, hpR⟩ := Finset.mem_filter.mp hp
          set p' := eP.symm ⟨p, hpP⟩
          have hp'eq : (eP p' : Fin 13) = p := by simp [p']
          have hcas := hQP_rem_cases j p' (hkeq ▸ hp'eq ▸ hpR)
          rcases hcas with h1 | ⟨h1, hji1⟩ | ⟨h1, hji2⟩ | hB'
          · have : p' = pi j.succ + s j := by rw [← h1, sub_add_cancel]
            simp [← hp'eq, this]
          · have : p' = p1 := by dsimp only [p1]; rw [← hji1, ← h1, sub_add_cancel]
            simp [← hp'eq, this, hji1]
          · have : p' = p2 := by dsimp only [p2]; rw [← hji2, ← h1, sub_add_cancel]
            have hne1 : j ≠ i1 := hji2 ▸ hi12.symm
            simp [← hp'eq, this, hne1]
          · exact (htail _ hB').elim
        exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  -- (B) RQ06_bound:
  have hRQ06 : ∀ q ∈ Q, (Q.filter fun q' => ({q, q'} : Finset (Fin 13)) ∈ rem06).card ≤
      if q = (qOrd 0 : Fin 13) then 2 else if q = (qOrd i1.succ : Fin 13) ∨ q = (qOrd i2.succ : Fin 13) then 3 else 4 := fun q hq => by
    have hnot_self : q ∉ Q.filter fun q' => ({q, q'} : Finset (Fin 13)) ∈ rem06 := fun hm => by
      have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).2).1).2
      rw [Finset.pair_eq_singleton, Finset.card_singleton] at h2; omega
    split_ifs with h0 h12
    · subst h0
      have hsub : (Q.filter fun q' => ({(qOrd 0 : Fin 13), q'} : Finset (Fin 13)) ∈ rem06) ⊆
          Q \ {(qOrd 0 : Fin 13), (qOrd i1.succ : Fin 13), (qOrd i2.succ : Fin 13)} := fun q' hq' => by
        obtain ⟨hq'Q, hR⟩ := Finset.mem_filter.mp hq'
        refine Finset.mem_sdiff.mpr ⟨hq'Q, fun hm => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact hnot_self hq'
        · exact hmiss1 hR
        · exact hmiss2 hR
      have h3sub : ({(qOrd 0 : Fin 13), (qOrd i1.succ : Fin 13), (qOrd i2.succ : Fin 13)} : Finset _) ⊆ Q := fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl; exact (qOrd 0).2; exact (qOrd i1.succ).2; exact (qOrd i2.succ).2
      have hne01 : (qOrd 0 : Fin 13) ≠ (qOrd i1.succ : Fin 13) := fun h => Fin.succ_ne_zero i1 (qOrd.injective (Subtype.ext h)).symm
      have hne02 : (qOrd 0 : Fin 13) ≠ (qOrd i2.succ : Fin 13) := fun h => Fin.succ_ne_zero i2 (qOrd.injective (Subtype.ext h)).symm
      have hne12 : (qOrd i1.succ : Fin 13) ≠ (qOrd i2.succ : Fin 13) := fun h => hi12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h)))
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h3sub, Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12, hQ5] at hc
      exact hc
    · have hsub : (Q.filter fun q' => ({q, q'} : Finset (Fin 13)) ∈ rem06) ⊆ Q \ {q, (qOrd 0 : Fin 13)} := fun q' hq' => by
        obtain ⟨hq'Q, hR⟩ := Finset.mem_filter.mp hq'
        refine Finset.mem_sdiff.mpr ⟨hq'Q, fun hm => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hnot_self hq'
        · rw [Finset.pair_comm] at hR; rcases h12 with rfl | rfl; exact hmiss1 hR; exact hmiss2 hR
      have h2sub : ({q, (qOrd 0 : Fin 13)} : Finset _) ⊆ Q := fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hq; exact (qOrd 0).2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h2sub, Finset.card_pair h0, hQ5] at hc; exact hc
    · have hsub : (Q.filter fun q' => ({q, q'} : Finset (Fin 13)) ∈ rem06) ⊆ Q.erase q := fun q' hq' =>
        Finset.mem_erase.mpr ⟨fun h => hnot_self (h ▸ hq'), (Finset.mem_filter.mp hq').1⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hq, hQ5] at hc; exact hc
  -- (C) rd06_Q: for every q in Q, (rem06 filter q in e).card <= 5 - dex q!
  have hrd06_Q : ∀ q ∈ Q, (rem06.filter fun e => q ∈ e).card ≤ 5 - dex q := fun q hq => by
    rw [hrem_card_eq_nbrs q]
    set Nq := Finset.univ.filter fun w : Fin 13 => ({q, w} : Finset (Fin 13)) ∈ rem06
    -- Split Nq into Nq cap P and Nq cap Q!
    have hsplit : Nq.card = (P.filter fun p => ({q, p} : Finset (Fin 13)) ∈ rem06).card +
        (Q.filter fun q' => ({q, q'} : Finset (Fin 13)) ∈ rem06).card := by
      have hu : (P.filter fun p => ({q, p} : Finset (Fin 13)) ∈ rem06) ∪ (Q.filter fun q' => ({q, q'} : Finset (Fin 13)) ∈ rem06) = Nq := by
        ext w; simp only [Nq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h, fun h => by
          rcases Finset.mem_union.mp (hQ_nbr_sub q hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) with hP | hQ
          · exact Or.inl ⟨hP, h⟩
          · exact Or.inr ⟨hQ, h⟩⟩
      rw [← hu, Finset.card_union_of_disjoint (hPQ.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    -- Notice: for EVERY q in Q, BEFORE subtracting extra blocks:
    -- (P-allowed cap Q-allowed) has size AT MOST 5!
    -- Specifically, define Allowed(q) subset P u Q of size <= 5 containing Nq AND disjoint from X.erase q for EVERY X in extra containing q?
    -- Better: Allowed(q) = AllowedP(q) u AllowedQ(q) where |Allowed(q)| <= 5, Nq subset Allowed(q),
    -- AND every X in extra with q in X hits Allowed(q) in AT LEAST ONE vertex w != q (disjoint across distinct X by linearity)!
    -- Therefore |Nq| <= |Allowed(q)| - dex(q) <= 5 - dex(q)!!
    generalize hk : qOrd.symm ⟨q, hq⟩ = k
    have hkeq : (qOrd k : Fin 13) = q := by rw [← hk]; simp
    revert hkeq; cases k using Fin.cases with
    | zero =>
      intro hkeq
      -- q = q0: AllowedQ = Q \ {q0, qOrd i1.succ, qOrd i2.succ} (size 2), AllowedP = P \ Hmd (size 3)!
      set Hmd := (Finset.univ : Finset (Fin 4)).image fun i => (eP (pi i.succ + s i) : Fin 13)
      set AllQ := Q \ {(qOrd 0 : Fin 13), (qOrd i1.succ : Fin 13), (qOrd i2.succ : Fin 13)}
      set AllP := P \ Hmd
      have hAllQ2 : AllQ.card = 2 := by
        have h3sub : ({(qOrd 0 : Fin 13), (qOrd i1.succ : Fin 13), (qOrd i2.succ : Fin 13)} : Finset _) ⊆ Q := fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl; exact (qOrd 0).2; exact (qOrd i1.succ).2; exact (qOrd i2.succ).2
        have hne01 : (qOrd 0 : Fin 13) ≠ (qOrd i1.succ : Fin 13) := fun h => Fin.succ_ne_zero i1 (qOrd.injective (Subtype.ext h)).symm
        have hne02 : (qOrd 0 : Fin 13) ≠ (qOrd i2.succ : Fin 13) := fun h => Fin.succ_ne_zero i2 (qOrd.injective (Subtype.ext h)).symm
        have hne12 : (qOrd i1.succ : Fin 13) ≠ (qOrd i2.succ : Fin 13) := fun h => hi12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h)))
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h3sub, Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12, hQ5]
      have hAllP3 : AllP.card = 3 := by
        have hHmd4 : Hmd.card = 4 := by
          rw [Finset.card_image_of_injective _ (fun a b h => hhmd_inj (eP.injective (Subtype.ext h))), Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.image_subset_iff.mpr fun i _ => (eP _).2), hP7, hHmd4]
      set All := AllP ∪ AllQ
      have hAll5 : All.card = 5 := by
        rw [Finset.card_union_of_disjoint (hPQ.mono Finset.sdiff_subset Finset.sdiff_subset), hAllP3, hAllQ2]
      have hNq_sub : Nq ⊆ All := fun w hw => by
        have hR := (Finset.mem_filter.mp hw).2
        rcases Finset.mem_union.mp (hQ_nbr_sub q hq hw) with hwP | hwQ
        · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwP, fun hH => ?_⟩)
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH; exact hQ0P_rem _ (hkeq ▸ hR) i rfl
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwQ, fun hm => ?_⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h0 | h1 | h2
          · have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2
            rw [h0, hkeq, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
          · rw [← hkeq, h1] at hR; exact hmiss1 hR
          · rw [← hkeq, h2] at hR; exact hmiss2 hR
      -- Every X in extra with q0 in X hits AllQ (by h_avoid_i12!) in a vertex NOT in Nq, disjoint across X!
      set E0 := extra.filter fun X => q ∈ X
      have hpick : ∀ X ∈ E0, ∃ w ∈ All \ Nq, w ∈ X := fun X hX => by
        have hXex := (Finset.mem_filter.mp hX).1; have hqX := (Finset.mem_filter.mp hX).2
        have hnot := h_avoid_i12 X hXex (hqOrd0.symm ▸ hkeq ▸ hqX)
        rw [Finset.not_subset] at hnot
        obtain ⟨w, hwXQ, hw_not⟩ := hnot
        have hwX := (Finset.mem_inter.mp hwXQ).1; have hwQ := (Finset.mem_inter.mp hwXQ).2
        have hwne : w ≠ q := fun h => hw_not (by rw [h, ← hkeq, hqOrd0]; simp)
        refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwQ, fun hm => hw_not (hqOrd0 ▸ hm)⟩), fun hwNq => ?_⟩, hwX⟩
        exact (mem_L2_iff L hsize hlin hcov hwne.symm).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwNq).2).1 X (Finset.mem_sdiff.mp hXex).1 ⟨hqX, hwX⟩
      let f : Finset (Fin 13) → Fin 13 := fun X => if h : X ∈ E0 then Classical.choose (hpick X h) else q
      have hinj : E0.card ≤ (All \ Nq).card := Finset.card_le_card_of_injOn f (fun X hX => by rw [Finset.mem_coe] at hX ⊢; dsimp only [f]; rw [dif_pos hX]; exact (Classical.choose_spec (hpick X hX)).1)
        (fun X1 h1 X2 h2 heq => by
          rw [Finset.mem_coe] at h1 h2
          dsimp only [f] at heq; rw [dif_pos h1, dif_pos h2] at heq
          set w := Classical.choose (hpick X1 h1)
          have hwAll : w ∈ All := (Finset.mem_sdiff.mp (Classical.choose_spec (hpick X1 h1)).1).1
          have hwne : w ≠ q := fun h => by
            rw [h] at hwAll; rcases Finset.mem_union.mp hwAll with hP | hQ
            · exact hP_ne_Q _ (Finset.mem_sdiff.mp hP).1 q hq rfl
            · exact (Finset.mem_sdiff.mp hQ).2 (by rw [← hkeq]; simp)
          by_contra hne
          have h2s : ({q, w} : Finset _) ⊆ X1 ∩ X2 := fun z hz => by
            simp at hz; rw [Finset.mem_inter]; rcases hz with rfl | rfl
            · exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
            · exact ⟨(Classical.choose_spec (hpick X1 h1)).2, heq ▸ (Classical.choose_spec (hpick X2 h2)).2⟩
          have hc := (Finset.card_le_card h2s).trans (hlin X1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).1
            X2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).1 hne)
          rw [Finset.card_pair hwne.symm] at hc; omega)
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNq_sub, hAll5] at hinj
      have hle5 : Nq.card ≤ 5 := (Finset.card_le_card hNq_sub).trans (by omega)
      dsimp only [dex]; change Nq.card ≤ 5 - E0.card; omega
    | succ j =>
      intro hkeq
      -- q = qOrd j.succ! Split into j in {i1, i2} (|AllQ|=3, |AllP|<=2) vs j not in {i1, i2} (|AllQ|=4, |AllP|<=1)!
      have hne0 : q ≠ (qOrd 0 : Fin 13) := fun h => Fin.succ_ne_zero j (qOrd.injective (Subtype.ext (hkeq.trans h)))
      by_cases hj12 : j = i1 ∨ j = i2
      · -- AllQ = Q \ {q, qOrd 0} (size 3), AllP = {(eP (if tail then c0+s j else pi j.succ+s j)), (eP (if j=i1 then p1 else p2))} (size <= 2)!
        set AllQ := Q \ {q, (qOrd 0 : Fin 13)}
        have hAllQ3 : AllQ.card = 3 := by
          have h2s : ({q, (qOrd 0 : Fin 13)} : Finset _) ⊆ Q := fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hq; exact (qOrd 0).2
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h2s, Finset.card_pair hne0, hQ5]
        set pA : Fin 13 := if h : ∃ c0 : Fin 7, q ∈ B c0 then (eP (Classical.choose h + s j) : Fin 13) else (eP (pi j.succ + s j) : Fin 13)
        set pB : Fin 13 := (eP (if j = i1 then p1 else p2) : Fin 13)
        set AllP : Finset (Fin 13) := {pA, pB}
        have hAllP_sub : AllP ⊆ P := fun w hw => by
          simp only [AllP, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · dsimp only [pA]; split_ifs <;> exact (eP _).2
          · exact (eP _).2
        have hAllP_le2 : AllP.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        set All := AllP ∪ AllQ
        have hAll_le5 : All.card ≤ 5 := by
          calc All.card = AllP.card + AllQ.card := Finset.card_union_of_disjoint (hPQ.mono hAllP_sub Finset.sdiff_subset)
            _ ≤ 5 := by omega
        have hNq_sub : Nq ⊆ All := fun w hw => by
          have hR := (Finset.mem_filter.mp hw).2
          rcases Finset.mem_union.mp (hQ_nbr_sub q hq hw) with hwP | hwQ
          · refine Finset.mem_union_left _ ?_
            set p' := eP.symm ⟨w, hwP⟩
            have hp'eq : (eP p' : Fin 13) = w := by simp [p']
            have hcas := hQP_rem_cases j p' (hkeq ▸ hp'eq ▸ hR)
            rcases hcas with h1 | ⟨h1, hji1⟩ | ⟨h1, hji2⟩ | hB'
            · have hp1' : p' = pi j.succ + s j := by rw [← h1, sub_add_cancel]
              by_cases htail : ∃ c0 : Fin 7, q ∈ B c0
              · obtain ⟨c0, hc0⟩ := htail
                exact (htail_hmd_notL2 j c0 (hkeq.symm ▸ hc0) (hp1' ▸ hkeq ▸ hp'eq ▸ hR)).elim
              · simp [AllP, pA, htail, ← hp'eq, hp1']
            · have : p' = p1 := by dsimp only [p1]; rw [← hji1, ← h1, sub_add_cancel]
              simp [AllP, pB, ← hp'eq, this, hji1]
            · have : p' = p2 := by dsimp only [p2]; rw [← hji2, ← h1, sub_add_cancel]
              have hne1 : j ≠ i1 := hji2 ▸ hi12.symm
              simp [AllP, pB, ← hp'eq, this, hne1]
            · have htail : ∃ c0 : Fin 7, q ∈ B c0 := ⟨p' - s j, hkeq ▸ hB'⟩
              have hceq : p' - s j = Classical.choose htail := by
                by_contra hne
                exact Finset.disjoint_left.mp (hBQ _ _ hne) (Finset.mem_inter.mpr ⟨hB', (qOrd j.succ).2⟩)
                  (Finset.mem_inter.mpr ⟨hkeq.symm ▸ Classical.choose_spec htail, (qOrd j.succ).2⟩)
              have : p' = Classical.choose htail + s j := by rw [← hceq, sub_add_cancel]
              simp [AllP, pA, htail, ← hp'eq, this]
          · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwQ, fun hm => ?_⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl
            · have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2; rw [Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
            · rw [Finset.pair_comm] at hR; rcases hj12 with rfl | rfl; exact hmiss1 (hkeq ▸ hR); exact hmiss2 (hkeq ▸ hR)
        -- Every X in extra with q in X hits AllQ! (If X cap Q subset {q, q0}, then q0 in X and X cap Q subset {q0, qOrd i1.succ, qOrd i2.succ}, contradicting h_avoid_i12!)
        set Eq := extra.filter fun X => q ∈ X
        have hpick : ∀ X ∈ Eq, ∃ w ∈ All \ Nq, w ∈ X := fun X hX => by
          have hXex := (Finset.mem_filter.mp hX).1; have hqX := (Finset.mem_filter.mp hX).2
          have hex_w : ∃ w ∈ X ∩ Q, w ≠ q ∧ w ≠ (qOrd 0 : Fin 13) := by
            by_contra hno; push Not at hno
            have h2 := (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hXex).2
            obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hqX, hq⟩)]; omega : 0 < ((X ∩ Q).erase q).card)
            have hyne : y ≠ q := (Finset.mem_erase.mp hy).1
            have hy0 : y = (qOrd 0 : Fin 13) := hno y (Finset.mem_of_mem_erase hy) hyne
            have hq0X : q0 ∈ X := hqOrd0 ▸ hy0 ▸ (Finset.mem_inter.mp (Finset.mem_of_mem_erase hy)).1
            refine h_avoid_i12 X hXex hq0X (fun z hz => ?_)
            by_cases hzq : z = q
            · subst hzq; rcases hj12 with rfl | rfl <;> simp [← hkeq]
            · have := hno z hz hzq; rw [this, hqOrd0]; simp
          obtain ⟨w, hwXQ, hwq, hw0⟩ := hex_w
          refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hwXQ).2, by simp [hwq, hw0]⟩), fun hwNq => ?_⟩,
            (Finset.mem_inter.mp hwXQ).1⟩
          exact (mem_L2_iff L hsize hlin hcov hwq.symm).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwNq).2).1 X (Finset.mem_sdiff.mp hXex).1 ⟨hqX, (Finset.mem_inter.mp hwXQ).1⟩
        let f : Finset (Fin 13) → Fin 13 := fun X => if h : X ∈ Eq then Classical.choose (hpick X h) else q
        have hinj : Eq.card ≤ (All \ Nq).card := Finset.card_le_card_of_injOn f (fun X hX => by rw [Finset.mem_coe] at hX ⊢; dsimp only [f]; rw [dif_pos hX]; exact (Classical.choose_spec (hpick X hX)).1)
          (fun X1 h1 X2 h2 heq => by
            rw [Finset.mem_coe] at h1 h2
            dsimp only [f] at heq; rw [dif_pos h1, dif_pos h2] at heq
            set w := Classical.choose (hpick X1 h1)
            have hwAll : w ∈ All := (Finset.mem_sdiff.mp (Classical.choose_spec (hpick X1 h1)).1).1
            have hwne : w ≠ q := fun h => by
              rw [h] at hwAll; rcases Finset.mem_union.mp hwAll with hP | hQ
              · exact hP_ne_Q _ (hAllP_sub hP) q hq rfl
              · exact (Finset.mem_sdiff.mp hQ).2 (by simp)
            by_contra hne
            have h2s : ({q, w} : Finset _) ⊆ X1 ∩ X2 := fun z hz => by
              simp at hz; rw [Finset.mem_inter]; rcases hz with rfl | rfl
              · exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
              · exact ⟨(Classical.choose_spec (hpick X1 h1)).2, heq ▸ (Classical.choose_spec (hpick X2 h2)).2⟩
            have hc := (Finset.card_le_card h2s).trans (hlin X1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).1
              X2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).1 hne)
            rw [Finset.card_pair hwne.symm] at hc; omega)
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNq_sub] at hinj
        have hle5 : Nq.card ≤ All.card := Finset.card_le_card hNq_sub
        dsimp only [dex]; change Nq.card ≤ 5 - Eq.card; omega
      · -- j not in {i1, i2}: AllQ = Q.erase q (size 4), AllP = {pA} (size 1) => |All| = 5!
        push Not at hj12
        set AllQ := Q.erase q
        have hAllQ4 : AllQ.card = 4 := by rw [Finset.card_erase_of_mem hq, hQ5]
        set pA : Fin 13 := if h : ∃ c0 : Fin 7, q ∈ B c0 then (eP (Classical.choose h + s j) : Fin 13) else (eP (pi j.succ + s j) : Fin 13)
        set AllP : Finset (Fin 13) := {pA}
        have hAllP_sub : AllP ⊆ P := fun w hw => by
          rw [Finset.mem_singleton] at hw; subst hw; dsimp only [pA]; split_ifs <;> exact (eP _).2
        set All := AllP ∪ AllQ
        have hAll5 : All.card = 5 := by
          rw [Finset.card_union_of_disjoint (hPQ.mono hAllP_sub (Finset.erase_subset _ _)), Finset.card_singleton, hAllQ4]
        have hNq_sub : Nq ⊆ All := fun w hw => by
          have hR := (Finset.mem_filter.mp hw).2
          rcases Finset.mem_union.mp (hQ_nbr_sub q hq hw) with hwP | hwQ
          · refine Finset.mem_union_left _ ?_
            set p' := eP.symm ⟨w, hwP⟩
            have hp'eq : (eP p' : Fin 13) = w := by simp [p']
            have hcas := hQP_rem_cases j p' (hkeq ▸ hp'eq ▸ hR)
            rcases hcas with h1 | ⟨_, hji1⟩ | ⟨_, hji2⟩ | hB'
            · have hp1' : p' = pi j.succ + s j := by rw [← h1, sub_add_cancel]
              by_cases htail : ∃ c0 : Fin 7, q ∈ B c0
              · obtain ⟨c0, hc0⟩ := htail
                exact (htail_hmd_notL2 j c0 (hkeq.symm ▸ hc0) (hp1' ▸ hkeq ▸ hp'eq ▸ hR)).elim
              · simp [AllP, pA, htail, ← hp'eq, hp1']
            · exact (hj12.1 hji1).elim
            · exact (hj12.2 hji2).elim
            · have htail : ∃ c0 : Fin 7, q ∈ B c0 := ⟨p' - s j, hkeq ▸ hB'⟩
              have hceq : p' - s j = Classical.choose htail := by
                by_contra hne
                exact Finset.disjoint_left.mp (hBQ _ _ hne) (Finset.mem_inter.mpr ⟨hB', (qOrd j.succ).2⟩)
                  (Finset.mem_inter.mpr ⟨hkeq.symm ▸ Classical.choose_spec htail, (qOrd j.succ).2⟩)
              have : p' = Classical.choose htail + s j := by rw [← hceq, sub_add_cancel]
              simp [AllP, pA, htail, ← hp'eq, this]
          · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h => ?_, hwQ⟩)
            subst h; have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2; rw [Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
        set Eq := extra.filter fun X => q ∈ X
        have hpick : ∀ X ∈ Eq, ∃ w ∈ All \ Nq, w ∈ X := fun X hX => by
          have hXex := (Finset.mem_filter.mp hX).1; have hqX := (Finset.mem_filter.mp hX).2
          have h2 := (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hXex).2
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hqX, hq⟩)]; omega : 0 < ((X ∩ Q).erase q).card)
          have hwne : w ≠ q := (Finset.mem_erase.mp hw).1
          have hwXQ := Finset.mem_of_mem_erase hw
          refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwne, (Finset.mem_inter.mp hwXQ).2⟩), fun hwNq => ?_⟩,
            (Finset.mem_inter.mp hwXQ).1⟩
          exact (mem_L2_iff L hsize hlin hcov hwne.symm).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwNq).2).1 X (Finset.mem_sdiff.mp hXex).1 ⟨hqX, (Finset.mem_inter.mp hwXQ).1⟩
        let f : Finset (Fin 13) → Fin 13 := fun X => if h : X ∈ Eq then Classical.choose (hpick X h) else q
        have hinj : Eq.card ≤ (All \ Nq).card := Finset.card_le_card_of_injOn f (fun X hX => by rw [Finset.mem_coe] at hX ⊢; dsimp only [f]; rw [dif_pos hX]; exact (Classical.choose_spec (hpick X hX)).1)
          (fun X1 h1 X2 h2 heq => by
            rw [Finset.mem_coe] at h1 h2
            dsimp only [f] at heq; rw [dif_pos h1, dif_pos h2] at heq
            set w := Classical.choose (hpick X1 h1)
            have hwAll : w ∈ All := (Finset.mem_sdiff.mp (Classical.choose_spec (hpick X1 h1)).1).1
            have hwne : w ≠ q := fun h => by
              rw [h] at hwAll; rcases Finset.mem_union.mp hwAll with hP | hQ
              · exact hP_ne_Q _ (hAllP_sub hP) q hq rfl
              · exact (Finset.mem_erase.mp hQ).1 rfl
            by_contra hne
            have h2s : ({q, w} : Finset _) ⊆ X1 ∩ X2 := fun z hz => by
              simp at hz; rw [Finset.mem_inter]; rcases hz with rfl | rfl
              · exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
              · exact ⟨(Classical.choose_spec (hpick X1 h1)).2, heq ▸ (Classical.choose_spec (hpick X2 h2)).2⟩
            have hc := (Finset.card_le_card h2s).trans (hlin X1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).1
              X2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).1 hne)
            rw [Finset.card_pair hwne.symm] at hc; omega)
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNq_sub, hAll5] at hinj
        have hle5 : Nq.card ≤ 5 := (Finset.card_le_card hNq_sub).trans (by omega)
        dsimp only [dex]; change Nq.card ≤ 5 - Eq.card; omega
  -- (D) P-degree in rem06[W] and exc : Fin 13 -> Nat with sum_{p in P} exc p <= Etot!
  -- For p : Fin 7, define exc(eP p) = #{j : Fin 4 | qOrd j.succ ∈ B (p - s j)}!
  let excP (p : Fin 7) : ℕ := (Finset.univ.filter fun j : Fin 4 => (qOrd j.succ : Fin 13) ∈ B (p - s j)).card
  let exc (v : Fin 13) : ℕ := if h : v ∈ P then excP (eP.symm ⟨v, h⟩) else 0
  have hexc_sum : ∑ v ∈ P, exc v ≤ Etot := by
    have h1 : ∑ v ∈ P, exc v = ∑ p : Fin 7, excP p := by
      refine Finset.sum_bij (fun v hv => eP.symm ⟨v, hv⟩) (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => congrArg Subtype.val (eP.symm.injective h))
        (fun p _ => ⟨(eP p : Fin 13), (eP p).2, by simp⟩) (fun v hv => by simp [exc, hv])
    rw [h1]
    calc ∑ p : Fin 7, excP p
        = ∑ p : Fin 7, ∑ j : Fin 4, (if (qOrd j.succ : Fin 13) ∈ B (p - s j) then 1 else 0) :=
            Finset.sum_congr rfl fun p _ => by rw [← Finset.card_filter]
      _ = ∑ j : Fin 4, ∑ p : Fin 7, (if (qOrd j.succ : Fin 13) ∈ B (p - s j) then 1 else 0) := Finset.sum_comm
      _ = ∑ j : Fin 4, (Finset.univ.filter fun c : Fin 7 => (qOrd j.succ : Fin 13) ∈ B c).card :=
            Finset.sum_congr rfl fun j _ => by
              rw [← Finset.card_filter]
              exact Finset.card_bij (fun p _ => p - s j) (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
                (fun a _ b _ h => by rw [← sub_add_cancel a (s j), h, sub_add_cancel])
                (fun c hc => ⟨c + s j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [add_sub_cancel_right]; exact (Finset.mem_filter.mp hc).2⟩, add_sub_cancel_right c (s j)⟩)
      _ ≤ ∑ j : Fin 4, (if (qOrd j.succ : Fin 13) ∈ tailQ then 1 else 0) :=
            Finset.sum_le_sum fun j _ => by
              split_ifs with hT
              · have hle1 : (Finset.univ.filter fun c : Fin 7 => (qOrd j.succ : Fin 13) ∈ B c).card ≤ 1 :=
                  Finset.card_le_one.mpr fun c1' h1 c2' h2 => by
                    by_contra hne
                    exact Finset.disjoint_left.mp (hBQ c1' c2' hne)
                      (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (qOrd j.succ).2⟩)
                      (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h2).2, (qOrd j.succ).2⟩)
                exact hle1
              · have hemp : (Finset.univ.filter fun c : Fin 7 => (qOrd j.succ : Fin 13) ∈ B c) = ∅ :=
                  Finset.eq_empty_iff_forall_notMem.mpr fun c hc =>
                    hT (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hc).2, (qOrd j.succ).2⟩⟩)
                rw [hemp, Finset.card_empty]
      _ ≤ tailQ.card := by
            rw [← Finset.card_filter]
            exact Finset.card_le_card_of_injOn (fun j => (qOrd j.succ : Fin 13))
              (fun j hj => by rw [Finset.mem_coe] at hj ⊢; exact (Finset.mem_filter.mp hj).2)
              (fun a _ b _ h => Fin.succ_injective _ (qOrd.injective (Subtype.ext h)))
      _ = Etot := htail_card
  have hP_card_eq : ∀ p : Fin 7, (rem06.filter fun e => (eP p : Fin 13) ∈ e ∧ u ∉ e).card =
      (Finset.univ.filter fun k : Fin 5 => ({(qOrd k : Fin 13), (eP p : Fin 13)} : Finset (Fin 13)) ∈ rem06).card := fun p => by
    refine Finset.card_bij (fun e he => qOrd.symm ⟨(e.erase (eP p : Fin 13)).min' (by
        have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).2
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_filter.mp he).2.1, h2]; omega), by
      have hR := (Finset.mem_filter.mp he).1; have hp_in := (Finset.mem_filter.mp he).2.1; have hu_not := (Finset.mem_filter.mp he).2.2
      have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2
      have h1c : (e.erase (eP p : Fin 13)).card = 1 := by rw [Finset.card_erase_of_mem hp_in, h2]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1c
      have hmin : (e.erase (eP p : Fin 13)).min' ⟨w, by rw [hw]; simp⟩ = w := by simp [hw]
      rw [hmin]
      have heeq : e = {w, (eP p : Fin 13)} := by rw [← Finset.insert_erase hp_in, hw, Finset.pair_comm]
      have hwu : w ≠ u := fun h => hu_not (by rw [heeq, h]; simp)
      have hwW : w ∈ P ∪ Q := by
        by_contra hnotW
        have hcardW : (P ∪ Q).card = 12 := by rw [Finset.card_union_of_disjoint hPQ, hP7, hQ5]
        have hc := Finset.card_le_card (Finset.subset_univ (insert u (insert w (P ∪ Q))))
        have hu_notIns : u ∉ insert w (P ∪ Q) := fun h => by
          rcases Finset.mem_insert.mp h with h1 | h2; exact hwu h1.symm; exact hu_notW (hW.symm ▸ h2)
        rw [Finset.card_insert_of_notMem hu_notIns,
          Finset.card_insert_of_notMem hnotW, hcardW, Finset.card_univ, Fintype.card_fin] at hc; omega
      rcases Finset.mem_union.mp hwW with hwP | hwQ
      · exact (not_mem_L2_of_mem_P L hsize hlin hcov hBL3 hBP hwP (eP p).2 (heeq ▸ (Finset.mem_sdiff.mp hR).1)).elim
      · exact hwQ⟩) ?_ ?_ ?_
    · intro e he
      have hR := (Finset.mem_filter.mp he).1; have hp_in := (Finset.mem_filter.mp he).2.1
      have h1c : (e.erase (eP p : Fin 13)).card = 1 := by
        rw [Finset.card_erase_of_mem hp_in, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1c
      have hmin : (e.erase (eP p : Fin 13)).min' ⟨w, by rw [hw]; simp⟩ = w := by simp [hw]
      have heeq : e = {w, (eP p : Fin 13)} := by rw [← Finset.insert_erase hp_in, hw, Finset.pair_comm]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [hmin, ← heeq] using hR
    · intro e1 h1 e2 h2 heq
      have h1p := (Finset.mem_filter.mp h1).2.1; have h2p := (Finset.mem_filter.mp h2).2.1
      have h1c : (e1.erase (eP p : Fin 13)).card = 1 := by
        rw [Finset.card_erase_of_mem h1p, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).2]
      have h2c : (e2.erase (eP p : Fin 13)).card = 1 := by
        rw [Finset.card_erase_of_mem h2p, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).2]
      obtain ⟨w1, hw1⟩ := Finset.card_eq_one.mp h1c; obtain ⟨w2, hw2⟩ := Finset.card_eq_one.mp h2c
      have hval := congrArg (fun k => (qOrd k : Fin 13)) heq
      simp only [Equiv.apply_symm_apply] at hval
      have hm1 : (e1.erase (eP p : Fin 13)).min' ⟨w1, by rw [hw1]; simp⟩ = w1 := by simp [hw1]
      have hm2 : (e2.erase (eP p : Fin 13)).min' ⟨w2, by rw [hw2]; simp⟩ = w2 := by simp [hw2]
      rw [hm1, hm2] at hval; subst hval
      rw [← Finset.insert_erase h1p, hw1, ← Finset.insert_erase h2p, hw2]
    · intro k hk
      have hR := (Finset.mem_filter.mp hk).2
      refine ⟨{(qOrd k : Fin 13), (eP p : Fin 13)}, Finset.mem_filter.mpr ⟨hR, by simp, fun hu => ?_⟩, ?_⟩
      · simp at hu; rcases hu with h | h
        · exact hu_ne _ (Finset.mem_union_right _ (qOrd k).2) h
        · exact hu_ne _ (Finset.mem_union_left _ (eP p).2) h
      · have her : ({(qOrd k : Fin 13), (eP p : Fin 13)} : Finset (Fin 13)).erase (eP p : Fin 13) = {(qOrd k : Fin 13)} := by
          ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => h2.resolve_right h1, fun h => ⟨h ▸ (hP_ne_Q _ (eP p).2 _ (qOrd k).2).symm, Or.inl h⟩⟩
        apply qOrd.injective; apply Subtype.ext; simp [her]
  have hP_remW : ∀ p : Fin 7, (rem06.filter fun e => (eP p : Fin 13) ∈ e ∧ u ∉ e).card ≤
      (if p = p1 ∨ p = p2 then 2 else 1) + exc (eP p) := fun p => by
    have hexc_eq : exc (eP p) = excP p := by simp [exc]
    rw [hexc_eq, hP_card_eq p]
    -- Count k in Fin 5 with {qOrd k, eP p} in rem06!
    -- k = 0: only if p ∉ {pi j.succ + s j | j : Fin 4}!
    -- k = j.succ: by hQP_rem_cases, either p = pi j.succ + s j (UNIQUE j, MUTUALLY EXCLUSIVE with k = 0!!),
    --   OR (p = p1 ∧ j = i1) OR (p = p2 ∧ j = i2) (ONLY if p = p1 or p = p2, at most 1 since p1 != p2!),
    --   OR qOrd j.succ ∈ B (p - s j) (counted by excP p!!)!
    set S5 := Finset.univ.filter fun k : Fin 5 => ({(qOrd k : Fin 13), (eP p : Fin 13)} : Finset (Fin 13)) ∈ rem06
    set Shmd := Finset.univ.filter fun k : Fin 5 => k = 0 ∨ ∃ j : Fin 4, k = j.succ ∧ p = pi j.succ + s j
    -- Shmd ∩ S5 has card <= 1! (If 0 in S5 then no j has p = pi j.succ + s j by hQ0P_rem; if j1.succ, j2.succ in Shmd then j1 = j2 by hhmd_inj!)
    have hShmd_le1 : (S5 ∩ Shmd).card ≤ 1 := Finset.card_le_one.mpr fun k1 h1 k2 h2 => by
      have h1S := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
      have h2S := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
      have h1H := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have h2H := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
      rcases h1H with rfl | ⟨j1, rfl, hp1⟩ <;> rcases h2H with rfl | ⟨j2, rfl, hp2⟩
      · rfl
      · exact (hQ0P_rem p h1S j2 hp2).elim
      · exact (hQ0P_rem p h2S j1 hp1).elim
      · exact congrArg Fin.succ (hhmd_inj (hp1.symm.trans hp2))
    set Sp12 := if p = p1 then ({i1.succ} : Finset (Fin 5)) else if p = p2 then {i2.succ} else ∅
    have hSp12_le : Sp12.card ≤ if p = p1 ∨ p = p2 then 1 else 0 := by
      by_cases hp1 : p = p1
      · simp only [Sp12, if_pos hp1, if_pos (Or.inl hp1), Finset.card_singleton, le_refl]
      · by_cases hp2 : p = p2
        · simp only [Sp12, if_neg hp1, if_pos hp2, if_pos (Or.inr hp2), Finset.card_singleton, le_refl]
        · simp only [Sp12, if_neg hp1, if_neg hp2, if_neg (not_or.mpr ⟨hp1, hp2⟩), Finset.card_empty, le_refl]
    set Sexc := (Finset.univ.filter fun j : Fin 4 => (qOrd j.succ : Fin 13) ∈ B (p - s j)).image Fin.succ
    have hSexc_eq : Sexc.card = excP p := Finset.card_image_of_injective _ (Fin.succ_injective _)
    have hcov5 : S5 ⊆ (S5 ∩ Shmd) ∪ (Sp12 ∪ Sexc) := fun k hk => by
      have hkR := (Finset.mem_filter.mp hk).2
      cases k using Fin.cases with
      | zero => exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩)
      | succ j =>
        rcases hQP_rem_cases j p hkR with h1 | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | hB'
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨j, rfl, by rw [← h1, sub_add_cancel]⟩⟩⟩)
        · have hp1' : p = p1 := by dsimp only [p1]; rw [← h1, sub_add_cancel]
          exact Finset.mem_union_right _ (Finset.mem_union_left _ (by dsimp only [Sp12]; rw [if_pos hp1']; simp))
        · have hp2' : p = p2 := by dsimp only [p2]; rw [← h1, sub_add_cancel]
          exact Finset.mem_union_right _ (Finset.mem_union_left _ (by dsimp only [Sp12]; rw [if_neg (hp2' ▸ hp12_raw.symm), if_pos hp2']; simp))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'⟩, rfl⟩))
    have hc := (Finset.card_le_card hcov5).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    split_ifs at hSp12_le ⊢ <;> omega
  -- (E) Total P-degree in rem06: <= 2 + Etot!
  have hrd06_P : ∀ v ∈ P, (rem06.filter fun e => v ∈ e).card ≤ 2 + Etot := fun v hvP => by
    let p := eP.symm ⟨v, hvP⟩
    have hpeq : (eP p : Fin 13) = v := by simp [p]
    have hsplit : (rem06.filter fun e => v ∈ e).card =
        (rem06.filter fun e => v ∈ e ∧ u ∈ e).card + (rem06.filter fun e => v ∈ e ∧ u ∉ e).card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := rem06.filter fun e => v ∈ e) (p := fun e => u ∈ e)
      rw [Finset.filter_filter, Finset.filter_filter] at h1; exact h1.symm
    have hexc_le : exc v ≤ Etot := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hvP).trans hexc_sum
    have hWbound := hP_remW p; rw [hpeq] at hWbound
    by_cases hp12 : p = p1 ∨ p = p2
    · -- {u, v} is in used06, so 0 edges with u ∈ e!
      have h0 : (rem06.filter fun e => v ∈ e ∧ u ∈ e).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro e he
        obtain ⟨hR, hv_in, hu_in⟩ := Finset.mem_filter.mp he
        have he2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2
        have huv : u ≠ v := hu_ne v (Finset.mem_union_left _ hvP)
        have heeq : e = {u, v} := (Finset.eq_of_subset_of_card_le (fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hu_in; exact hv_in)
          (by rw [Finset.card_pair huv, he2])).symm
        rw [heeq] at hR
        rcases hp12 with hp1 | hp2
        · exact (Finset.mem_sdiff.mp hR).2 (hpeq ▸ hp1.symm ▸ hu_p1_used)
        · exact (Finset.mem_sdiff.mp hR).2 (hpeq ▸ hp2.symm ▸ hu_p2_used)
      rw [if_pos hp12] at hWbound; omega
    · -- At most 1 edge with u ∈ e (namely {u, v})!
      have h1 : (rem06.filter fun e => v ∈ e ∧ u ∈ e).card ≤ 1 := by
        have hsub : (rem06.filter fun e => v ∈ e ∧ u ∈ e) ⊆ {{u, v}} := fun e he => by
          obtain ⟨hR, hv_in, hu_in⟩ := Finset.mem_filter.mp he
          have he2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2
          have huv : u ≠ v := hu_ne v (Finset.mem_union_left _ hvP)
          rw [Finset.mem_singleton]
          exact (Finset.eq_of_subset_of_card_le (fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hu_in; exact hv_in)
            (by rw [Finset.card_pair huv, he2])).symm
        exact (Finset.card_le_card hsub).trans (by simp)
      rw [if_neg hp12] at hWbound; omega
  try clear hEtot_le3
  try clear hu_L2
  try clear htail_sub
  try clear htail_card
  try clear houtQ_card
  try clear houtQ_ne
  try clear hq0Q
  try clear hq0_notT
  try clear hcost_ex_ge2
  try clear hdex0_le2
  try clear hQrem4
  try clear hpart_Qr
  try clear hdj_tr
  try clear hl4_nod
  try clear hl4_len
  try clear hl4_mem
  try clear hqFun_inj
  try clear hqOrd_succ
  try clear htail_in_123
  try clear hcolOf_eq
  try clear hcols0
  try clear htv
  try clear hc12
  try clear hc1_ne_cols
  try clear hc2_ne_cols
  try clear hpi_inj
  try clear hpi_ne
  try clear hs_inj
  try clear hs_notF
  try clear hhmd_inF
  try clear hBc1_empty
  try clear hBc2_empty
  try clear hex_pair
  try clear hshift_notBc
  try clear hu_notBc
  try clear hpair_disj
  try clear hM_match
  try clear hpair_eq
  try clear hM_disj_col
  try clear hq_not_Bpi
  try clear hrem_card_eq_nbrs
  try clear hQ_nbr_sub
  try clear htail_hmd_notL2
  constructor
  · exact hu_Q_used
  constructor
  · exact hu_p1_used
  constructor
  · exact hu_p2_used
  constructor
  · exact hu_otherP_rem
  constructor
  · exact hmiss1
  constructor
  · exact hmiss2
  constructor
  · exact fun X hX hm => hqOrd0.symm ▸ h_avoid_i12 X hX (hqOrd0 ▸ hm)
  constructor
  · exact hrd06_Q
  constructor
  · exact hrd06_P
  constructor
  · exact ⟨exc, hexc_sum, hP_remW⟩
  constructor
  · exact hRP06
  constructor
  · exact hRQ06
  try clear hu_Q_used
  try clear hu_p1_used
  try clear hu_p2_used
  try clear hu_otherP_rem
  try clear hmiss1
  try clear hmiss2
  try clear h_avoid_i12
  try clear hrd06_Q
  try clear hrd06_P
  try clear hexc_sum
  try clear hP_remW
  try clear hRP06
  try clear hRQ06
  try clear exc
  try clear excP
  have hrem06_qq : ∀ (a b : Fin 5), a.1 < b.1 →
      ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) ≠ {(qOrd 0 : Fin 13), (qOrd i1.succ : Fin 13)} →
      ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) ≠ {(qOrd 0 : Fin 13), (qOrd i2.succ : Fin 13)} →
      ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) ∈ L2s →
      ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) ∈ rem06 := fun a b _ hne1 hne2 hL2 => by
    refine Finset.mem_sdiff.mpr ⟨hL2, fun hused => ?_⟩
    obtain ⟨c, _, hcN⟩ := Finset.mem_biUnion.mp hused
    have hcM : ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) ∈ Mtmpl c := (Finset.mem_filter.mp hcN).1
    have hnot_u : ∀ w : Fin 13, ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) ≠ {u, w} := fun w heq => by
      have hm : u ∈ ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) := heq.symm ▸ Finset.mem_insert_self u {w}
      rcases Finset.mem_insert.mp hm with h | h
      · exact hu_ne _ (Finset.mem_union_right _ (qOrd a).2) h
      · exact hu_ne _ (Finset.mem_union_right _ (qOrd b).2) (Finset.mem_singleton.mp h)
    have hnot_P : ∀ (w : Fin 13) (p : Fin 7), ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) ≠ {w, (eP p : Fin 13)} := fun w p heq => by
      have hm : (eP p : Fin 13) ∈ ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) :=
        heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hm with h | h
      · exact hP_ne_Q _ (eP p).2 _ (qOrd a).2 h
      · exact hP_ne_Q _ (eP p).2 _ (qOrd b).2 (Finset.mem_singleton.mp h)
    rcases hcover7 c with hc | hc | hc | ⟨k, hc⟩
    · rw [hc, hM_c1] at hcM
      rcases Finset.mem_insert.mp hcM with h | hcM
      · exact hnot_u _ h
      · rcases Finset.mem_insert.mp hcM with h | hcM
        · exact hne1 h
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hcM; exact hnot_P _ _ hi.symm
    · rw [hc, hM_c2] at hcM
      rcases Finset.mem_insert.mp hcM with h | hcM
      · exact hnot_u _ h
      · rcases Finset.mem_insert.mp hcM with h | hcM
        · exact hne2 h
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hcM; exact hnot_P _ _ hi.symm
    · rw [hc, hM_pi0] at hcM
      rcases Finset.mem_insert.mp hcM with h | hcM
      · exact hnot_u _ h
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hcM; exact hnot_P _ _ hi.symm
    · rw [hc, hM_pik k] at hcM
      rcases Finset.mem_insert.mp hcM with h | hcM
      · exact hnot_u _ h
      · rcases Finset.mem_insert.mp hcM with h | hcM
        · exact hnot_P _ _ h
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hcM; exact hnot_P _ _ hi.symm
  try clear hsize
  try clear hlin
  try clear hcov
  try clear hu_notW
  try clear hW
  try clear hPQ
  try clear hP7
  try clear hQ5
  try clear hBL3
  try clear hBP
  try clear hBQ
  try clear hcost
  try clear hq0_out
  try clear hab0
  try clear h_avoid_ab
  try clear a0
  try clear b0
  try clear hcover7
  try clear hM_c1
  try clear hM_c2
  try clear hM_pi0
  try clear hM_pik
  try clear hu_ne
  try clear hP_ne_Q
  have hdex0_min : ∀ q ∈ Q, (∀ c : Fin 7, q ∉ B c) →
      (extra.filter fun X => (qOrd 0 : Fin 13) ∈ X).card ≤ (extra.filter fun X => q ∈ X).card := fun q hq hnotB => by
    rw [hqOrd0]
    exact hq0_min q (Finset.mem_sdiff.mpr ⟨hq, fun hT => by
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hT
      exact hnotB c (Finset.mem_inter.mp hc).1⟩)
  have hBQ0_of : Etot = 0 → ∀ c : Fin 7, B c ∩ Q = ∅ := fun hEt0 c => Finset.card_eq_zero.mp (by
    have hle : (B c ∩ Q).card ≤ Etot :=
      Finset.single_le_sum (f := fun c' : Fin 7 => (B c' ∩ Q).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    omega)
  have hEt0_all := fun hEt0 =>
    fano_N06_Et0_props u P Q eP B qOrd pi s c1 c2 i1 i2 hi12 hp12_raw rem06
      hQP_rem_cases hQ0P_rem hhmd_inj
      (fun p => by convert hP_card_eq p using 2)
      (hBQ0_of hEt0)
  constructor
  · intro q hq hnotB
    have hfeq : ∀ v : Fin 13, ((L3s \ Finset.univ.image B).filter fun X => v ∈ X) = (extra.filter fun X => v ∈ X) := fun v => by
      ext X; simp only [extra, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
    rw [hfeq, hfeq]; exact hdex0_min q hq hnotB
  constructor
  · intro hEt0 j hj1 hj2
    have h1 := (hEt0_all hEt0).1 j hj1 hj2
    convert h1 using 2
  constructor
  · intro hEt0
    obtain ⟨_, h1, h2, h3, h4⟩ := hEt0_all hEt0
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h' := h1 h; convert h' using 2
    · have h' := h2 h; convert h' using 2
    · exact h3 (by convert h using 2)
    · exact h4 (by convert h using 2)
  · exact hrem06_qq


-- ============================================================================
-- SECTION A: SHARED BRIDGES FOR P13.H3.R1.H2.R1.H2
-- ============================================================================

lemma card_sdiff_filter_eq (L : Finset (Finset (Fin 13))) (U : Finset (Finset (Fin 13))) (v : Fin 13) :
    ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ U).card =
    (((L.filter fun e => e.card = 2) \ U).filter fun e => v ∈ e).card := by
  congr 1; ext e; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto

-- Reindex qOrd : Fin 5 ≃ Q so that 0 ↦ qOrd 0, 1 ↦ qOrd i1.succ, 2 ↦ qOrd i2.succ!
lemma exists_reindexed_qOrd {Q : Finset (Fin 13)} (qOrd : Fin 5 ≃ Q) (i1 i2 : Fin 4) (h12 : i1 ≠ i2) :
    ∃ qOrd' : Fin 5 ≃ Q,
      qOrd' 0 = qOrd 0 ∧ qOrd' 1 = qOrd i1.succ ∧ qOrd' 2 = qOrd i2.succ := by
  let rest := (Finset.univ.erase i1).erase i2
  have hcard : rest.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  obtain ⟨i3, i4, h34, hrest_eq⟩ := Finset.card_eq_two.mp hcard
  have hi3_m : i3 ∈ rest := hrest_eq.symm ▸ (by simp : i3 ∈ ({i3, i4} : Finset (Fin 4)))
  have hi4_m : i4 ∈ rest := hrest_eq.symm ▸ (by simp : i4 ∈ ({i3, i4} : Finset (Fin 4)))
  have h32 : i3 ≠ i2 := (Finset.mem_erase.mp hi3_m).1
  have h31 : i3 ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi3_m).2).1
  have h42 : i4 ≠ i2 := (Finset.mem_erase.mp hi4_m).1
  have h41 : i4 ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi4_m).2).1
  let f : Fin 5 → Fin 5 := fun k =>
    if k = 0 then 0 else if k = 1 then i1.succ else if k = 2 then i2.succ else if k = 3 then i3.succ else i4.succ
  have hfinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b
    all_goals try rfl
    all_goals dsimp only [f] at hab
    all_goals first
      | exact (Fin.succ_ne_zero _ hab.symm).elim
      | exact (Fin.succ_ne_zero _ hab).elim
      | exact (h12 (Fin.succ_injective _ hab)).elim
      | exact (h12 (Fin.succ_injective _ hab.symm)).elim
      | exact (h31 (Fin.succ_injective _ hab)).elim
      | exact (h31 (Fin.succ_injective _ hab.symm)).elim
      | exact (h41 (Fin.succ_injective _ hab)).elim
      | exact (h41 (Fin.succ_injective _ hab.symm)).elim
      | exact (h32 (Fin.succ_injective _ hab)).elim
      | exact (h32 (Fin.succ_injective _ hab.symm)).elim
      | exact (h42 (Fin.succ_injective _ hab)).elim
      | exact (h42 (Fin.succ_injective _ hab.symm)).elim
      | exact (h34 (Fin.succ_injective _ hab)).elim
      | exact (h34 (Fin.succ_injective _ hab.symm)).elim
  let perm : Fin 5 ≃ Fin 5 := Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩
  refine ⟨perm.trans qOrd, ?_, ?_, ?_⟩
  · change qOrd (f 0) = qOrd 0; simp [f]
  · change qOrd (f 1) = qOrd i1.succ; simp [f]
  · change qOrd (f 2) = qOrd i2.succ; simp [f]

lemma exists_greedy_pu_fin3 (availP : Finset (Fin 7)) (hA5 : availP.card = 5)
    (F : Fin 3 → Finset (Fin 7)) (hF0 : (F 0).card ≤ 2) (hF1 : (F 1).card ≤ 2) (hF2 : (F 2).card ≤ 3) :
    ∃ pu : Fin 3 → Fin 7, Function.Injective pu ∧ (∀ j : Fin 3, pu j ∈ availP ∧ pu j ∉ F j) := by
  have hc2 : 2 ≤ (availP \ F 2).card := by
    have := Finset.card_sdiff_add_card_inter availP (F 2)
    have hi := Finset.card_le_card (Finset.inter_subset_right (s₁ := availP) (s₂ := F 2))
    omega
  obtain ⟨p2, hp2⟩ := Finset.card_pos.mp (by omega : 0 < (availP \ F 2).card)
  have hc0 : 2 ≤ ((availP \ F 0).erase p2).card := by
    have := Finset.card_sdiff_add_card_inter availP (F 0)
    have hi := Finset.card_le_card (Finset.inter_subset_right (s₁ := availP) (s₂ := F 0))
    have he := Finset.card_erase_le (s := availP \ F 0) (a := p2)
    by_cases hm : p2 ∈ availP \ F 0
    · rw [Finset.card_erase_of_mem hm]; omega
    · rw [Finset.erase_eq_of_notMem hm]; omega
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < ((availP \ F 0).erase p2).card)
  have hp02 : p0 ≠ p2 := (Finset.mem_erase.mp hp0).1
  have hc1 : 1 ≤ (((availP \ F 1).erase p2).erase p0).card := by
    have := Finset.card_sdiff_add_card_inter availP (F 1)
    have hi := Finset.card_le_card (Finset.inter_subset_right (s₁ := availP) (s₂ := F 1))
    have h1 : (availP \ F 1).card - 1 ≤ ((availP \ F 1).erase p2).card := by
      by_cases hm : p2 ∈ availP \ F 1
      · rw [Finset.card_erase_of_mem hm]
      · rw [Finset.erase_eq_of_notMem hm]; omega
    have h2 : ((availP \ F 1).erase p2).card - 1 ≤ (((availP \ F 1).erase p2).erase p0).card := by
      by_cases hm : p0 ∈ (availP \ F 1).erase p2
      · rw [Finset.card_erase_of_mem hm]
      · rw [Finset.erase_eq_of_notMem hm]; omega
    omega
  obtain ⟨p1, hp1⟩ := Finset.card_pos.mp (by omega : 0 < (((availP \ F 1).erase p2).erase p0).card)
  have hp10 : p1 ≠ p0 := (Finset.mem_erase.mp hp1).1
  have hp12 : p1 ≠ p2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp1)).1
  let pu : Fin 3 → Fin 7 := fun j => if j = 0 then p0 else if j = 1 then p1 else p2
  refine ⟨pu, fun a b hab => ?_, fun j => ?_⟩
  · fin_cases a <;> fin_cases b <;> dsimp only [pu] at hab <;> first | rfl | exact (hp10 hab.symm).elim | exact (hp10 hab).elim | exact (hp02 hab).elim | exact (hp02 hab.symm).elim | exact (hp12 hab).elim | exact (hp12 hab.symm).elim
  · fin_cases j
    · exact Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hp0)
    · exact Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp1))
    · exact Finset.mem_sdiff.mp hp2

-- Greedy pu for Fin 3 with one pre-assigned (j0, pReq) and remaining two colors having |F j| <= 2!
lemma exists_greedy_pu_fin3_with_req (availP : Finset (Fin 7)) (hA5 : availP.card = 5)
    (F : Fin 3 → Finset (Fin 7)) (hF : ∀ j : Fin 3, (F j).card ≤ 2)
    (j0 : Fin 3) (pReq : Fin 7) (hpA : pReq ∈ availP) (hpF : pReq ∉ F j0) :
    ∃ pu : Fin 3 → Fin 7, Function.Injective pu ∧ pu j0 = pReq ∧ (∀ j : Fin 3, pu j ∈ availP ∧ pu j ∉ F j) := by
  have hcard2 : (Finset.univ.erase j0).card = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  obtain ⟨j1, j2, h12, hjeq⟩ := Finset.card_eq_two.mp hcard2
  have hj1m : j1 ∈ Finset.univ.erase j0 := by rw [hjeq]; simp
  have hj2m : j2 ∈ Finset.univ.erase j0 := by rw [hjeq]; simp
  have hj10 : j1 ≠ j0 := (Finset.mem_erase.mp hj1m).1
  have hj20 : j2 ≠ j0 := (Finset.mem_erase.mp hj2m).1
  have hc1 : 2 ≤ ((availP \ F j1).erase pReq).card := by
    have := Finset.card_sdiff_add_card_inter availP (F j1)
    have hi := Finset.card_le_card (Finset.inter_subset_right (s₁ := availP) (s₂ := F j1))
    have hF1 := hF j1
    by_cases hm : pReq ∈ availP \ F j1
    · rw [Finset.card_erase_of_mem hm]; omega
    · rw [Finset.erase_eq_of_notMem hm]; omega
  obtain ⟨p1, hp1⟩ := Finset.card_pos.mp (by omega : 0 < ((availP \ F j1).erase pReq).card)
  have hp1r : p1 ≠ pReq := (Finset.mem_erase.mp hp1).1
  have hc2 : 1 ≤ (((availP \ F j2).erase pReq).erase p1).card := by
    have := Finset.card_sdiff_add_card_inter availP (F j2)
    have hi := Finset.card_le_card (Finset.inter_subset_right (s₁ := availP) (s₂ := F j2))
    have hF2 := hF j2
    have h1 : (availP \ F j2).card - 1 ≤ ((availP \ F j2).erase pReq).card := by
      by_cases hm : pReq ∈ availP \ F j2
      · rw [Finset.card_erase_of_mem hm]
      · rw [Finset.erase_eq_of_notMem hm]; omega
    have h2 : ((availP \ F j2).erase pReq).card - 1 ≤ (((availP \ F j2).erase pReq).erase p1).card := by
      by_cases hm : p1 ∈ (availP \ F j2).erase pReq
      · rw [Finset.card_erase_of_mem hm]
      · rw [Finset.erase_eq_of_notMem hm]; omega
    omega
  obtain ⟨p2, hp2⟩ := Finset.card_pos.mp (by omega : 0 < (((availP \ F j2).erase pReq).erase p1).card)
  have hp21 : p2 ≠ p1 := (Finset.mem_erase.mp hp2).1
  have hp2r : p2 ≠ pReq := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp2)).1
  have hall3 : ∀ j : Fin 3, j = j0 ∨ j = j1 ∨ j = j2 := fun j => by
    by_cases h0 : j = j0
    · exact Or.inl h0
    · have : j ∈ ({j1, j2} : Finset (Fin 3)) := hjeq ▸ Finset.mem_erase.mpr ⟨h0, Finset.mem_univ _⟩
      simp at this; exact Or.inr this
  let pu : Fin 3 → Fin 7 := fun j => if j = j0 then pReq else if j = j1 then p1 else p2
  refine ⟨pu, fun a b hab => ?_, by simp [pu], fun j => ?_⟩
  · rcases hall3 a with rfl | rfl | rfl <;> rcases hall3 b with rfl | rfl | rfl <;>
      simp [pu, hj10, hj20, h12.symm] at hab <;>
      first | rfl | exact (hp1r hab.symm).elim | exact (hp1r hab).elim | exact (hp2r hab.symm).elim | exact (hp2r hab).elim | exact (hp21 hab.symm).elim | exact (hp21 hab).elim
  · rcases hall3 j with rfl | rfl | rfl
    · simp [pu, hpA, hpF]
    · simp only [pu, hj10, ↓reduceIte]; exact Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hp1)
    · simp only [pu, hj20, h12.symm, ↓reduceIte]; exact Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp2))

-- Greedy pu for Fin 4: availP.card = 5, every |F j| <= 2, and at least one j_low has |F j_low| <= 1!
-- Order: the 3 other colors first (each >= 3, 2, 1 choices), then j_low last (5 - 1 - 3 = 1 choice)!
lemma exists_greedy_pu_fin4 (availP : Finset (Fin 7)) (hA5 : availP.card = 5)
    (F : Fin 4 → Finset (Fin 7)) (hF2 : ∀ j : Fin 4, (F j).card ≤ 2)
    (j_low : Fin 4) (hFlow : (F j_low).card ≤ 1) :
    ∃ pu : Fin 4 → Fin 7, Function.Injective pu ∧ (∀ j : Fin 4, pu j ∈ availP ∧ pu j ∉ F j) := by
  have hcard3 : (Finset.univ.erase j_low).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  obtain ⟨j0, hj0m, hcard2⟩ : ∃ j0 ∈ Finset.univ.erase j_low, ((Finset.univ.erase j_low).erase j0).card = 2 := by
    obtain ⟨j0, hj0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase j_low).card)
    exact ⟨j0, hj0, by rw [Finset.card_erase_of_mem hj0, hcard3]⟩
  obtain ⟨j1, j2, h12, hj12_eq⟩ := Finset.card_eq_two.mp hcard2
  have hj0l : j0 ≠ j_low := (Finset.mem_erase.mp hj0m).1
  have hj1m : j1 ∈ (Finset.univ.erase j_low).erase j0 := by rw [hj12_eq]; simp
  have hj2m : j2 ∈ (Finset.univ.erase j_low).erase j0 := by rw [hj12_eq]; simp
  have hj10 : j1 ≠ j0 := (Finset.mem_erase.mp hj1m).1
  have hj1l : j1 ≠ j_low := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj1m)).1
  have hj20 : j2 ≠ j0 := (Finset.mem_erase.mp hj2m).1
  have hj2l : j2 ≠ j_low := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj2m)).1
  have hall4 : ∀ j : Fin 4, j = j0 ∨ j = j1 ∨ j = j2 ∨ j = j_low := fun j => by
    by_cases hl : j = j_low
    · exact Or.inr (Or.inr (Or.inr hl))
    · by_cases h0 : j = j0
      · exact Or.inl h0
      · have : j ∈ ({j1, j2} : Finset (Fin 4)) := hj12_eq ▸ Finset.mem_erase.mpr ⟨h0, Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩⟩
        simp at this; rcases this with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))
  have hsub_ge : ∀ (S T : Finset (Fin 7)), S.card - T.card ≤ (S \ T).card := fun S T => by
    have := Finset.card_sdiff_add_card_inter S T
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := T))
    omega
  have hc0 : 3 ≤ (availP \ F j0).card := by have := hsub_ge availP (F j0); have := hF2 j0; omega
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < (availP \ F j0).card)
  have hc1 : 2 ≤ (availP \ (F j1 ∪ {p0})).card := by
    have := hsub_ge availP (F j1 ∪ {p0})
    have hu : (F j1 ∪ {p0}).card ≤ (F j1).card + 1 := (Finset.card_union_le (F j1) {p0}).trans (by simp)
    have := hF2 j1; omega
  obtain ⟨p1, hp1⟩ := Finset.card_pos.mp (by omega : 0 < (availP \ (F j1 ∪ {p0})).card)
  have hc2 : 1 ≤ (availP \ (F j2 ∪ {p0, p1})).card := by
    have := hsub_ge availP (F j2 ∪ {p0, p1})
    have hu := Finset.card_union_le (F j2) {p0, p1}
    have hu2 : ({p0, p1} : Finset (Fin 7)).card ≤ 2 := (Finset.card_insert_le p0 {p1}).trans (by simp)
    have := hF2 j2; omega
  obtain ⟨p2, hp2⟩ := Finset.card_pos.mp (by omega : 0 < (availP \ (F j2 ∪ {p0, p1})).card)
  have hcl : 1 ≤ (availP \ (F j_low ∪ {p0, p1, p2})).card := by
    have := hsub_ge availP (F j_low ∪ {p0, p1, p2})
    have hu := Finset.card_union_le (F j_low) {p0, p1, p2}
    have hu3 : ({p0, p1, p2} : Finset (Fin 7)).card ≤ 3 :=
      (Finset.card_insert_le p0 _).trans (Nat.add_le_add_right ((Finset.card_insert_le p1 _).trans (by simp)) 1)
    omega
  obtain ⟨pl, hpl⟩ := Finset.card_pos.mp (by omega : 0 < (availP \ (F j_low ∪ {p0, p1, p2})).card)
  have hp10 : p1 ≠ p0 := fun h => (Finset.mem_sdiff.mp hp1).2 (Finset.mem_union_right _ (by simp [h]))
  have hp20 : p2 ≠ p0 := fun h => (Finset.mem_sdiff.mp hp2).2 (Finset.mem_union_right _ (by simp [h]))
  have hp21 : p2 ≠ p1 := fun h => (Finset.mem_sdiff.mp hp2).2 (Finset.mem_union_right _ (by simp [h]))
  have hpl0 : pl ≠ p0 := fun h => (Finset.mem_sdiff.mp hpl).2 (Finset.mem_union_right _ (by simp [h]))
  have hpl1 : pl ≠ p1 := fun h => (Finset.mem_sdiff.mp hpl).2 (Finset.mem_union_right _ (by simp [h]))
  have hpl2 : pl ≠ p2 := fun h => (Finset.mem_sdiff.mp hpl).2 (Finset.mem_union_right _ (by simp [h]))
  let pu : Fin 4 → Fin 7 := fun j => if j = j0 then p0 else if j = j1 then p1 else if j = j2 then p2 else pl
  refine ⟨pu, fun a b hab => ?_, fun j => ?_⟩
  · rcases hall4 a with rfl | rfl | rfl | rfl <;> rcases hall4 b with rfl | rfl | rfl | rfl <;>
      simp [pu, hj10, hj20, h12.symm, hj0l.symm, hj1l.symm, hj2l.symm] at hab <;>
      first | rfl | exact (hp10 hab.symm).elim | exact (hp10 hab).elim | exact (hp20 hab.symm).elim | exact (hp20 hab).elim
            | exact (hp21 hab.symm).elim | exact (hp21 hab).elim | exact (hpl0 hab.symm).elim | exact (hpl0 hab).elim
            | exact (hpl1 hab.symm).elim | exact (hpl1 hab).elim | exact (hpl2 hab.symm).elim | exact (hpl2 hab).elim
  · rcases hall4 j with rfl | rfl | rfl | rfl
    · simp only [pu, ↓reduceIte]; exact Finset.mem_sdiff.mp hp0
    · simp only [pu, hj10, ↓reduceIte]
      exact ⟨(Finset.mem_sdiff.mp hp1).1, fun h => (Finset.mem_sdiff.mp hp1).2 (Finset.mem_union_left _ h)⟩
    · simp only [pu, hj20, h12.symm, ↓reduceIte]
      exact ⟨(Finset.mem_sdiff.mp hp2).1, fun h => (Finset.mem_sdiff.mp hp2).2 (Finset.mem_union_left _ h)⟩
    · simp only [pu, hj0l.symm, hj1l.symm, hj2l.symm, ↓reduceIte]
      exact ⟨(Finset.mem_sdiff.mp hpl).1, fun h => (Finset.mem_sdiff.mp hpl).2 (Finset.mem_union_left _ h)⟩

-- Unified bridge into E19H4Core.color_of_match_absorb_fournier for k = 7 + r, D = 6 - r (r in {3, 4})!
set_option maxHeartbeats 1600000 in
theorem color_of_fano_extra (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (_hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (u : Fin 13) (P Q : Finset (Fin 13)) (eP : Fin 7 ≃ P) (B : Fin 7 → Finset (Fin 13))
    (hu_notW : u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (_hW : (L.filter fun b => 3 ≤ b.card).biUnion id = P ∪ Q)
    (hBL3 : ∀ c : Fin 7, B c ∈ L.filter fun b => 3 ≤ b.card)
    (hBinj : Function.Injective B)
    (r : ℕ) (hr : r ≤ 4)
    (cex : ↑((L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B) → Fin r)
    (hcex : ∀ A B', A ≠ B' → (A.1 ∩ B'.1).Nonempty → cex A ≠ cex B')
    (N06 : Fin 7 → Finset (Finset (Fin 13)))
    (_hN06_sub : ∀ c : Fin 7, N06 c ⊆ L.filter fun e => e.card = 2)
    (hN06_B : ∀ c : Fin 7, ∀ e ∈ N06 c, Disjoint e (B c))
    (hN06_m : ∀ c : Fin 7, ∀ e₁ ∈ N06 c, ∀ e₂ ∈ N06 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (_hN06_dj : ∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → Disjoint (N06 c₁) (N06 c₂))
    (pu : Fin r → Fin 7) (_hpu_inj : Function.Injective pu)
    (hpu_rem : ∀ j : Fin r, ({u, (eP (pu j) : Fin 13)} : Finset (Fin 13)) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06)
    (hpu_ex : ∀ (j : Fin r) (X : ↑((L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B)), cex X = j → (eP (pu j) : Fin 13) ∉ X.1)
    (M : Fin r → Finset (Finset (Fin 13)))
    (_hM_sub : ∀ j : Fin r, M j ⊆ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06)
    (hM_nou : ∀ j : Fin r, ∀ e ∈ M j, u ∉ e)
    (hM_nopu : ∀ j : Fin r, ∀ e ∈ M j, (eP (pu j) : Fin 13) ∉ e)
    (hM_ex : ∀ (j : Fin r) (X : ↑((L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B)), cex X = j → ∀ e ∈ M j, Disjoint e X.1)
    (hM_m : ∀ j : Fin r, ∀ e₁ ∈ M j, ∀ e₂ ∈ M j, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (_hM_dj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (M j₁) (M j₂))
    (hrd : let U := Finset.univ.biUnion N06 ∪ Finset.univ.biUnion (fun j : Fin r => insert ({u, (eP (pu j) : Fin 13)} : Finset (Fin 13)) (M j))
      let rem := (L.filter fun e => e.card = 2) \ U
      (∀ v : Fin 13, (rem.filter fun e => v ∈ e).card ≤ 6 - r) ∧
      (∀ S : Finset (Fin 13), S.Nonempty →
        (∀ v ∈ S, (rem.filter fun e => v ∈ e).card = 6 - r) →
        ∃ v ∈ S, (rem.filter fun e => v ∈ e ∧ e ⊆ S).card ≤ 1)) :
    ∃ col : L → Fin 13, ∀ A B' : L, A ≠ B' → (A.val ∩ B'.val).Nonempty → col A ≠ col B' := by
  classical
  let L3s := L.filter fun b => 3 ≤ b.card
  let extra := L3s \ Finset.univ.image B
  let k := 7 + r
  have hk13 : k ≤ 13 := by omega
  let c3 : ↑L3s → Fin k := fun A =>
    if h : ∃ c : Fin 7, B c = A.1 then ⟨(Classical.choose h).1, by omega⟩
    else ⟨7 + (cex ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, fun hm => by
      obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hm; exact h ⟨c, hc⟩⟩⟩).1, by omega⟩
  have hc3_B : ∀ c : Fin 7, c3 ⟨B c, hBL3 c⟩ = ⟨c.1, by omega⟩ := fun c => by
    dsimp only [c3]; rw [dif_pos ⟨c, rfl⟩]
    have := hBinj (Classical.choose_spec (⟨c, rfl⟩ : ∃ c', B c' = B c))
    exact Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) this)
  have hc3_ex : ∀ A : ↑extra, c3 ⟨A.1, (Finset.mem_sdiff.mp A.2).1⟩ = ⟨7 + (cex A).1, by omega⟩ := fun A => by
    dsimp only [c3]
    have hnot : ¬ ∃ c : Fin 7, B c = A.1 := fun ⟨c, hc⟩ =>
      (Finset.mem_sdiff.mp A.2).2 (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hc⟩)
    rw [dif_neg hnot]
  have hc3_prop : ∀ A B' : ↑L3s, A ≠ B' → (A.1 ∩ B'.1).Nonempty → c3 A ≠ c3 B' := fun A B' hne hneI => by
    by_cases hA : ∃ c : Fin 7, B c = A.1 <;> by_cases hB' : ∃ c : Fin 7, B c = B'.1
    · obtain ⟨ca, hca⟩ := hA; obtain ⟨cb, hcb⟩ := hB'
      have hAeq : A = ⟨B ca, hBL3 ca⟩ := Subtype.ext hca.symm
      have hBeq : B' = ⟨B cb, hBL3 cb⟩ := Subtype.ext hcb.symm
      rw [hAeq, hBeq, hc3_B, hc3_B]; intro h
      exact hne (hAeq.trans (by rw [Fin.ext (Fin.mk.inj h)]; exact hBeq.symm))
    · obtain ⟨ca, hca⟩ := hA
      have hAeq : A = ⟨B ca, hBL3 ca⟩ := Subtype.ext hca.symm
      have hBex : B'.1 ∈ extra := Finset.mem_sdiff.mpr ⟨B'.2, fun hm => by obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hm; exact hB' ⟨c, hc⟩⟩
      rw [hAeq, hc3_B, show B' = ⟨B'.1, (Finset.mem_sdiff.mp hBex).1⟩ from rfl, hc3_ex ⟨B'.1, hBex⟩]
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · obtain ⟨cb, hcb⟩ := hB'
      have hBeq : B' = ⟨B cb, hBL3 cb⟩ := Subtype.ext hcb.symm
      have hAex : A.1 ∈ extra := Finset.mem_sdiff.mpr ⟨A.2, fun hm => by obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hm; exact hA ⟨c, hc⟩⟩
      rw [hBeq, hc3_B, show A = ⟨A.1, (Finset.mem_sdiff.mp hAex).1⟩ from rfl, hc3_ex ⟨A.1, hAex⟩]
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · have hAex : A.1 ∈ extra := Finset.mem_sdiff.mpr ⟨A.2, fun hm => by obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hm; exact hA ⟨c, hc⟩⟩
      have hBex : B'.1 ∈ extra := Finset.mem_sdiff.mpr ⟨B'.2, fun hm => by obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hm; exact hB' ⟨c, hc⟩⟩
      rw [show A = ⟨A.1, (Finset.mem_sdiff.mp hAex).1⟩ from rfl, show B' = ⟨B'.1, (Finset.mem_sdiff.mp hBex).1⟩ from rfl,
        hc3_ex ⟨A.1, hAex⟩, hc3_ex ⟨B'.1, hBex⟩]
      intro h; have hveq : (cex ⟨A.1, hAex⟩).1 = (cex ⟨B'.1, hBex⟩).1 := by have := congrArg Fin.val h; dsimp only at this; omega
      exact hcex ⟨A.1, hAex⟩ ⟨B'.1, hBex⟩ (fun heq => hne (Subtype.ext (congrArg (Subtype.val : ↑extra → Finset (Fin 13)) heq))) hneI (Fin.ext hveq)
  let Nfull : Fin k → Finset (Finset (Fin 13)) := fun i =>
    if h : i.1 < 7 then N06 ⟨i.1, h⟩
    else insert ({u, (eP (pu ⟨i.1 - 7, by omega⟩) : Fin 13)} : Finset (Fin 13)) (M ⟨i.1 - 7, by omega⟩)
  have hU_eq : Finset.univ.biUnion Nfull =
      Finset.univ.biUnion N06 ∪ Finset.univ.biUnion (fun j : Fin r => insert ({u, (eP (pu j) : Fin 13)} : Finset (Fin 13)) (M j)) := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, true_and, Nfull]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h7 : i.1 < 7
      · rw [dif_pos h7] at hi; exact Or.inl ⟨⟨i.1, h7⟩, hi⟩
      · rw [dif_neg h7] at hi; exact Or.inr ⟨⟨i.1 - 7, by omega⟩, hi⟩
    · rintro (⟨c, hc⟩ | ⟨j, hj⟩)
      · exact ⟨⟨c.1, by omega⟩, by rw [dif_pos c.2]; exact hc⟩
      · exact ⟨⟨7 + j.1, by omega⟩, by rw [dif_neg (by dsimp only; omega)]; simpa using hj⟩
  refine E19H4Core.color_of_match_absorb_fournier L L Subset.rfl hsize k c3 Nfull hc3_prop
    ?hNmatch ?hNL3 ?hdeg ?hfor
  · intro i e₁ h1 e₂ h2 hne
    dsimp only [Nfull] at h1 h2; split_ifs at h1 h2 with h7
    · exact hN06_m ⟨i.1, h7⟩ e₁ h1 e₂ h2 hne
    · let j : Fin r := ⟨i.1 - 7, by omega⟩
      rcases Finset.mem_insert.mp h1 with rfl | h1M <;> rcases Finset.mem_insert.mp h2 with rfl | h2M
      · exact (hne rfl).elim
      · exact Finset.disjoint_left.mpr fun v hv1 hv2 => by
          simp at hv1; rcases hv1 with rfl | rfl; exact hM_nou j e₂ h2M hv2; exact hM_nopu j e₂ h2M hv2
      · exact Finset.disjoint_right.mpr fun v hv2 hv1 => by
          simp at hv2; rcases hv2 with rfl | rfl; exact hM_nou j e₁ h1M hv1; exact hM_nopu j e₁ h1M hv1
      · exact hM_m j e₁ h1M e₂ h2M hne
  · intro A e he
    have hblock : ∀ (i : Fin k), ∀ e ∈ Nfull i, c3 A = i → Disjoint e A.1 := fun i e he hcA => by
      dsimp only [Nfull] at he; split_ifs at he with h7
      · by_cases hA : ∃ c : Fin 7, B c = A.1
        · obtain ⟨c, hc⟩ := hA
          have hAeq : A = ⟨B c, hBL3 c⟩ := Subtype.ext hc.symm
          rw [hAeq, hc3_B] at hcA
          have hceq : c = ⟨i.1, h7⟩ := Fin.ext (by have := congrArg Fin.val hcA; dsimp only at this; exact this)
          rw [← hc, hceq]; exact hN06_B ⟨i.1, h7⟩ e he
        · have hAex : A.1 ∈ extra := Finset.mem_sdiff.mpr ⟨A.2, fun hm => by obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hm; exact hA ⟨c, hc⟩⟩
          rw [show A = ⟨A.1, (Finset.mem_sdiff.mp hAex).1⟩ from rfl, hc3_ex ⟨A.1, hAex⟩] at hcA
          have := congrArg Fin.val hcA; dsimp only at this; omega
      · let j : Fin r := ⟨i.1 - 7, by omega⟩
        by_cases hA : ∃ c : Fin 7, B c = A.1
        · obtain ⟨c, hc⟩ := hA
          have hAeq : A = ⟨B c, hBL3 c⟩ := Subtype.ext hc.symm
          rw [hAeq, hc3_B] at hcA; have := congrArg Fin.val hcA; dsimp only at this; omega
        · have hAex : A.1 ∈ extra := Finset.mem_sdiff.mpr ⟨A.2, fun hm => by obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hm; exact hA ⟨c, hc⟩⟩
          rw [show A = ⟨A.1, (Finset.mem_sdiff.mp hAex).1⟩ from rfl, hc3_ex ⟨A.1, hAex⟩] at hcA
          have hcj : cex ⟨A.1, hAex⟩ = j := Fin.ext (by have := congrArg Fin.val hcA; dsimp only [j] at this ⊢; omega)
          rcases Finset.mem_insert.mp he with rfl | heM
          · exact Finset.disjoint_left.mpr fun v hv1 hv2 => by
              simp at hv1; rcases hv1 with rfl | rfl
              · exact hu_notW (Finset.mem_biUnion.mpr ⟨A.1, A.2, hv2⟩)
              · exact hpu_ex j ⟨A.1, hAex⟩ hcj hv2
          · exact hM_ex j ⟨A.1, hAex⟩ hcj e heM
    exact (hblock (c3 A) e he rfl).symm
  · intro v
    rw [card_sdiff_filter_eq, hU_eq]
    have h := hrd.1 v; dsimp only [k]; omega
  · intro S hSsub hSne
    have hSdeg : ∀ v ∈ S, (((L.filter fun e => e.card = 2) \ (Finset.univ.biUnion N06 ∪ Finset.univ.biUnion (fun j : Fin r => insert ({u, (eP (pu j) : Fin 13)} : Finset (Fin 13)) (M j)))).filter fun e => v ∈ e).card = 6 - r := fun v hv => by
      have hv13 := (Finset.mem_filter.mp (hSsub hv)).2
      rw [card_sdiff_filter_eq, hU_eq] at hv13; dsimp only [k] at hv13; omega
    obtain ⟨v, hvS, hvle⟩ := hrd.2 S hSne hSdeg
    refine ⟨v, hvS, ?_⟩
    rw [hU_eq]; exact hvle


lemma no_PP_edge_L2 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (P : Finset (Fin 13)) (eP : Fin 7 ≃ P) (B : Fin 7 → Finset (Fin 13))
    (hBL3 : ∀ c : Fin 7, B c ∈ L.filter fun b => 3 ≤ b.card)
    (hBP : ∀ c : Fin 7, B c ∩ P = {(eP c : Fin 13), (eP (c + 1) : Fin 13), (eP (c + 3) : Fin 13)})
    (x y : Fin 13) (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    ({x, y} : Finset (Fin 13)) ∉ L.filter fun e => e.card = 2 := by
  intro hmem
  have heL := (Finset.mem_filter.mp hmem).1
  have he2 := (Finset.mem_filter.mp hmem).2
  let px := eP.symm ⟨x, hx⟩; let py := eP.symm ⟨y, hy⟩
  have hpxy : px ≠ py := fun h => hxy (by
    have := congrArg (fun z => (eP z : Fin 13)) h; simpa [px, py] using this)
  have hcover : ∀ a b : Fin 7, a ≠ b → ∃ c : Fin 7, (a = c ∨ a = c + 1 ∨ a = c + 3) ∧ (b = c ∨ b = c + 1 ∨ b = c + 3) := by decide
  obtain ⟨c, hca, hcb⟩ := hcover px py hpxy
  have hxe : x ∈ B c := by
    have h1 : x ∈ B c ∩ P := by
      rw [hBP c]; simp only [Finset.mem_insert, Finset.mem_singleton]
      have hx' : (eP px : Fin 13) = x := by simp [px]
      rw [← hx']; rcases hca with h | h | h <;> rw [h] <;> simp
    exact (Finset.mem_inter.mp h1).1
  have hye : y ∈ B c := by
    have h1 : y ∈ B c ∩ P := by
      rw [hBP c]; simp only [Finset.mem_insert, Finset.mem_singleton]
      have hy' : (eP py : Fin 13) = y := by simp [py]
      rw [← hy']; rcases hcb with h | h | h <;> rw [h] <;> simp
    exact (Finset.mem_inter.mp h1).1
  have hne : B c ≠ {x, y} := fun h => by
    have h3 := (Finset.mem_filter.mp (hBL3 c)).2; rw [h] at h3; omega
  have hsub : ({x, y} : Finset (Fin 13)) ⊆ B c ∩ {x, y} := fun z hz => by
    simp at hz; rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hxe, by simp⟩
    · exact Finset.mem_inter.mpr ⟨hye, by simp⟩
  have hle := hlin (B c) (Finset.mem_filter.mp (hBL3 c)).1 {x, y} heL hne
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair hxy] at h2; omega

-- Every block X in extra = L3 \ image B satisfies (X ∩ P).card <= 1
lemma extra_inter_P_card_le_one (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (P : Finset (Fin 13)) (eP : Fin 7 ≃ P) (B : Fin 7 → Finset (Fin 13))
    (hBL3 : ∀ c : Fin 7, B c ∈ L.filter fun b => 3 ≤ b.card)
    (hBP : ∀ c : Fin 7, B c ∩ P = {(eP c : Fin 13), (eP (c + 1) : Fin 13), (eP (c + 3) : Fin 13)})
    (X : Finset (Fin 13)) (hX : X ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B) :
    (X ∩ P).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  by_contra hxy
  have hxP := (Finset.mem_inter.mp hx).2; have hyP := (Finset.mem_inter.mp hy).2
  have hxX := (Finset.mem_inter.mp hx).1; have hyX := (Finset.mem_inter.mp hy).1
  let px := eP.symm ⟨x, hxP⟩; let py := eP.symm ⟨y, hyP⟩
  have hpxy : px ≠ py := fun h => hxy (by
    have := congrArg (fun z => (eP z : Fin 13)) h; simpa [px, py] using this)
  have hcover : ∀ a b : Fin 7, a ≠ b → ∃ c : Fin 7, (a = c ∨ a = c + 1 ∨ a = c + 3) ∧ (b = c ∨ b = c + 1 ∨ b = c + 3) := by decide
  obtain ⟨c, hca, hcb⟩ := hcover px py hpxy
  have hxe : x ∈ B c := (Finset.mem_inter.mp (by
    rw [hBP c]; simp only [Finset.mem_insert, Finset.mem_singleton]
    have hx' : (eP px : Fin 13) = x := by simp [px]
    rw [← hx']; rcases hca with h | h | h <;> rw [h] <;> simp)).1
  have hye : y ∈ B c := (Finset.mem_inter.mp (by
    rw [hBP c]; simp only [Finset.mem_insert, Finset.mem_singleton]
    have hy' : (eP py : Fin 13) = y := by simp [py]
    rw [← hy']; rcases hcb with h | h | h <;> rw [h] <;> simp)).1
  have hne : X ≠ B c := fun h => (Finset.mem_sdiff.mp hX).2 (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, h.symm⟩)
  have hsub : ({x, y} : Finset (Fin 13)) ⊆ X ∩ B c := fun z hz => by
    simp at hz; rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hxX, hxe⟩
    · exact Finset.mem_inter.mpr ⟨hyX, hye⟩
  have hle := hlin X (Finset.mem_filter.mp (Finset.mem_sdiff.mp hX).1).1 (B c) (Finset.mem_filter.mp (hBL3 c)).1 hne
  have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hxy] at h2; omega

-- Every block X in extra satisfies X ⊆ P ∪ Q and (X ∩ P).card + (X ∩ Q).card = X.card
lemma extra_split_PQ (L : Finset (Finset (Fin 13)))
    (P Q : Finset (Fin 13)) (hW : (L.filter fun b => 3 ≤ b.card).biUnion id = P ∪ Q)
    (hPQ : Disjoint P Q) (X : Finset (Fin 13)) (hXL3 : X ∈ L.filter fun b => 3 ≤ b.card) :
    X ⊆ P ∪ Q ∧ (X ∩ P).card + (X ∩ Q).card = X.card := by
  have hsub : X ⊆ P ∪ Q := fun v hv => hW ▸ Finset.mem_biUnion.mpr ⟨X, hXL3, hv⟩
  refine ⟨hsub, ?_⟩
  have hu : (X ∩ P) ∪ (X ∩ Q) = X := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
  have hdj : Disjoint (X ∩ P) (X ∩ Q) := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hPQ
  rw [← Finset.card_union_of_disjoint hdj, hu]

lemma exists_sorted_fin3 {α : Type*} [DecidableEq α] (S : Finset α) (h3 : S.card = 3)
    (key : α → ℕ) (hinj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → key x ≠ key y) :
    ∃ e : Fin 3 ≃ S, key (e 0).1 < key (e 1).1 ∧ key (e 1).1 < key (e 2).1 := by
  have hcard : (S.image key).card = 3 := by
    rw [Finset.card_image_of_injOn (fun x hx y hy h => by_contra fun hne => hinj x hx y hy hne h), h3]
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha, h3]; omega : 0 < (S.erase a).card)
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, h3]; omega : 0 < ((S.erase a).erase b).card)
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have hcS : c ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
  have hSeq : S = {a, b, c} := (Finset.eq_of_subset_of_card_le
    (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> assumption)
    (by rw [Finset.card_insert_of_notMem (by simp [hba.symm, hca.symm]),
            Finset.card_insert_of_notMem (by simp [hcb.symm]), Finset.card_singleton, h3])).symm
  have mk3 : ∀ (x y z : α), x ∈ S → y ∈ S → z ∈ S → key x < key y → key y < key z →
      ∃ e : Fin 3 ≃ S, key (e 0).1 < key (e 1).1 ∧ key (e 1).1 < key (e 2).1 := fun x y z hx hy hz hxy hyz => by
    have hxy_ne : x ≠ y := fun h => by rw [h] at hxy; omega
    have hyz_ne : y ≠ z := fun h => by rw [h] at hyz; omega
    have hxz_ne : x ≠ z := fun h => by rw [h] at hxy; omega
    let f : Fin 3 → S := fun i => if i = 0 then ⟨x, hx⟩ else if i = 1 then ⟨y, hy⟩ else ⟨z, hz⟩
    have hfinj : Function.Injective f := by
      intro i j hij; fin_cases i <;> fin_cases j <;> dsimp only [f] at hij
      all_goals try rfl
      all_goals have hv := congrArg Subtype.val hij
      all_goals first | exact (hxy_ne hv).elim | exact (hxy_ne hv.symm).elim | exact (hyz_ne hv).elim | exact (hyz_ne hv.symm).elim | exact (hxz_ne hv).elim | exact (hxz_ne hv.symm).elim
    have hcardS : Fintype.card S = 3 := by rw [Fintype.card_coe, h3]
    have hbij : Function.Bijective f := ⟨hfinj, (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by rw [Fintype.card_fin, hcardS]⟩ |>.2⟩
    exact ⟨Equiv.ofBijective f hbij, by simp [f, hxy], by simp [f, hyz]⟩
  have hab := hinj a ha b hbS hba.symm
  have hac := hinj a ha c hcS hca.symm
  have hbc := hinj b hbS c hcS hcb.symm
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;>
  rcases Nat.lt_or_gt_of_ne hac with h2 | h2 <;>
  rcases Nat.lt_or_gt_of_ne hbc with h3' | h3'
  · exact mk3 a b c ha hbS hcS h1 h3'
  · exact mk3 a c b ha hcS hbS h2 h3'
  · omega
  · exact mk3 c a b hcS ha hbS h2 h1
  · exact mk3 b a c hbS ha hcS h1 h2
  · omega
  · exact mk3 b c a hbS hcS ha h3' h2
  · exact mk3 c b a hcS hbS ha h3' h1

-- Sort a 4-element Finset by an injective Nat key (or with a distinguished pair {x2, x3} in slots 2, 3)
lemma exists_sorted_fin4_with_pair {α : Type*} [DecidableEq α] (S : Finset α) (h4 : S.card = 4)
    (key : α → ℕ) (hinj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → key x ≠ key y)
    (u v : α) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    ∃ e : Fin 4 ≃ S,
      key (e 0).1 < key (e 1).1 ∧ key (e 2).1 < key (e 3).1 ∧
      ({(e 2).1, (e 3).1} : Finset α) = {u, v} := by
  have hrem2 : ((S.erase u).erase v).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩), Finset.card_erase_of_mem hu, h4]
  obtain ⟨x, y, hxy, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
  have hx_m : x ∈ (S.erase u).erase v := hrem_eq.symm ▸ (by simp : x ∈ ({x, y} : Finset α))
  have hy_m : y ∈ (S.erase u).erase v := hrem_eq.symm ▸ (by simp : y ∈ ({x, y} : Finset α))
  have hxv : x ≠ v := (Finset.mem_erase.mp hx_m).1
  have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_m).2).1
  have hxS : x ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_m).2).2
  have hyv : y ≠ v := (Finset.mem_erase.mp hy_m).1
  have hyu : y ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hy_m).2).1
  have hyS : y ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hy_m).2).2
  have mk4 : ∀ (a b c d : α), a ∈ S → b ∈ S → c ∈ S → d ∈ S →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      key a < key b → key c < key d → ({c, d} : Finset α) = {u, v} →
      ∃ e : Fin 4 ≃ S, key (e 0).1 < key (e 1).1 ∧ key (e 2).1 < key (e 3).1 ∧ ({(e 2).1, (e 3).1} : Finset α) = {u, v} :=
    fun a b c d ha hb hc hd hab hac had hbc hbd hcd h1 h2 hpair => by
      let f : Fin 4 → S := fun i =>
        if i = 0 then ⟨a, ha⟩ else if i = 1 then ⟨b, hb⟩ else if i = 2 then ⟨c, hc⟩ else ⟨d, hd⟩
      have hfinj : Function.Injective f := by
        intro i j hij; fin_cases i <;> fin_cases j <;> dsimp only [f] at hij
        all_goals try rfl
        all_goals have hval := congrArg Subtype.val hij
        all_goals first
          | exact (hab hval).elim | exact (hab hval.symm).elim
          | exact (hac hval).elim | exact (hac hval.symm).elim
          | exact (had hval).elim | exact (had hval.symm).elim
          | exact (hbc hval).elim | exact (hbc hval.symm).elim
          | exact (hbd hval).elim | exact (hbd hval.symm).elim
          | exact (hcd hval).elim | exact (hcd hval.symm).elim
      have hcardS : Fintype.card S = 4 := by rw [Fintype.card_coe, h4]
      have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by rw [Fintype.card_fin, hcardS]⟩
      exact ⟨Equiv.ofBijective f hbij, by simp [f, h1], by simp [f, h2], by simpa [f] using hpair⟩
  rcases Nat.lt_or_gt_of_ne (hinj x hxS y hyS hxy) with h1 | h1 <;>
  rcases Nat.lt_or_gt_of_ne (hinj u hu v hv huv) with h2 | h2
  · exact mk4 x y u v hxS hyS hu hv hxy hxu hxv hyu hyv huv h1 h2 rfl
  · exact mk4 x y v u hxS hyS hv hu hxy hxv hxu hyv hyu huv.symm h1 h2 (Finset.pair_comm v u)
  · exact mk4 y x u v hyS hxS hu hv hxy.symm hyu hyv hxu hxv huv h1 h2 rfl
  · exact mk4 y x v u hyS hxS hv hu hxy.symm hyv hyu hxv hxu huv.symm h1 h2 (Finset.pair_comm v u)

lemma exists_sorted_fin4 {α : Type*} [DecidableEq α] (S : Finset α) (h4 : S.card = 4)
    (key : α → ℕ) (hinj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → key x ≠ key y) :
    ∃ e : Fin 4 ≃ S,
      key (e 0).1 < key (e 1).1 ∧ key (e 1).1 < key (e 2).1 ∧ key (e 2).1 < key (e 3).1 := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨m, hmS, hm_min⟩ := Finset.exists_min_image S key hne
  have h3 : (S.erase m).card = 3 := by rw [Finset.card_erase_of_mem hmS, h4]
  obtain ⟨e3, h01, h12⟩ := exists_sorted_fin3 (S.erase m) h3 key (fun x hx y hy h => hinj x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) h)
  have hlt0 : key m < key (e3 0).1 := by
    have hle := hm_min (e3 0).1 (Finset.mem_of_mem_erase (e3 0).2)
    have hne0 : m ≠ (e3 0).1 := (Finset.mem_erase.mp (e3 0).2).1.symm
    have hkn := hinj m hmS (e3 0).1 (Finset.mem_of_mem_erase (e3 0).2) hne0
    omega
  let f : Fin 4 → S := fun i =>
    if h : i = 0 then ⟨m, hmS⟩
    else ⟨(e3 ⟨i.1 - 1, by omega⟩).1, Finset.mem_of_mem_erase (e3 ⟨i.1 - 1, by omega⟩).2⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · rw [hi, hj]
    · dsimp only [f] at hij; rw [dif_pos hi, dif_neg hj] at hij
      exact ((Finset.mem_erase.mp (e3 ⟨j.1 - 1, by omega⟩).2).1 (congrArg Subtype.val hij).symm).elim
    · dsimp only [f] at hij; rw [dif_neg hi, dif_pos hj] at hij
      exact ((Finset.mem_erase.mp (e3 ⟨i.1 - 1, by omega⟩).2).1 (congrArg Subtype.val hij)).elim
    · dsimp only [f] at hij; rw [dif_neg hi, dif_neg hj] at hij
      have heq := e3.injective (Subtype.ext (congrArg (Subtype.val : S → α) hij))
      have hv := congrArg Fin.val heq; dsimp only at hv
      exact Fin.ext (by have : i.1 ≠ 0 := fun h => hi (Fin.ext h); have : j.1 ≠ 0 := fun h => hj (Fin.ext h); omega)
  have hcardS : Fintype.card S = 4 := by rw [Fintype.card_coe, h4]
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by rw [Fintype.card_fin, hcardS]⟩
  exact ⟨Equiv.ofBijective f hbij, by simp [f, hlt0], by simp [f, h01], by simp [f, h12]⟩

-- Linearity: if {q, p} in L2 and X in L3 and q in X, then p not in X
lemma mem_L2_not_both_in_L3 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (a b : Fin 13) (hab : ({a, b} : Finset (Fin 13)) ∈ L.filter fun e => e.card = 2)
    (X : Finset (Fin 13)) (hXL3 : X ∈ L.filter fun c => 3 ≤ c.card) (haX : a ∈ X) :
    b ∉ X := by
  intro hbX
  have heL := (Finset.mem_filter.mp hab).1; have he2 := (Finset.mem_filter.mp hab).2
  have hXL := (Finset.mem_filter.mp hXL3).1; have hX3 := (Finset.mem_filter.mp hXL3).2
  have hne : X ≠ {a, b} := fun h => by rw [h] at hX3; omega
  have hsub : ({a, b} : Finset (Fin 13)) ⊆ X ∩ {a, b} := fun z hz => by
    simp at hz; rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨haX, by simp⟩
    · exact Finset.mem_inter.mpr ⟨hbX, by simp⟩
  have hle := hlin X hXL {a, b} heL hne
  have h2 := Finset.card_le_card hsub; rw [he2] at h2; omega

-- Exact degree split for q in Q in any subset E of rem06 (where no {u, q} is in E)
lemma card_Q_edges_split (L : Finset (Finset (Fin 13)))
    (u : Fin 13) (P Q : Finset (Fin 13))
    (hu_notW : u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (hW : (L.filter fun b => 3 ≤ b.card).biUnion id = P ∪ Q)
    (hPQ : Disjoint P Q) (hW12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12)
    (E : Finset (Finset (Fin 13)))
    (hE_L2 : ∀ e ∈ E, e.card = 2)
    (hE_nou : ∀ q ∈ Q, ({u, q} : Finset (Fin 13)) ∉ E)
    (q : Fin 13) (hq : q ∈ Q) :
    (E.filter fun e => q ∈ e).card =
      (Q.filter fun q' => ({q, q'} : Finset (Fin 13)) ∈ E).card +
      (P.filter fun p => ({q, p} : Finset (Fin 13)) ∈ E).card := by
  classical
  have hW_mem_iff : ∀ v : Fin 13, v ∈ P ∪ Q ↔ v ≠ u := fun v => by
    have hcard_er : (Finset.univ.erase u : Finset (Fin 13)).card = 12 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hsub : P ∪ Q ⊆ Finset.univ.erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hu_notW (hW.symm ▸ (h ▸ hx)), Finset.mem_univ _⟩
    have heq : P ∪ Q = Finset.univ.erase u :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_er, ← hW, hW12])
    rw [heq]; simp
  have hdj : Disjoint (Q.filter fun q' => ({q, q'} : Finset (Fin 13)) ∈ E) (P.filter fun p => ({q, p} : Finset (Fin 13)) ∈ E) :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hPQ.symm
  rw [← Finset.card_union_of_disjoint hdj]
  refine Finset.card_bij (fun e he => (e.erase q).min' (by
      obtain ⟨heE, hqe⟩ := Finset.mem_filter.mp he
      rw [← Finset.card_pos, Finset.card_erase_of_mem hqe, hE_L2 e heE]; omega))
    (fun e he => ?_) (fun e1 h1 e2 h2 heq => ?_) (fun w hw => ?_)
  · obtain ⟨heE, hqe⟩ := Finset.mem_filter.mp he
    have hc1 : (e.erase q).card = 1 := by rw [Finset.card_erase_of_mem hqe, hE_L2 e heE]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
    have hmin : (e.erase q).min' ⟨w, by rw [hw]; simp⟩ = w := by simp [hw]
    have he_eq : e = {q, w} := by rw [← Finset.insert_erase hqe, hw]
    have hwu : w ≠ u := fun h => hE_nou q hq (by rw [Finset.pair_comm, ← h, ← he_eq]; exact heE)
    rw [hmin]
    rcases Finset.mem_union.mp ((hW_mem_iff w).mpr hwu) with hwP | hwQ
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwP, he_eq ▸ heE⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwQ, he_eq ▸ heE⟩)
  · obtain ⟨h1E, hq1⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2E, hq2⟩ := Finset.mem_filter.mp h2
    have hc1 : (e1.erase q).card = 1 := by rw [Finset.card_erase_of_mem hq1, hE_L2 e1 h1E]
    have hc2 : (e2.erase q).card = 1 := by rw [Finset.card_erase_of_mem hq2, hE_L2 e2 h2E]
    obtain ⟨w1, hw1⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨w2, hw2⟩ := Finset.card_eq_one.mp hc2
    have hm1 : (e1.erase q).min' ⟨w1, by rw [hw1]; simp⟩ = w1 := by simp [hw1]
    have hm2 : (e2.erase q).min' ⟨w2, by rw [hw2]; simp⟩ = w2 := by simp [hw2]
    rw [hm1, hm2] at heq; subst heq
    rw [← Finset.insert_erase hq1, hw1, ← Finset.insert_erase hq2, hw2]
  · have hE : ({q, w} : Finset (Fin 13)) ∈ E := by
      rcases Finset.mem_union.mp hw with h | h <;> exact (Finset.mem_filter.mp h).2
    have hwq : w ≠ q := fun h => by
      have hc := hE_L2 {q, w} hE; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
    refine ⟨{q, w}, Finset.mem_filter.mpr ⟨hE, by simp⟩, ?_⟩
    have her : ({q, w} : Finset (Fin 13)).erase q = {w} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h2.resolve_left h1, fun h => ⟨h ▸ hwq, Or.inr h⟩⟩
    simp [her]

-- Exact degree split for p in P in any subset E of L2 (no P-P edges in L2)
lemma card_P_edges_split (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (u : Fin 13) (P Q : Finset (Fin 13)) (eP : Fin 7 ≃ P) (B : Fin 7 → Finset (Fin 13))
    (hu_notW : u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (hW : (L.filter fun b => 3 ≤ b.card).biUnion id = P ∪ Q)
    (hW12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12)
    (hBL3 : ∀ c : Fin 7, B c ∈ L.filter fun b => 3 ≤ b.card)
    (hBP : ∀ c : Fin 7, B c ∩ P = {(eP c : Fin 13), (eP (c + 1) : Fin 13), (eP (c + 3) : Fin 13)})
    (E : Finset (Finset (Fin 13)))
    (hE_sub : E ⊆ L.filter fun e => e.card = 2)
    (p : Fin 13) (hp : p ∈ P) :
    (E.filter fun e => p ∈ e ∧ u ∉ e).card = (Q.filter fun q => ({q, p} : Finset (Fin 13)) ∈ E).card ∧
    (E.filter fun e => p ∈ e).card =
      (Q.filter fun q => ({q, p} : Finset (Fin 13)) ∈ E).card +
      (if ({u, p} : Finset (Fin 13)) ∈ E then 1 else 0) := by
  classical
  have hW_mem_iff : ∀ v : Fin 13, v ∈ P ∪ Q ↔ v ≠ u := fun v => by
    have hcard_er : (Finset.univ.erase u : Finset (Fin 13)).card = 12 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hsub : P ∪ Q ⊆ Finset.univ.erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hu_notW (hW.symm ▸ (h ▸ hx)), Finset.mem_univ _⟩
    have heq : P ∪ Q = Finset.univ.erase u :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_er, ← hW, hW12])
    rw [heq]; simp
  have hpu : p ≠ u := (hW_mem_iff p).mp (Finset.mem_union_left _ hp)
  have h1 : (E.filter fun e => p ∈ e ∧ u ∉ e).card = (Q.filter fun q => ({q, p} : Finset (Fin 13)) ∈ E).card := by
    refine Finset.card_bij (fun e he => (e.erase p).min' (by
        obtain ⟨heE, hpe, _⟩ := Finset.mem_filter.mp he
        rw [← Finset.card_pos, Finset.card_erase_of_mem hpe, (Finset.mem_filter.mp (hE_sub heE)).2]; omega))
      (fun e he => ?_) (fun e1 h1 e2 h2 heq => ?_) (fun q hq => ?_)
    · obtain ⟨heE, hpe, hue⟩ := Finset.mem_filter.mp he
      have he2 := (Finset.mem_filter.mp (hE_sub heE)).2
      have hc1 : (e.erase p).card = 1 := by rw [Finset.card_erase_of_mem hpe, he2]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
      have hmin : (e.erase p).min' ⟨w, by rw [hw]; simp⟩ = w := by simp [hw]
      have hwm := Finset.mem_erase.mp (hw ▸ Finset.mem_singleton_self w)
      have he_eq : e = {w, p} := by rw [Finset.pair_comm, ← Finset.insert_erase hpe, hw]
      have hwu : w ≠ u := fun h => hue (h ▸ hwm.2)
      rw [hmin]
      rcases Finset.mem_union.mp ((hW_mem_iff w).mpr hwu) with hwP | hwQ
      · exact (no_PP_edge_L2 L hlin P eP B hBL3 hBP w p hwP hp hwm.1 (he_eq ▸ hE_sub heE)).elim
      · exact Finset.mem_filter.mpr ⟨hwQ, he_eq ▸ heE⟩
    · obtain ⟨h1E, hp1, _⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2E, hp2, _⟩ := Finset.mem_filter.mp h2
      have hc1 : (e1.erase p).card = 1 := by rw [Finset.card_erase_of_mem hp1, (Finset.mem_filter.mp (hE_sub h1E)).2]
      have hc2 : (e2.erase p).card = 1 := by rw [Finset.card_erase_of_mem hp2, (Finset.mem_filter.mp (hE_sub h2E)).2]
      obtain ⟨w1, hw1⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨w2, hw2⟩ := Finset.card_eq_one.mp hc2
      have hm1 : (e1.erase p).min' ⟨w1, by rw [hw1]; simp⟩ = w1 := by simp [hw1]
      have hm2 : (e2.erase p).min' ⟨w2, by rw [hw2]; simp⟩ = w2 := by simp [hw2]
      rw [hm1, hm2] at heq; subst heq
      rw [← Finset.insert_erase hp1, hw1, ← Finset.insert_erase hp2, hw2]
    · obtain ⟨hqQ, hqE⟩ := Finset.mem_filter.mp hq
      have hqp : q ≠ p := fun h => by
        have hc := (Finset.mem_filter.mp (hE_sub hqE)).2; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
      have hqu : q ≠ u := (hW_mem_iff q).mp (Finset.mem_union_right _ hqQ)
      refine ⟨{q, p}, Finset.mem_filter.mpr ⟨hqE, by simp, fun hu => by simp at hu; rcases hu with h | h; exact hqu h.symm; exact hpu h.symm⟩, ?_⟩
      have her : ({q, p} : Finset (Fin 13)).erase p = {q} := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => h2.resolve_right h1, fun h => ⟨h ▸ hqp, Or.inl h⟩⟩
      simp [her]
  refine ⟨h1, ?_⟩
  have hpart : (E.filter fun e => p ∈ e) = (E.filter fun e => p ∈ e ∧ u ∉ e) ∪ (E.filter fun e => p ∈ e ∧ u ∈ e) := by
    ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdj : Disjoint (E.filter fun e => p ∈ e ∧ u ∉ e) (E.filter fun e => p ∈ e ∧ u ∈ e) :=
    Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  have hu_eq : (E.filter fun e => p ∈ e ∧ u ∈ e) = if ({u, p} : Finset (Fin 13)) ∈ E then {{u, p}} else ∅ := by
    split_ifs with hup
    · ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨heE, hpe, hue⟩
        have he2 := (Finset.mem_filter.mp (hE_sub heE)).2
        exact (Finset.eq_of_subset_of_card_le
          (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact hue; exact hpe)
          (by rw [Finset.card_pair hpu.symm, he2])).symm
      · rintro rfl; exact ⟨hup, by simp, by simp⟩
    · ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨heE, hpe, hue⟩
      have he2 := (Finset.mem_filter.mp (hE_sub heE)).2
      have heq : e = {u, p} := (Finset.eq_of_subset_of_card_le
        (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact hue; exact hpe)
        (by rw [Finset.card_pair hpu.symm, he2])).symm
      exact hup (heq ▸ heE)
  rw [hpart, Finset.card_union_of_disjoint hdj, h1, hu_eq]
  split_ifs <;> simp

-- Exact degree of u in rem = rem06 \ (biUnion M u { {u, eP (pu j)} }) when no M j touches u and all {u, q} not in rem06
lemma card_u_edges_rem (L : Finset (Finset (Fin 13)))
    (u : Fin 13) (P Q : Finset (Fin 13)) (eP : Fin 7 ≃ P) (p1 p2 : Fin 7) (hp12 : p1 ≠ p2)
    (hu_notW : u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (hW : (L.filter fun b => 3 ≤ b.card).biUnion id = P ∪ Q)
    (hW12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12)
    (rem06 : Finset (Finset (Fin 13)))
    (hrem06_sub : rem06 ⊆ L.filter fun e => e.card = 2)
    (hu_Q : ∀ q ∈ Q, ({u, q} : Finset (Fin 13)) ∉ rem06)
    (hu_p1 : ({u, (eP p1 : Fin 13)} : Finset (Fin 13)) ∉ rem06)
    (hu_p2 : ({u, (eP p2 : Fin 13)} : Finset (Fin 13)) ∉ rem06)
    (r : ℕ) (pu : Fin r → Fin 7) (hpu_inj : Function.Injective pu)
    (hpu_rem : ∀ j : Fin r, ({u, (eP (pu j) : Fin 13)} : Finset (Fin 13)) ∈ rem06)
    (M : Fin r → Finset (Finset (Fin 13)))
    (_hM_nou : ∀ j : Fin r, ∀ e ∈ M j, u ∉ e) :
    ((rem06 \ Finset.univ.biUnion (fun j : Fin r => insert ({u, (eP (pu j) : Fin 13)} : Finset (Fin 13)) (M j))).filter fun e => u ∈ e).card ≤ 5 - r := by
  classical
  set U := Finset.univ.biUnion (fun j : Fin r => insert ({u, (eP (pu j) : Fin 13)} : Finset (Fin 13)) (M j))
  have hW_mem_iff : ∀ v : Fin 13, v ∈ P ∪ Q ↔ v ≠ u := fun v => by
    have hcard_er : (Finset.univ.erase u : Finset (Fin 13)).card = 12 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hsub : P ∪ Q ⊆ Finset.univ.erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hu_notW (hW.symm ▸ (h ▸ hx)), Finset.mem_univ _⟩
    have heq : P ∪ Q = Finset.univ.erase u :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_er, ← hW, hW12])
    rw [heq]; simp
  set availP : Finset (Fin 7) := (Finset.univ.erase p1).erase p2
  have hA5 : availP.card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp12.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hpu_sub : Finset.univ.image pu ⊆ availP := fun p hp => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_erase.mpr ⟨fun h => hu_p2 (h ▸ hpu_rem j),
      Finset.mem_erase.mpr ⟨fun h => hu_p1 (h ▸ hpu_rem j), Finset.mem_univ _⟩⟩
  have hcard_tgt : (availP \ Finset.univ.image pu).card = 5 - r := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpu_sub, hA5, Finset.card_image_of_injective _ hpu_inj, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_tgt]
  let f : Finset (Fin 13) → Fin 7 := fun e =>
    if h : ∃ p : Fin 7, (eP p : Fin 13) ∈ e then Classical.choose h else 0
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro e he
    rw [Finset.mem_coe] at he ⊢
    obtain ⟨heSD, hue⟩ := Finset.mem_filter.mp he
    obtain ⟨heR, heNotU⟩ := Finset.mem_sdiff.mp heSD
    have he2 := (Finset.mem_filter.mp (hrem06_sub heR)).2
    have hne : (e.erase u).Nonempty := by rw [← Finset.card_pos, Finset.card_erase_of_mem hue, he2]; omega
    set w := hne.choose
    have hwm := Finset.mem_erase.mp hne.choose_spec
    have hc1 : (e.erase u).card = 1 := by rw [Finset.card_erase_of_mem hue, he2]
    have he_eq : e = {u, w} := by
      rw [← Finset.insert_erase hue]; congr 1
      exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hne.choose_spec, fun z hz => Finset.card_le_one.mp hc1.le z hz hne.choose hne.choose_spec⟩
    have hwP : w ∈ P := by
      rcases Finset.mem_union.mp ((hW_mem_iff w).mpr hwm.1) with hP | hQ
      · exact hP
      · exact (hu_Q w hQ (he_eq ▸ heR)).elim
    let p := eP.symm ⟨w, hwP⟩
    have hpeq : (eP p : Fin 13) = w := by simp [p]
    have hex : ∃ p' : Fin 7, (eP p' : Fin 13) ∈ e := ⟨p, by rw [hpeq]; exact hwm.2⟩
    dsimp only [f]; rw [dif_pos hex]
    set p' := Classical.choose hex
    have hp'_eq : p' = p := by
      have hm : (eP (Classical.choose hex) : Fin 13) ∈ ({u, w} : Finset (Fin 13)) := (Finset.ext_iff.mp he_eq _).mp (Classical.choose_spec hex)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact (hu_notW (hW.symm ▸ Finset.mem_union_left _ (h ▸ (eP p').2))).elim
      · exact eP.injective (Subtype.ext (h.trans hpeq.symm))
    rw [hp'_eq]
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hu_p2 (by rw [← h, hpeq, ← he_eq]; exact heR),
      Finset.mem_erase.mpr ⟨fun h => hu_p1 (by rw [← h, hpeq, ← he_eq]; exact heR), Finset.mem_univ _⟩⟩, fun him => ?_⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp him
    exact heNotU (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by rw [hj, hpeq, ← he_eq]; exact Finset.mem_insert_self _ _⟩)
  · intro e1 h1 e2 h2 hfeq
    rw [Finset.mem_coe] at h1 h2
    have getP : ∀ e, e ∈ (rem06 \ U).filter (fun e => u ∈ e) → ∃ p : Fin 7, (eP p : Fin 13) ∈ e ∧ e = {u, (eP p : Fin 13)} := fun e he => by
      obtain ⟨heSD, hue⟩ := Finset.mem_filter.mp he
      obtain ⟨heR, _⟩ := Finset.mem_sdiff.mp heSD
      have he2 := (Finset.mem_filter.mp (hrem06_sub heR)).2
      have hne : (e.erase u).Nonempty := by rw [← Finset.card_pos, Finset.card_erase_of_mem hue, he2]; omega
      set w := hne.choose
      have hwm := Finset.mem_erase.mp hne.choose_spec
      have hc1 : (e.erase u).card = 1 := by rw [Finset.card_erase_of_mem hue, he2]
      have he_eq : e = {u, w} := by
        rw [← Finset.insert_erase hue]; congr 1
        exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hne.choose_spec, fun z hz => Finset.card_le_one.mp hc1.le z hz hne.choose hne.choose_spec⟩
      have hwP : w ∈ P := by
        rcases Finset.mem_union.mp ((hW_mem_iff w).mpr hwm.1) with hP | hQ
        · exact hP
        · exact (hu_Q w hQ (he_eq ▸ heR)).elim
      exact ⟨eP.symm ⟨w, hwP⟩, by simpa using hwm.2, by simpa using he_eq⟩
    obtain ⟨pa, hpa_m, hpa_e⟩ := getP e1 h1
    obtain ⟨pb, hpb_m, hpb_e⟩ := getP e2 h2
    have hex1 : ∃ p : Fin 7, (eP p : Fin 13) ∈ e1 := ⟨pa, hpa_m⟩
    have hex2 : ∃ p : Fin 7, (eP p : Fin 13) ∈ e2 := ⟨pb, hpb_m⟩
    dsimp only [f] at hfeq; rw [dif_pos hex1, dif_pos hex2] at hfeq
    have ha_eq : Classical.choose hex1 = pa := by
      have hm : (eP (Classical.choose hex1) : Fin 13) ∈ ({u, (eP pa : Fin 13)} : Finset (Fin 13)) := (Finset.ext_iff.mp hpa_e _).mp (Classical.choose_spec hex1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact (hu_notW (hW.symm ▸ Finset.mem_union_left _ (h ▸ (eP _).2))).elim
      · exact eP.injective (Subtype.ext h)
    have hb_eq : Classical.choose hex2 = pb := by
      have hm : (eP (Classical.choose hex2) : Fin 13) ∈ ({u, (eP pb : Fin 13)} : Finset (Fin 13)) := (Finset.ext_iff.mp hpb_e _).mp (Classical.choose_spec hex2)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact (hu_notW (hW.symm ▸ Finset.mem_union_left _ (h ▸ (eP _).2))).elim
      · exact eP.injective (Subtype.ext h)
    rw [ha_eq, hb_eq] at hfeq
    rw [hpa_e, hpb_e, hfeq]

-- Combine Mqq (Q-Q matchings) and a list of Q-P edges qpList : List (Fin r x Fin 5 x Fin 13)
-- into M : Fin r -> Finset (Finset (Fin 13)) with all matching, disjointness, and degree-reduction properties!
lemma combine_mqq_mqp (u : Fin 13) (P Q : Finset (Fin 13))
    (hPQ : Disjoint P Q) (hu_notP : u ∉ P) (hu_notQ : u ∉ Q)
    (qOrd : Fin 5 ≃ Q) (rem06 : Finset (Finset (Fin 13)))
    (r : ℕ) (S_fin : Fin r → Finset (Fin 13))
    (Mqq : Fin r → Finset (Finset (Fin 13)))
    (hMqq_sub : ∀ j : Fin r, Mqq j ⊆ rem06)
    (hMqq_Q : ∀ j : Fin r, ∀ e ∈ Mqq j, e ⊆ Q)
    (hMqq_S : ∀ j : Fin r, ∀ e ∈ Mqq j, Disjoint e (S_fin j))
    (hMqq_m : ∀ j : Fin r, ∀ e₁ ∈ Mqq j, ∀ e₂ ∈ Mqq j, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMqq_dj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (Mqq j₁) (Mqq j₂))
    (qpList : List (Fin r × Fin 5 × Fin 13))
    (hqp_mem : ∀ t ∈ qpList, t.2.2 ∈ P ∧ ({(qOrd t.2.1 : Fin 13), t.2.2} : Finset (Fin 13)) ∈ rem06 ∧
      (qOrd t.2.1 : Fin 13) ∉ S_fin t.1 ∧ t.2.2 ∉ S_fin t.1 ∧
      (∀ e ∈ Mqq t.1, (qOrd t.2.1 : Fin 13) ∉ e))
    (hqp_pw : ∀ (i j : Fin qpList.length), i.1 < j.1 →
      (qpList[i].2.1 ≠ qpList[j].2.1 ∨ qpList[i].2.2 ≠ qpList[j].2.2) ∧
      (qpList[i].1 = qpList[j].1 → qpList[i].2.1 ≠ qpList[j].2.1 ∧ qpList[i].2.2 ≠ qpList[j].2.2)) :
    ∃ M : Fin r → Finset (Finset (Fin 13)),
      (∀ j : Fin r, M j ⊆ rem06) ∧
      (∀ j : Fin r, ∀ e ∈ M j, u ∉ e) ∧
      (∀ j : Fin r, ∀ e ∈ M j, Disjoint e (S_fin j)) ∧
      (∀ j : Fin r, ∀ e₁ ∈ M j, ∀ e₂ ∈ M j, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (M j₁) (M j₂)) ∧
      (∀ j : Fin r, ∀ p ∈ P, (∃ e ∈ M j, p ∈ e) ↔ ∃ t ∈ qpList, t.1 = j ∧ t.2.2 = p) ∧
      (∀ j : Fin r, Mqq j ⊆ M j) ∧
      (∀ t ∈ qpList, ({(qOrd t.2.1 : Fin 13), t.2.2} : Finset (Fin 13)) ∈ M t.1) ∧
      (∀ q : Fin 5, ∀ p ∈ P,
        ({(qOrd q : Fin 13), p} : Finset (Fin 13)) ∈ Finset.univ.biUnion M ↔
        ∃ t ∈ qpList, t.2.1 = q ∧ t.2.2 = p) := by
  classical
  have hP_ne_Q : ∀ p ∈ P, ∀ q ∈ Q, p ≠ q := fun p hp q hq h => Finset.disjoint_left.mp hPQ hp (h ▸ hq)
  let edgeQP (t : Fin r × Fin 5 × Fin 13) : Finset (Fin 13) := {(qOrd t.2.1 : Fin 13), t.2.2}
  let Mqp : Fin r → Finset (Finset (Fin 13)) := fun j =>
    (Finset.univ.filter fun k : Fin qpList.length => qpList[k].1 = j).image (fun k => edgeQP qpList[k])
  let M : Fin r → Finset (Finset (Fin 13)) := fun j => Mqq j ∪ Mqp j
  have hpair_qp_eq : ∀ (a₁ a₂ : Fin 5) (p₁ p₂ : Fin 13), p₁ ∈ P → p₂ ∈ P →
      ({(qOrd a₁ : Fin 13), p₁} : Finset (Fin 13)) = {(qOrd a₂ : Fin 13), p₂} →
      a₁ = a₂ ∧ p₁ = p₂ := fun a₁ a₂ p₁ p₂ hp1 hp2 heq => by
    have h1 : (qOrd a₁ : Fin 13) ∈ ({(qOrd a₂ : Fin 13), p₂} : Finset (Fin 13)) := heq ▸ (by simp : (qOrd a₁ : Fin 13) ∈ ({(qOrd a₁ : Fin 13), p₁} : Finset (Fin 13)))
    have h2 : p₁ ∈ ({(qOrd a₂ : Fin 13), p₂} : Finset (Fin 13)) := heq ▸ (by simp : p₁ ∈ ({(qOrd a₁ : Fin 13), p₁} : Finset (Fin 13)))
    simp at h1 h2
    refine ⟨?_, ?_⟩
    · rcases h1 with h | h; exact h; exact (hP_ne_Q p₂ hp2 _ (qOrd a₁).2 h.symm).elim
    · rcases h2 with h | h; exact (hP_ne_Q p₁ hp1 _ (qOrd a₂).2 h).elim; exact h
  have hMqp_disj_Mqq : ∀ (j₁ j₂ : Fin r), Disjoint (Mqp j₁) (Mqq j₂) := fun j₁ j₂ =>
    Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
      have hpP := (hqp_mem qpList[k] (List.getElem_mem k.2)).1
      have hpQ : qpList[k].2.2 ∈ Q := hMqq_Q j₂ _ h2 (by simp [edgeQP])
      exact Finset.disjoint_left.mp hPQ hpP hpQ
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_, fun j => Finset.subset_union_left, ?_, ?_⟩
  · intro j e he
    rcases Finset.mem_union.mp he with h | h
    · exact hMqq_sub j h
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
      exact (hqp_mem qpList[k] (List.getElem_mem k.2)).2.1
  · intro j e he hu
    rcases Finset.mem_union.mp he with h | h
    · exact hu_notQ (hMqq_Q j e h hu)
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
      simp [edgeQP] at hu; rcases hu with h | h
      · exact hu_notQ (h ▸ (qOrd _).2)
      · exact hu_notP (h ▸ (hqp_mem qpList[k] (List.getElem_mem k.2)).1)
  · intro j e he
    rcases Finset.mem_union.mp he with h | h
    · exact hMqq_S j e h
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
      have hkj : qpList[k].1 = j := (Finset.mem_filter.mp hk).2
      have hsp := hqp_mem qpList[k] (List.getElem_mem k.2)
      rw [hkj] at hsp
      refine Finset.disjoint_left.mpr fun v hv hvS => ?_
      simp [edgeQP] at hv; rcases hv with rfl | rfl; exact hsp.2.2.1 hvS; exact hsp.2.2.2.1 hvS
  · intro j e₁ h1 e₂ h2 hne
    rcases Finset.mem_union.mp h1 with h1' | h1' <;> rcases Finset.mem_union.mp h2 with h2' | h2'
    · exact hMqq_m j e₁ h1' e₂ h2' hne
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h2'
      have hkj : qpList[k].1 = j := (Finset.mem_filter.mp hk).2
      have hsp := hqp_mem qpList[k] (List.getElem_mem k.2)
      rw [hkj] at hsp
      refine Finset.disjoint_right.mpr fun v hv2 hv1 => ?_
      simp [edgeQP] at hv2; rcases hv2 with rfl | rfl
      · exact hsp.2.2.2.2 e₁ h1' hv1
      · exact Finset.disjoint_left.mp hPQ hsp.1 (hMqq_Q j e₁ h1' hv1)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h1'
      have hkj : qpList[k].1 = j := (Finset.mem_filter.mp hk).2
      have hsp := hqp_mem qpList[k] (List.getElem_mem k.2)
      rw [hkj] at hsp
      refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
      simp [edgeQP] at hv1; rcases hv1 with rfl | rfl
      · exact hsp.2.2.2.2 e₂ h2' hv2
      · exact Finset.disjoint_left.mp hPQ hsp.1 (hMqq_Q j e₂ h2' hv2)
    · obtain ⟨k₁, hk1, rfl⟩ := Finset.mem_image.mp h1'
      obtain ⟨k₂, hk2, rfl⟩ := Finset.mem_image.mp h2'
      have hne_k : k₁ ≠ k₂ := fun h => hne (h ▸ rfl)
      have hcj : qpList[k₁].1 = qpList[k₂].1 := (Finset.mem_filter.mp hk1).2.trans (Finset.mem_filter.mp hk2).2.symm
      have hdj_qp : qpList[k₁].2.1 ≠ qpList[k₂].2.1 ∧ qpList[k₁].2.2 ≠ qpList[k₂].2.2 := by
        rcases Nat.lt_or_gt_of_ne (fun h => hne_k (Fin.ext h)) with hlt | hgt
        · exact (hqp_pw k₁ k₂ hlt).2 hcj
        · have h := (hqp_pw k₂ k₁ hgt).2 hcj.symm; exact ⟨h.1.symm, h.2.symm⟩
      have hp1 := (hqp_mem qpList[k₁] (List.getElem_mem k₁.2)).1
      have hp2 := (hqp_mem qpList[k₂] (List.getElem_mem k₂.2)).1
      refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
      simp [edgeQP] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · exact hdj_qp.1 (qOrd.injective (Subtype.ext h))
      · exact hP_ne_Q _ hp2 _ (qOrd _).2 h.symm
      · exact hP_ne_Q _ hp1 _ (qOrd _).2 h
      · exact hdj_qp.2 h
  · intro j₁ j₂ hne
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    rcases Finset.mem_union.mp h1 with h1' | h1' <;> rcases Finset.mem_union.mp h2 with h2' | h2'
    · exact Finset.disjoint_left.mp (hMqq_dj j₁ j₂ hne) h1' h2'
    · exact Finset.disjoint_right.mp (hMqp_disj_Mqq j₂ j₁) h1' h2'
    · exact Finset.disjoint_left.mp (hMqp_disj_Mqq j₁ j₂) h1' h2'
    · obtain ⟨k₁, hk1, rfl⟩ := Finset.mem_image.mp h1'
      obtain ⟨k₂, hk2, heq⟩ := Finset.mem_image.mp h2'
      have hne_k : k₁ ≠ k₂ := fun h => hne ((Finset.mem_filter.mp hk1).2.symm.trans (h ▸ (Finset.mem_filter.mp hk2).2))
      have hp1 := (hqp_mem qpList[k₁] (List.getElem_mem k₁.2)).1
      have hp2 := (hqp_mem qpList[k₂] (List.getElem_mem k₂.2)).1
      have hpair := hpair_qp_eq _ _ _ _ hp1 hp2 heq.symm
      rcases Nat.lt_or_gt_of_ne (fun h => hne_k (Fin.ext h)) with hlt | hgt
      · rcases (hqp_pw k₁ k₂ hlt).1 with h | h; exact h hpair.1; exact h hpair.2
      · rcases (hqp_pw k₂ k₁ hgt).1 with h | h; exact h hpair.1.symm; exact h hpair.2.symm
  · intro j p hpP
    constructor
    · rintro ⟨e, heM, hpe⟩
      rcases Finset.mem_union.mp heM with heQ | heP
      · exact (Finset.disjoint_left.mp hPQ hpP (hMqq_Q j e heQ hpe)).elim
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp heP
        simp [edgeQP] at hpe
        rcases hpe with h | h
        · exact (hP_ne_Q p hpP _ (qOrd _).2 h).elim
        · exact ⟨qpList[k], List.getElem_mem k.2, (Finset.mem_filter.mp hk).2, h.symm⟩
    · rintro ⟨t, ht, htj, rfl⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ht
      refine ⟨edgeQP qpList[idx], Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htj⟩, rfl⟩), by simp [edgeQP]⟩
  · intro t ht
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ht
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
  · intro q p hpP
    constructor
    · intro hm
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hm
      rcases Finset.mem_union.mp hj with heQ | heP
      · exact (Finset.disjoint_left.mp hPQ hpP (hMqq_Q j _ heQ (by simp))).elim
      · obtain ⟨k, _, heq⟩ := Finset.mem_image.mp heP
        have hpk := (hqp_mem qpList[k] (List.getElem_mem k.2)).1
        have hpair := hpair_qp_eq _ _ _ _ hpk hpP heq
        exact ⟨qpList[k], List.getElem_mem k.2, hpair.1, hpair.2⟩
    · rintro ⟨t, ht, rfl, rfl⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ht
      exact Finset.mem_biUnion.mpr ⟨qpList[idx].1, Finset.mem_univ _,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)⟩



/-- Shared Fano N06 unpacking dispatch for H1 (|extra|=4, K_4) and H2 (|extra|=3 or disjoint pair). -/
lemma unpack_fano_N06_dispatch (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hW12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12)
    (u : Fin 13) (P Q : Finset (Fin 13)) (eP : Fin 7 ≃ P) (B : Fin 7 → Finset (Fin 13))
    (hu_notW : u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (hW : (L.filter fun b => 3 ≤ b.card).biUnion id = P ∪ Q)
    (hPQ : Disjoint P Q) (hP7 : P.card = 7) (hQ5 : Q.card = 5)
    (hBL3 : ∀ c : Fin 7, B c ∈ L.filter fun b => 3 ≤ b.card)
    (hBinj : Function.Injective B)
    (hBP : ∀ c : Fin 7, B c ∩ P = {(eP c : Fin 13), (eP (c + 1) : Fin 13), (eP (c + 3) : Fin 13)})
    (hBQ : ∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → Disjoint (B c₁ ∩ Q) (B c₂ ∩ Q))
    (hcost : 3 * (∑ c : Fin 7, (B c ∩ Q).card) +
      ∑ b ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B, (b.card * (b.card - 1) / 2 - 1) ≤ 9)
    (hno2 : ¬ ∃ cex : ↑((L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B) → Fin 2,
      ∀ A B', A ≠ B' → (A.1 ∩ B'.1).Nonempty → cex A ≠ cex B')
    {Goal : Prop}
    (hK4_cont :
      ((L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B).card = 4 →
      (∀ X ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B,
        ∀ Y ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B, X ≠ Y → (X ∩ Y).Nonempty) →
      (∑ c : Fin 7, (B c ∩ Q).card) = 0 →
      ∀ (qOrd : Fin 5 ≃ Q) (p1 p2 : Fin 7), p1 ≠ p2 →
      ∀ (N06 : Fin 7 → Finset (Finset (Fin 13))),
        (∀ c : Fin 7, N06 c ⊆ L.filter fun e => e.card = 2) →
        (∀ c : Fin 7, ∀ e ∈ N06 c, Disjoint e (B c)) →
        (∀ c : Fin 7, ∀ e₁ ∈ N06 c, ∀ e₂ ∈ N06 c, e₁ ≠ e₂ → Disjoint e₁ e₂) →
        (∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → Disjoint (N06 c₁) (N06 c₂)) →
        (∀ q ∈ Q, ({u, q} : Finset (Fin 13)) ∉ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06) →
        ({u, (eP p1 : Fin 13)} : Finset (Fin 13)) ∉ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06 →
        ({u, (eP p2 : Fin 13)} : Finset (Fin 13)) ∉ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06 →
        (∀ p : Fin 7, p ≠ p1 → p ≠ p2 → ({u, (eP p : Fin 13)} : Finset (Fin 13)) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06) →
        ({(qOrd 0 : Fin 13), (qOrd 1 : Fin 13)} : Finset (Fin 13)) ∉ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06 →
        ({(qOrd 0 : Fin 13), (qOrd 2 : Fin 13)} : Finset (Fin 13)) ∉ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06 →
        (∀ (a b : Fin 5), a.1 < b.1 → (a.1, b.1) ≠ (0, 1) → (a.1, b.1) ≠ (0, 2) →
          ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) ∈ L.filter (fun e => e.card = 2) →
          ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06) →
        (∀ X ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B,
          (qOrd 0 : Fin 13) ∈ X → ¬ (X ∩ Q ⊆ {(qOrd 0 : Fin 13), (qOrd 1 : Fin 13), (qOrd 2 : Fin 13)})) →
        (∀ p : Fin 7, (Q.filter fun q => ({q, (eP p : Fin 13)} : Finset (Fin 13)) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06).card ≤
          if p = p1 ∨ p = p2 then 2 else 1) →
        (∀ k : Fin 5, (P.filter fun p => ({(qOrd k : Fin 13), p} : Finset (Fin 13)) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06).card ≤
          if k = 0 then 3 else if k = 1 ∨ k = 2 then 2 else 1) →
        (∀ q ∈ Q, (((L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B).filter fun X => (qOrd 0 : Fin 13) ∈ X).card ≤
          (((L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B).filter fun X => q ∈ X).card) →
        ((({(qOrd 1 : Fin 13), (eP p1 : Fin 13)} : Finset (Fin 13)) ∉ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06 →
            (Q.filter fun q => ({q, (eP p1 : Fin 13)} : Finset (Fin 13)) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06).card ≤ 1) ∧
          (({(qOrd 2 : Fin 13), (eP p2 : Fin 13)} : Finset (Fin 13)) ∉ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06 →
            (Q.filter fun q => ({q, (eP p2 : Fin 13)} : Finset (Fin 13)) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06).card ≤ 1) ∧
          ((P.filter fun p => ({(qOrd 1 : Fin 13), p} : Finset (Fin 13)) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06).card ≥ 2 →
            ({(qOrd 1 : Fin 13), (eP p1 : Fin 13)} : Finset (Fin 13)) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06) ∧
          ((P.filter fun p => ({(qOrd 2 : Fin 13), p} : Finset (Fin 13)) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06).card ≥ 2 →
            ({(qOrd 2 : Fin 13), (eP p2 : Fin 13)} : Finset (Fin 13)) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06)) →
        (∀ X ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B, X.card = 3) →
        Goal)
    (h3col_cont :
      ¬ (((L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B).card = 4 ∧
        (∀ X ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B,
          ∀ Y ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B, X ≠ Y → (X ∩ Y).Nonempty)) →
      (∑ c : Fin 7, (B c ∩ Q).card) ≤ 1 →
      ∀ (qOrd : Fin 5 ≃ Q) (p1 p2 : Fin 7), p1 ≠ p2 →
      ∀ (N06 : Fin 7 → Finset (Finset (Fin 13))),
        (∀ c : Fin 7, N06 c ⊆ L.filter fun e => e.card = 2) →
        (∀ c : Fin 7, ∀ e ∈ N06 c, Disjoint e (B c)) →
        (∀ c : Fin 7, ∀ e₁ ∈ N06 c, ∀ e₂ ∈ N06 c, e₁ ≠ e₂ → Disjoint e₁ e₂) →
        (∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → Disjoint (N06 c₁) (N06 c₂)) →
        (∀ q ∈ Q, ({u, q} : Finset (Fin 13)) ∉ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06) →
        ({u, (eP p1 : Fin 13)} : Finset (Fin 13)) ∉ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06 →
        ({u, (eP p2 : Fin 13)} : Finset (Fin 13)) ∉ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06 →
        (∀ p : Fin 7, p ≠ p1 → p ≠ p2 → ({u, (eP p : Fin 13)} : Finset (Fin 13)) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06) →
        ({(qOrd 0 : Fin 13), (qOrd 1 : Fin 13)} : Finset (Fin 13)) ∉ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06 →
        ({(qOrd 0 : Fin 13), (qOrd 2 : Fin 13)} : Finset (Fin 13)) ∉ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06 →
        (∀ (a b : Fin 5), a.1 < b.1 → (a.1, b.1) ≠ (0, 1) → (a.1, b.1) ≠ (0, 2) →
          ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) ∈ L.filter (fun e => e.card = 2) →
          ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06) →
        (∀ X ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B,
          (qOrd 0 : Fin 13) ∈ X → ¬ (X ∩ Q ⊆ {(qOrd 0 : Fin 13), (qOrd 1 : Fin 13), (qOrd 2 : Fin 13)})) →
        (∀ q ∈ Q, (∀ c : Fin 7, q ∉ B c) →
          (((L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B).filter fun X => (qOrd 0 : Fin 13) ∈ X).card ≤
          (((L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B).filter fun X => q ∈ X).card) →
        ((∃ (exc : Fin 7 → ℕ),
            (∑ p : Fin 7, exc p ≤ ∑ c : Fin 7, (B c ∩ Q).card) ∧
            (∀ p : Fin 7, (Q.filter fun q => ({q, (eP p : Fin 13)} : Finset (Fin 13)) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06).card ≤
              (if p = p1 ∨ p = p2 then 2 else 1) + exc p) ∧
            (∀ k : Fin 5, (P.filter fun p => ({(qOrd k : Fin 13), p} : Finset (Fin 13)) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06).card ≤
              if k = 0 then 3 else 2) ∧
            ((L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B).card = 3 ∧
            (3 * (∑ c : Fin 7, (B c ∩ Q).card) +
              ∑ b ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B, (b.card * (b.card - 1) / 2 - 1) ≤ 9) ∧
            (∀ X ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B,
              ∀ Y ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B, X ≠ Y → (X ∩ Y).Nonempty)) ∨
         ((∑ c : Fin 7, (B c ∩ Q).card) = 0 ∧
            (∀ p : Fin 7, (Q.filter fun q => ({q, (eP p : Fin 13)} : Finset (Fin 13)) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06).card ≤
              if p = p1 ∨ p = p2 then 2 else 1) ∧
            (∀ k : Fin 5, (P.filter fun p => ({(qOrd k : Fin 13), p} : Finset (Fin 13)) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06).card ≤
              if k = 0 then 3 else if k = 1 ∨ k = 2 then 2 else 1) ∧
            ((L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B).card = 4 ∧
            (∀ X ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B, X.card = 3) ∧
            (∃ X2 ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B,
              ∃ X3 ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B, X2 ≠ X3 ∧ Disjoint X2 X3))) →
        Goal) :
    Goal := by
  set L3s := L.filter fun b => 3 ≤ b.card
  set extra := L3s \ Finset.univ.image B
  set Etot := ∑ c : Fin 7, (B c ∩ Q).card
  have hcost_ge2 : ∀ X ∈ extra, 2 ≤ X.card * (X.card - 1) / 2 - 1 := fun X hX => by
    have h3 : 3 ≤ X.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hX).1).2
    have : 6 ≤ X.card * (X.card - 1) := Nat.mul_le_mul h3 (by omega : 2 ≤ X.card - 1); omega
  have h2ex : 3 * Etot + 2 * extra.card ≤ 9 := by
    have hsum : 2 * extra.card ≤ ∑ X ∈ extra, (X.card * (X.card - 1) / 2 - 1) := by
      have := Finset.sum_le_sum hcost_ge2; simp [mul_comm] at this; exact this
    omega
  have hex_ge3 : 3 ≤ extra.card := by
    by_contra hlt; push Not at hlt
    apply hno2
    by_cases h0 : extra.card = 0
    · exact ⟨fun X => (Finset.notMem_empty X.1 ((Finset.ext_iff.mp (Finset.card_eq_zero.mp h0) X.1).mp X.2)).elim,
        fun A => (Finset.notMem_empty A.1 ((Finset.ext_iff.mp (Finset.card_eq_zero.mp h0) A.1).mp A.2)).elim⟩
    · by_cases h1' : extra.card = 1
      · obtain ⟨X0, hX0⟩ := Finset.card_eq_one.mp h1'
        refine ⟨fun _ => 0, fun A B' hne _ => ?_⟩
        have hA : A.1 = X0 := Finset.mem_singleton.mp ((Finset.ext_iff.mp hX0 A.1).mp A.2)
        have hB : B'.1 = X0 := Finset.mem_singleton.mp ((Finset.ext_iff.mp hX0 B'.1).mp B'.2)
        exact (hne (Subtype.ext (hA.trans hB.symm))).elim
      · have h2' : extra.card = 2 := by omega
        obtain ⟨X0, X1, h01, hXeq⟩ := Finset.card_eq_two.mp h2'
        refine ⟨fun X => if X.1 = X0 then 0 else 1, fun A B' hne _ => ?_⟩
        have hA : A.1 = X0 ∨ A.1 = X1 := by
          have h : A.1 ∈ ({X0, X1} : Finset (Finset (Fin 13))) := (Finset.ext_iff.mp hXeq A.1).mp A.2
          simpa using h
        have hB : B'.1 = X0 ∨ B'.1 = X1 := by
          have h : B'.1 ∈ ({X0, X1} : Finset (Finset (Fin 13))) := (Finset.ext_iff.mp hXeq B'.1).mp B'.2
          simpa using h
        rcases hA with hA | hA <;> rcases hB with hB | hB
        · exact (hne (Subtype.ext (hA.trans hB.symm))).elim
        · simp [hA, hB, h01.symm]
        · simp [hA, hB, h01.symm]
        · exact (hne (Subtype.ext (hA.trans hB.symm))).elim
  have hEt_le1 : Etot ≤ 1 := by omega
  have hex_34 : extra.card = 3 ∨ extra.card = 4 := by omega
  obtain ⟨qOrd0, i1, i2, p1, p2, N06, hi12, hp12, hN06_sub, hN06_B, hN06_m, hN06_dj,
    hu_Q_used, hu_p1_used, hu_p2_used, hu_otherP, hmiss1_0, hmiss2_0, h_avoid_0, _, _,
    ⟨exc13, hexc13_sum, hP_remW_0⟩, hRP06_0, _, hdex0_min_0, hRP06_other1_0, hp12_no_edge_0, hrem06_qq_0⟩ :=
    exists_fano_N06 L hsize hlin hcov u P Q eP B hu_notW hW hPQ hP7 hQ5 hBL3 hBinj hBP hBQ hcost
  obtain ⟨qOrd, hq0_eq, hq1_eq, hq2_eq⟩ := exists_reindexed_qOrd qOrd0 i1 i2 hi12
  set rem06 := (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N06
  have hu_Q : ∀ q ∈ Q, ({u, q} : Finset (Fin 13)) ∉ rem06 := fun q hq hm => (Finset.mem_sdiff.mp hm).2 (hu_Q_used q hq)
  have hu_p1 : ({u, (eP p1 : Fin 13)} : Finset (Fin 13)) ∉ rem06 := fun hm => (Finset.mem_sdiff.mp hm).2 hu_p1_used
  have hu_p2 : ({u, (eP p2 : Fin 13)} : Finset (Fin 13)) ∉ rem06 := fun hm => (Finset.mem_sdiff.mp hm).2 hu_p2_used
  have hmiss01 : ({(qOrd 0 : Fin 13), (qOrd 1 : Fin 13)} : Finset (Fin 13)) ∉ rem06 := by rw [hq0_eq, hq1_eq]; exact hmiss1_0
  have hmiss02 : ({(qOrd 0 : Fin 13), (qOrd 2 : Fin 13)} : Finset (Fin 13)) ∉ rem06 := by rw [hq0_eq, hq2_eq]; exact hmiss2_0
  have h_avoid12 : ∀ X ∈ extra, (qOrd 0 : Fin 13) ∈ X → ¬ (X ∩ Q ⊆ {(qOrd 0 : Fin 13), (qOrd 1 : Fin 13), (qOrd 2 : Fin 13)}) := by
    rw [hq0_eq, hq1_eq, hq2_eq]; exact h_avoid_0
  have hrem06_qq : ∀ (a b : Fin 5), a.1 < b.1 → (a.1, b.1) ≠ (0, 1) → (a.1, b.1) ≠ (0, 2) →
      ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) ∈ L.filter (fun e => e.card = 2) →
      ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) ∈ rem06 := fun a b hab h01 h02 hL2 => by
    let a0 := qOrd0.symm (qOrd a); let b0 := qOrd0.symm (qOrd b)
    have ha0 : (qOrd0 a0 : Fin 13) = (qOrd a : Fin 13) := by simp [a0]
    have hb0 : (qOrd0 b0 : Fin 13) = (qOrd b : Fin 13) := by simp [b0]
    have hab_ne : a0 ≠ b0 := fun h => by
      have : qOrd a = qOrd b := qOrd0.symm.injective h
      have := congrArg Fin.val (qOrd.injective this); omega
    have hpair_ne : ∀ (c : Fin 5), (a.1, b.1) ≠ (0, c.1) → c.1 ≠ 0 →
        ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) ≠ {(qOrd 0 : Fin 13), (qOrd c : Fin 13)} := fun c hne hc0 heq => by
      have h1' : (qOrd a : Fin 13) ∈ ({(qOrd 0 : Fin 13), (qOrd c : Fin 13)} : Finset (Fin 13)) := heq ▸ (by simp : (qOrd a : Fin 13) ∈ ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)))
      have h2' : (qOrd b : Fin 13) ∈ ({(qOrd 0 : Fin 13), (qOrd c : Fin 13)} : Finset (Fin 13)) := heq ▸ (by simp : (qOrd b : Fin 13) ∈ ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)))
      simp at h1' h2'
      rcases h1' with ha | ha <;> rcases h2' with hb | hb
      · have := congrArg Fin.val ha; have := congrArg Fin.val hb; omega
      · exact hne (Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb))
      · have := congrArg Fin.val ha; have := congrArg Fin.val hb; omega
      · have := congrArg Fin.val ha; have := congrArg Fin.val hb; omega
    have hne1 : ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) ≠ {(qOrd0 0 : Fin 13), (qOrd0 i1.succ : Fin 13)} := by
      rw [← hq0_eq, ← hq1_eq]; exact hpair_ne 1 h01 (by decide)
    have hne2 : ({(qOrd a : Fin 13), (qOrd b : Fin 13)} : Finset (Fin 13)) ≠ {(qOrd0 0 : Fin 13), (qOrd0 i2.succ : Fin 13)} := by
      rw [← hq0_eq, ← hq2_eq]; exact hpair_ne 2 h02 (by decide)
    rcases Nat.lt_or_gt_of_ne (fun h => hab_ne (Fin.ext h)) with hlt | hgt
    · rw [← ha0, ← hb0] at hne1 hne2 hL2 ⊢; exact hrem06_qq_0 a0 b0 hlt hne1 hne2 hL2
    · rw [Finset.pair_comm, ← ha0, ← hb0] at hne1 hne2 hL2 ⊢; exact hrem06_qq_0 b0 a0 hgt hne1 hne2 hL2
  have hP_W_exc : ∀ p : Fin 7, (Q.filter fun q => ({q, (eP p : Fin 13)} : Finset (Fin 13)) ∈ rem06).card ≤
      (if p = p1 ∨ p = p2 then 2 else 1) + exc13 (eP p) := fun p => by
    rw [← (card_P_edges_split L hlin u P Q eP B hu_notW hW hW12 hBL3 hBP rem06 Finset.sdiff_subset (eP p : Fin 13) (eP p).2).1]
    exact hP_remW_0 p
  have hexc_sum_fin : ∑ p : Fin 7, exc13 (eP p) ≤ Etot := by
    have heq : ∑ p : Fin 7, exc13 (eP p) = ∑ v ∈ P, exc13 v :=
      Finset.sum_bij (fun p _ => (eP p : Fin 13)) (fun p _ => (eP p).2)
        (fun a _ b _ h => eP.injective (Subtype.ext h))
        (fun v hv => ⟨eP.symm ⟨v, hv⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
    rw [heq]; exact hexc13_sum
  have hRP06_2 : ∀ k : Fin 5, (P.filter fun p => ({(qOrd k : Fin 13), p} : Finset (Fin 13)) ∈ rem06).card ≤
      if k = 0 then 3 else 2 := fun k => by
    have h := hRP06_0 (qOrd k : Fin 13) (qOrd k).2
    by_cases hk0 : k = 0
    · subst hk0; rw [hq0_eq, if_pos rfl] at h; rw [if_pos rfl, hq0_eq]; exact h
    · have hne : (qOrd k : Fin 13) ≠ (qOrd0 0 : Fin 13) := fun heq => hk0 (qOrd.injective (Subtype.ext (heq.trans (congrArg Subtype.val hq0_eq.symm))))
      rw [if_neg hne] at h; rw [if_neg hk0]; exact h
  have hdex0_min : ∀ q ∈ Q, (∀ c : Fin 7, q ∉ B c) →
      (extra.filter fun X => (qOrd 0 : Fin 13) ∈ X).card ≤ (extra.filter fun X => q ∈ X).card := by
    rw [hq0_eq]; exact hdex0_min_0
  rcases hex_34 with hex3 | hex4
  · have hex_K3 : ∀ X ∈ extra, ∀ Y ∈ extra, X ≠ Y → (X ∩ Y).Nonempty := fun X hX Y hY hne => by
      by_contra hnot
      have hdj : Disjoint X Y := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
      apply hno2
      refine ⟨fun A => if A.1 = X ∨ A.1 = Y then 0 else 1, fun A B' hAB hneI heq => ?_⟩
      by_cases hA : A.1 = X ∨ A.1 = Y <;> by_cases hB : B'.1 = X ∨ B'.1 = Y
      · rcases hA with hA | hA <;> rcases hB with hB | hB
        · exact hAB (Subtype.ext (hA.trans hB.symm))
        · rw [hA, hB] at hneI; exact Finset.not_disjoint_iff_nonempty_inter.mpr hneI hdj
        · rw [hA, hB] at hneI; exact Finset.not_disjoint_iff_nonempty_inter.mpr hneI hdj.symm
        · exact hAB (Subtype.ext (hA.trans hB.symm))
      · simp [hA, hB] at heq
      · simp [hA, hB] at heq
      · have h1' : ((extra.erase X).erase Y).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hY⟩), Finset.card_erase_of_mem hX, hex3]
        have hAm : A.1 ∈ (extra.erase X).erase Y := Finset.mem_erase.mpr ⟨fun h => hA (Or.inr h), Finset.mem_erase.mpr ⟨fun h => hA (Or.inl h), A.2⟩⟩
        have hBm : B'.1 ∈ (extra.erase X).erase Y := Finset.mem_erase.mpr ⟨fun h => hB (Or.inr h), Finset.mem_erase.mpr ⟨fun h => hB (Or.inl h), B'.2⟩⟩
        exact hAB (Subtype.ext (Finset.card_le_one.mp h1'.le A.1 hAm B'.1 hBm))
    exact h3col_cont (fun h => by omega) hEt_le1
      qOrd p1 p2 hp12 N06 hN06_sub hN06_B hN06_m hN06_dj hu_Q hu_p1 hu_p2 hu_otherP hmiss01 hmiss02 hrem06_qq
      h_avoid12 hdex0_min (Or.inl ⟨fun p => exc13 (eP p), hexc_sum_fin, hP_W_exc, hRP06_2, hex3, hcost, hex_K3⟩)
  · have hEt0 : Etot = 0 := by omega
    have hex_card3 : ∀ X ∈ extra, X.card = 3 := fun X hX => by
      by_contra hne3
      have hge3 : 3 ≤ X.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hX).1).2
      have hge4 : 4 ≤ X.card := by omega
      have hX5 : 5 ≤ X.card * (X.card - 1) / 2 - 1 := by have : 12 ≤ X.card * (X.card - 1) := Nat.mul_le_mul hge4 (by omega : 3 ≤ X.card - 1); omega
      have hrest : 2 * (extra.erase X).card ≤ ∑ Y ∈ extra.erase X, (Y.card * (Y.card - 1) / 2 - 1) := by
        have := Finset.sum_le_sum (s := extra.erase X) fun Y hY => hcost_ge2 Y (Finset.mem_of_mem_erase hY); simp [mul_comm] at this; exact this
      have hsp := Finset.add_sum_erase extra (fun Y => Y.card * (Y.card - 1) / 2 - 1) hX
      rw [Finset.card_erase_of_mem hX, hex4] at hrest; omega
    have hP_W_le : ∀ p : Fin 7, (Q.filter fun q => ({q, (eP p : Fin 13)} : Finset (Fin 13)) ∈ rem06).card ≤
        if p = p1 ∨ p = p2 then 2 else 1 := fun p => by
      have h0 : exc13 (eP p) = 0 := by
        have := Finset.single_le_sum (f := fun p' : Fin 7 => exc13 (eP p')) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
        omega
      have h := hP_W_exc p; rw [h0, add_zero] at h; exact h
    have hRP06_et0 : ∀ k : Fin 5, (P.filter fun p => ({(qOrd k : Fin 13), p} : Finset (Fin 13)) ∈ rem06).card ≤
        if k = 0 then 3 else if k = 1 ∨ k = 2 then 2 else 1 := fun k => by
      by_cases hk0 : k = 0
      · subst hk0; simpa using hRP06_2 0
      · by_cases hk12 : k = 1 ∨ k = 2
        · rw [if_neg hk0, if_pos hk12]; have := hRP06_2 k; rw [if_neg hk0] at this; exact this
        · rw [if_neg hk0, if_neg hk12]
          let j0 := qOrd0.symm (qOrd k)
          have hj0_eq : (qOrd0 j0 : Fin 13) = (qOrd k : Fin 13) := by simp [j0]
          have hj0_ne0 : j0 ≠ 0 := fun h => hk0 (qOrd.injective (Subtype.ext (hj0_eq.symm.trans (by rw [h, ← hq0_eq]))))
          obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hj0_ne0
          rw [← hj] at hj0_eq
          have hj1 : j ≠ i1 := fun h => hk12 (Or.inl (qOrd.injective (Subtype.ext (hj0_eq.symm.trans (by rw [h, ← hq1_eq])))))
          have hj2 : j ≠ i2 := fun h => hk12 (Or.inr (qOrd.injective (Subtype.ext (hj0_eq.symm.trans (by rw [h, ← hq2_eq])))))
          rw [← hj0_eq]; exact hRP06_other1_0 hEt0 j hj1 hj2
    have hdex0_all : ∀ q ∈ Q, (extra.filter fun X => (qOrd 0 : Fin 13) ∈ X).card ≤ (extra.filter fun X => q ∈ X).card := fun q hq =>
      hdex0_min q hq fun c hc => by
        have hpos : 0 < (B c ∩ Q).card := Finset.card_pos.mpr ⟨q, Finset.mem_inter.mpr ⟨hc, hq⟩⟩
        have hle := Finset.single_le_sum (f := fun c' : Fin 7 => (B c' ∩ Q).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
        omega
    by_cases hdisj : ∃ X2 ∈ extra, ∃ X3 ∈ extra, X2 ≠ X3 ∧ Disjoint X2 X3
    · exact h3col_cont (fun ⟨_, hK4⟩ => by
          obtain ⟨X2, hX2, X3, hX3, hne, hdj⟩ := hdisj
          exact Finset.not_disjoint_iff_nonempty_inter.mpr (hK4 X2 hX2 X3 hX3 hne) hdj) hEt_le1
        qOrd p1 p2 hp12 N06 hN06_sub hN06_B hN06_m hN06_dj hu_Q hu_p1 hu_p2 hu_otherP hmiss01 hmiss02 hrem06_qq
        h_avoid12 hdex0_min (Or.inr ⟨hEt0, hP_W_le, hRP06_et0, hex4, hex_card3, hdisj⟩)
    · push Not at hdisj
      have hex_K4 : ∀ X ∈ extra, ∀ Y ∈ extra, X ≠ Y → (X ∩ Y).Nonempty := fun X hX Y hY hne =>
        Finset.not_disjoint_iff_nonempty_inter.mp (hdisj X hX Y hY hne)
      have hp12_props :
          (({(qOrd 1 : Fin 13), (eP p1 : Fin 13)} : Finset (Fin 13)) ∉ rem06 →
            (Q.filter fun q => ({q, (eP p1 : Fin 13)} : Finset (Fin 13)) ∈ rem06).card ≤ 1) ∧
          (({(qOrd 2 : Fin 13), (eP p2 : Fin 13)} : Finset (Fin 13)) ∉ rem06 →
            (Q.filter fun q => ({q, (eP p2 : Fin 13)} : Finset (Fin 13)) ∈ rem06).card ≤ 1) ∧
          ((P.filter fun p => ({(qOrd 1 : Fin 13), p} : Finset (Fin 13)) ∈ rem06).card ≥ 2 →
            ({(qOrd 1 : Fin 13), (eP p1 : Fin 13)} : Finset (Fin 13)) ∈ rem06) ∧
          ((P.filter fun p => ({(qOrd 2 : Fin 13), p} : Finset (Fin 13)) ∈ rem06).card ≥ 2 →
            ({(qOrd 2 : Fin 13), (eP p2 : Fin 13)} : Finset (Fin 13)) ∈ rem06) := by
        have hp := hp12_no_edge_0 hEt0
        rw [hq1_eq, hq2_eq]
        refine ⟨fun h => ?_, fun h => ?_, hp.2.2.1, hp.2.2.2⟩
        · rw [← (card_P_edges_split L hlin u P Q eP B hu_notW hW hW12 hBL3 hBP rem06 Finset.sdiff_subset (eP p1 : Fin 13) (eP p1).2).1]; exact hp.1 h
        · rw [← (card_P_edges_split L hlin u P Q eP B hu_notW hW hW12 hBL3 hBP rem06 Finset.sdiff_subset (eP p2 : Fin 13) (eP p2).2).1]; exact hp.2.1 h
      exact hK4_cont hex4 hex_K4 hEt0
        qOrd p1 p2 hp12 N06 hN06_sub hN06_B hN06_m hN06_dj hu_Q hu_p1 hu_p2 hu_otherP hmiss01 hmiss02 hrem06_qq
        h_avoid12 hP_W_le hRP06_et0 hdex0_all hp12_props hex_card3


end E19N13H3H2R1H2Core

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- H1: Fano core with `|extra| = 4` pairwise intersecting (`K_4`, `r = 4`). -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    let L3 := L.filter fun b => 3 ≤ b.card
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (L3.biUnion id).card = 12 →
    ∀ (u : Fin 13) (P Q : Finset (Fin 13)) (eP : Fin 7 ≃ P) (B : Fin 7 → Finset (Fin 13)),
      let ex := L3 \ Finset.univ.image B
      u ∉ L3.biUnion id → L3.biUnion id = P ∪ Q → Disjoint P Q → P.card = 7 → Q.card = 5 →
      (∀ c : Fin 7, B c ∈ L3) → Function.Injective B →
      (∀ c : Fin 7, B c ∩ P = {(eP c : Fin 13), (eP (c + 1) : Fin 13), (eP (c + 3) : Fin 13)}) →
      (∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → Disjoint (B c₁ ∩ Q) (B c₂ ∩ Q)) →
      3 * (∑ c : Fin 7, (B c ∩ Q).card) + ∑ b ∈ ex, (b.card * (b.card - 1) / 2 - 1) ≤ 9 →
      (¬ ∃ cex : ↑ex → Fin 2, ∀ A B', A ≠ B' → (A.1 ∩ B'.1).Nonempty → cex A ≠ cex B') →
      ex.card = 4 →
      (∀ X ∈ ex, ∀ Y ∈ ex, X ≠ Y → (X ∩ Y).Nonempty) →
      ∃ c : L → Fin 13, ∀ A B' : L, A ≠ B' → (A.val ∩ B'.val).Nonempty → c A ≠ c B'

/-- H2: Fano core with `extra` not a 4-clique (`|extra| = 3` or `|extra| = 4` with a disjoint pair). -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    let L3 := L.filter fun b => 3 ≤ b.card
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (L3.biUnion id).card = 12 →
    ∀ (u : Fin 13) (P Q : Finset (Fin 13)) (eP : Fin 7 ≃ P) (B : Fin 7 → Finset (Fin 13)),
      let ex := L3 \ Finset.univ.image B
      u ∉ L3.biUnion id → L3.biUnion id = P ∪ Q → Disjoint P Q → P.card = 7 → Q.card = 5 →
      (∀ c : Fin 7, B c ∈ L3) → Function.Injective B →
      (∀ c : Fin 7, B c ∩ P = {(eP c : Fin 13), (eP (c + 1) : Fin 13), (eP (c + 3) : Fin 13)}) →
      (∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → Disjoint (B c₁ ∩ Q) (B c₂ ∩ Q)) →
      3 * (∑ c : Fin 7, (B c ∩ Q).card) + ∑ b ∈ ex, (b.card * (b.card - 1) / 2 - 1) ≤ 9 →
      (¬ ∃ cex : ↑ex → Fin 2, ∀ A B', A ≠ B' → (A.1 ∩ B'.1).Nonempty → cex A ≠ cex B') →
      ¬ (ex.card = 4 ∧ ∀ X ∈ ex, ∀ Y ∈ ex, X ≠ Y → (X ∩ Y).Nonempty) →
      ∃ c : L → Fin 13, ∀ A B' : L, A ≠ B' → (A.val ∩ B'.val).Nonempty → c A ≠ c B'

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 L hsize hlin hcov _ _ hW12 u P Q eP B hu_notW hW hPQ hP7 hQ5 hBL3 hBinj hBP hBQ hcost _ hno2
  by_cases hK4 : ((L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B).card = 4 ∧
      ∀ X ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B,
        ∀ Y ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B, X ≠ Y → (X ∩ Y).Nonempty
  · exact h1 L hsize hlin hcov hW12 u P Q eP B hu_notW hW hPQ hP7 hQ5 hBL3 hBinj hBP hBQ hcost hno2 hK4.1 hK4.2
  · exact h2 L hsize hlin hcov hW12 u P Q eP B hu_notW hW hPQ hP7 hQ5 hBL3 hBinj hBP hBQ hcost hno2 hK4

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
