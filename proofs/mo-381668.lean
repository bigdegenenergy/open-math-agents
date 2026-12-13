import OMAStatements.S_mo_381668
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open OMA.S_mo_381668
open scoped BigOperators

namespace OMA.P_mo_381668

/-! Section 1: Basic Simplex, Sums, and Combinatorics -/

lemma simplex_ext {q : Nat} {s t : Simplex q} (h : s.verts = t.verts) : s = t := by
  cases s; cases t; cases h; rfl

lemma simplex_verts_ge {q : Nat} (s : Simplex q) : ∀ i : Fin (q + 1), i.val ≤ (s.verts i).val := by
  have key : ∀ n : Nat, ∀ hn : n < q + 1, n ≤ (s.verts ⟨n, hn⟩).val := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := s.strictMono ⟨n, by omega⟩ ⟨n + 1, hn⟩ (by simp)
      omega
  intro i
  exact key i.val i.isLt

lemma simplex_verts_le {q : Nat} (s : Simplex q) (i : Fin (q + 1)) :
    (s.verts i).val + (q - i.val) ≤ 5 := by
  have key : ∀ d : Nat, ∀ j : Nat, ∀ hj : j < q + 1, q - j = d → (s.verts ⟨j, hj⟩).val + d ≤ 5 := by
    intro d
    induction d with
    | zero =>
      intro j hj _
      have := (s.verts ⟨j, hj⟩).isLt
      omega
    | succ d ih =>
      intro j hj hjd
      have hj1 : j + 1 < q + 1 := by omega
      have h1 := ih (j + 1) hj1 (by omega)
      have h2 := s.strictMono ⟨j, hj⟩ ⟨j + 1, hj1⟩ (by simp)
      omega
  exact key (q - i.val) i.val i.isLt rfl

lemma simplex_isEmpty_of_ge_6 {q : Nat} (hq : 6 ≤ q) : IsEmpty (Simplex q) := by
  refine ⟨fun s => ?_⟩
  have h := simplex_verts_ge s ⟨6, by omega⟩
  have h2 := (s.verts ⟨6, by omega⟩).isLt
  simp only at h
  omega

def sTop : Simplex 5 where
  verts := fun i => i
  strictMono := fun _ _ h => h

lemma simplex_eq_sTop (s : Simplex 5) : s = sTop := by
  apply simplex_ext
  funext i
  have h1 := simplex_verts_ge s i
  have h2 := simplex_verts_le s i
  apply Fin.ext
  change (s.verts i).val = i.val
  omega

lemma simplex_finite (q : Nat) : Finite (Simplex q) := by
  apply Finite.of_injective (fun s : Simplex q => s.verts)
  intro s t h
  exact simplex_ext h

lemma simplex_face_face {q : Nat} (s : Simplex (q + 2)) (i j : Fin (q + 2))
    (hij : i.val ≤ j.val) :
    (s.face j.succ).face i = (s.face i.castSucc).face j := by
  apply simplex_ext
  funext m
  simp only [Simplex.face]
  congr 1
  apply Fin.ext
  by_cases hm1 : m.val < i.val <;> by_cases hm2 : m.val < j.val <;>
    simp [hm1, hm2, Fin.val_succ, Fin.val_castSucc] <;> split_ifs <;> simp_all <;> omega

lemma finSum_eq_sum {k : Type} [Field k] :
    ∀ {n : Nat} (f : Fin n → k), finSum f = ∑ j : Fin n, f j
  | 0, _ => by simp [finSum]
  | n + 1, f => by
    simp only [finSum, Fin.sum_univ_succ]
    rw [finSum_eq_sum]

lemma altSum_eq_sum {k : Type} [Field k] :
    ∀ {m : Nat} (f : Fin m → k), altSum f = ∑ j : Fin m, (-1 : k) ^ j.val * f j
  | 0, _ => by simp [altSum]
  | m + 1, f => by
    simp only [altSum, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
    rw [altSum_eq_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring

lemma cechDiff1_eq_sum {k : Type} [Field k] {q : Nat} (c : Simplex q → Exp6 → k)
    (s : Simplex (q + 1)) (α : Exp6) :
    cechDiff1 c s α = ∑ j : Fin (q + 2), (-1 : k) ^ j.val * c (s.face j) α :=
  altSum_eq_sum _

def ddSwap {q : Nat} (p : Fin (q + 3) × Fin (q + 2)) : Fin (q + 3) × Fin (q + 2) :=
  if h : p.2.val < p.1.val then (p.2.castSucc, ⟨p.1.val - 1, by have := p.1.isLt; omega⟩)
  else (p.2.succ, ⟨p.1.val, by have := p.2.isLt; omega⟩)

lemma ddSwap_invol {q : Nat} (p : Fin (q + 3) × Fin (q + 2)) : ddSwap (ddSwap p) = p := by
  obtain ⟨a, b⟩ := p
  by_cases h : b.val < a.val
  · have h' : ¬ (a.val - 1 < b.val) := by omega
    simp only [ddSwap, h, ↓reduceDIte, Fin.val_castSucc, h']
    refine Prod.ext ?_ ?_ <;> simp [Fin.ext_iff] <;> omega
  · have h' : a.val < b.val + 1 := by omega
    simp only [ddSwap, h, ↓reduceDIte, Fin.val_succ, h']
    refine Prod.ext ?_ ?_ <;> simp [Fin.ext_iff]

lemma cechDiff1_cechDiff1 {k : Type} [Field k] {q : Nat} (c : Simplex q → Exp6 → k)
    (s : Simplex (q + 2)) (α : Exp6) :
    cechDiff1 (cechDiff1 c) s α = 0 := by
  simp only [cechDiff1_eq_sum, Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_ninvolution ddSwap ?_ ?_ (fun _ => Finset.mem_univ _) ddSwap_invol
  · intro p
    obtain ⟨a, b⟩ := p
    by_cases h : b.val < a.val
    · obtain ⟨m, rfl⟩ : ∃ m : Fin (q + 2), a = m.succ :=
        ⟨⟨a.val - 1, by omega⟩, by apply Fin.ext; simp; omega⟩
      have hm : ∀ hh, (⟨m.succ.val - 1, hh⟩ : Fin (q + 2)) = m := fun _ => by apply Fin.ext; simp
      simp only [ddSwap, h, ↓reduceDIte, Fin.val_castSucc, hm]
      rw [simplex_face_face s b m (by simp at h; omega)]
      simp only [Fin.val_succ]; rw [pow_succ]; ring
    · simp only [ddSwap, h, ↓reduceDIte, Fin.val_succ]
      have hff := simplex_face_face s ⟨a.val, by omega⟩ b (by simp; omega)
      have ha : (⟨a.val, by omega⟩ : Fin (q + 2)).castSucc = a := by apply Fin.ext; simp
      rw [hff, ha, pow_succ]
      ring
  · intro p _
    obtain ⟨a, b⟩ := p
    by_cases h : b.val < a.val
    · simp only [ddSwap, h, ↓reduceDIte]
      intro he
      have := congrArg (fun p => p.1.val) he
      simp at this; omega
    · simp only [ddSwap, h, ↓reduceDIte]
      intro he
      have := congrArg (fun p => p.1.val) he
      simp at this; omega

def simplexPos {q : Nat} (v : Fin 6) (s : Simplex q) : Nat :=
  (Finset.univ.filter (fun i : Fin (q + 1) => (s.verts i).val < v.val)).card

lemma simplexPos_le {q : Nat} (v : Fin 6) (s : Simplex q) : simplexPos v s ≤ q + 1 := by
  calc simplexPos v s ≤ Finset.univ.card := Finset.card_le_univ _
    _ = q + 1 := by simp

lemma simplex_lt_of_lt_pos {q : Nat} (v : Fin 6) (s : Simplex q) (i : Fin (q + 1)) :
    i.val < simplexPos v s ↔ (s.verts i).val < v.val := by
  have hmono : ∀ a b : Fin (q + 1), a.val ≤ b.val → (s.verts a).val ≤ (s.verts b).val := by
    intro a b hab
    rcases eq_or_lt_of_le hab with heq | hlt
    · have : a = b := Fin.ext heq; rw [this]
    · exact le_of_lt (s.strictMono a b hlt)
  constructor
  · intro hi
    by_contra hge
    have hsub : Finset.univ.filter (fun j : Fin (q + 1) => (s.verts j).val < v.val) ⊆
        Finset.univ.filter (fun j : Fin (q + 1) => j.val < i.val) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hji
      have := hmono i j (by omega)
      omega
    have hcard := Finset.card_le_card hsub
    have hcard2 : (Finset.univ.filter (fun j : Fin (q + 1) => j.val < i.val)).card = i.val := by
      rw [Fin.card_filter_val_lt]; have := i.isLt; omega
    change simplexPos v s ≤ _ at hcard
    omega
  · intro hv
    have hsub : Finset.univ.filter (fun j : Fin (q + 1) => j.val ≤ i.val) ⊆
        Finset.univ.filter (fun j : Fin (q + 1) => (s.verts j).val < v.val) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have := hmono j i hj
      omega
    have hcard := Finset.card_le_card hsub
    have hcard2 : (Finset.univ.filter (fun j : Fin (q + 1) => j.val ≤ i.val)).card = i.val + 1 := by
      have he : (Finset.univ.filter (fun j : Fin (q + 1) => j.val ≤ i.val)) =
          (Finset.univ.filter (fun j : Fin (q + 1) => j.val < i.val + 1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [he, Fin.card_filter_val_lt]; have := i.isLt; omega
    change _ ≤ simplexPos v s at hcard
    omega

def simplexInsert {q : Nat} (v : Fin 6) (s : Simplex q) (hv : ¬ s.hasVert v) : Simplex (q + 1) where
  verts := fun i =>
    if h1 : i.val < simplexPos v s then
      s.verts ⟨i.val, by have := simplexPos_le v s; omega⟩
    else if h2 : i.val = simplexPos v s then
      v
    else
      s.verts ⟨i.val - 1, by omega⟩
  strictMono := by
    intro a b hab
    have hnot : ∀ j : Fin (q + 1), s.verts j ≠ v := fun j hj => hv ⟨j, hj⟩
    by_cases ha1 : a.val < simplexPos v s
    · by_cases hb1 : b.val < simplexPos v s
      · simp only [ha1, hb1, ↓reduceDIte]
        exact s.strictMono _ _ hab
      · by_cases hb2 : b.val = simplexPos v s
        · simp only [ha1, hb1, hb2, ↓reduceDIte, lt_self_iff_false]
          exact (simplex_lt_of_lt_pos v s ⟨a.val, by have := simplexPos_le v s; omega⟩).mp ha1
        · simp only [ha1, hb1, hb2, ↓reduceDIte, lt_self_iff_false]
          exact s.strictMono _ _ (by simp; omega)
    · by_cases ha2 : a.val = simplexPos v s
      · have hb1 : ¬ (b.val < simplexPos v s) := by omega
        have hb2 : ¬ (b.val = simplexPos v s) := by omega
        simp only [ha1, ha2, hb1, hb2, ↓reduceDIte, lt_self_iff_false]
        have hge : ¬ ((s.verts ⟨b.val - 1, by omega⟩).val < v.val) := by
          rw [← simplex_lt_of_lt_pos v s]; simp; omega
        have hne := hnot ⟨b.val - 1, by omega⟩
        have hne' : (s.verts ⟨b.val - 1, by omega⟩).val ≠ v.val := fun h => hne (Fin.ext h)
        omega
      · have hb1 : ¬ (b.val < simplexPos v s) := by omega
        have hb2 : ¬ (b.val = simplexPos v s) := by omega
        simp only [ha1, ha2, hb1, hb2, ↓reduceDIte, lt_self_iff_false]
        exact s.strictMono _ _ (by simp; omega)

lemma simplexInsert_hasVert {q : Nat} (v : Fin 6) (s : Simplex q) (hv : ¬ s.hasVert v) (a : Fin 6) :
    (simplexInsert v s hv).hasVert a ↔ a = v ∨ s.hasVert a := by
  constructor
  · rintro ⟨i, hi⟩
    simp only [simplexInsert] at hi
    by_cases h1 : i.val < simplexPos v s
    · simp only [h1, ↓reduceDIte] at hi
      exact Or.inr ⟨_, hi⟩
    · by_cases h2 : i.val = simplexPos v s
      · simp only [h1, h2, ↓reduceDIte, lt_self_iff_false] at hi
        exact Or.inl hi.symm
      · simp only [h1, h2, ↓reduceDIte] at hi
        exact Or.inr ⟨_, hi⟩
  · rintro (hav | ⟨j, hj⟩)
    · rw [hav]
      refine ⟨⟨simplexPos v s, by have := simplexPos_le v s; omega⟩, ?_⟩
      simp [simplexInsert]
    · by_cases h1 : j.val < simplexPos v s
      · refine ⟨⟨j.val, by omega⟩, ?_⟩
        simp [simplexInsert, h1, hj]
      · refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
        have h1' : ¬ (j.val + 1 < simplexPos v s) := by omega
        have h2' : ¬ (j.val + 1 = simplexPos v s) := by omega
        simp [simplexInsert, h1', h2', hj]

lemma simplexInsert_face_pos {q : Nat} (v : Fin 6) (s : Simplex q) (hv : ¬ s.hasVert v) :
    (simplexInsert v s hv).face ⟨simplexPos v s, by have := simplexPos_le v s; omega⟩ = s := by
  apply simplex_ext
  funext i
  simp only [Simplex.face, simplexInsert]
  by_cases h : i.val < simplexPos v s
  · simp [h]
  · have h1 : ¬ (i.val + 1 < simplexPos v s) := by omega
    have h2 : ¬ (i.val + 1 = simplexPos v s) := by omega
    simp [h, h1, h2]

lemma simplex_face_not_hasVert {q : Nat} (v : Fin 6) (s : Simplex (q + 1)) (hv : ¬ s.hasVert v)
    (j : Fin (q + 2)) : ¬ (s.face j).hasVert v := by
  rintro ⟨i, hi⟩
  exact hv ⟨_, hi⟩

lemma simplexPos_face_of_lt {q : Nat} (v : Fin 6) (s : Simplex (q + 1)) (j : Fin (q + 2))
    (hj : j.val < simplexPos v s) : simplexPos v (s.face j) = simplexPos v s - 1 := by
  have h : ∀ i : Fin (q + 1), i.val < simplexPos v (s.face j) ↔ i.val < simplexPos v s - 1 := by
    intro i
    rw [simplex_lt_of_lt_pos]
    simp only [Simplex.face]
    by_cases hi : i.val < j.val
    · simp only [hi, ↓reduceIte]
      rw [← simplex_lt_of_lt_pos]
      simp; omega
    · simp only [hi, ↓reduceIte]
      rw [← simplex_lt_of_lt_pos]
      simp; omega
  have hle1 := simplexPos_le v (s.face j)
  have hle2 := simplexPos_le v s
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := (h ⟨simplexPos v (s.face j), by omega⟩).mpr (by simp; omega)
    simp at this
  · have := (h ⟨simplexPos v s - 1, by omega⟩).mp (by simp; omega)
    simp at this

lemma simplexPos_face_of_ge {q : Nat} (v : Fin 6) (s : Simplex (q + 1)) (j : Fin (q + 2))
    (hj : simplexPos v s ≤ j.val) : simplexPos v (s.face j) = simplexPos v s := by
  have h : ∀ i : Fin (q + 1), i.val < simplexPos v (s.face j) ↔ i.val < simplexPos v s := by
    intro i
    rw [simplex_lt_of_lt_pos]
    simp only [Simplex.face]
    by_cases hi : i.val < j.val
    · simp only [hi, ↓reduceIte]
      rw [← simplex_lt_of_lt_pos]; try simp
    · simp only [hi, ↓reduceIte]
      rw [← simplex_lt_of_lt_pos]; simp; omega
  have hle1 := simplexPos_le v (s.face j)
  have hle2 := simplexPos_le v s
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := (h ⟨simplexPos v (s.face j), by omega⟩).mpr (by simp; omega)
    simp at this
  · have := (h ⟨simplexPos v s, by omega⟩).mp (by simp; omega)
    simp at this

lemma simplexInsert_face_lt {q : Nat} (v : Fin 6) (s : Simplex (q + 1)) (hv : ¬ s.hasVert v)
    (j : Fin (q + 2)) (hj : j.val < simplexPos v s) :
    (simplexInsert v s hv).face ⟨j.val, by omega⟩ =
      simplexInsert v (s.face j) (simplex_face_not_hasVert v s hv j) := by
  apply simplex_ext
  funext i
  have hpos := simplexPos_face_of_lt v s j hj
  simp only [simplexInsert, hpos]
  simp only [Simplex.face]
  by_cases hi1 : i.val < j.val
  · have hi2 : i.val < simplexPos v s := by omega
    have hi3 : i.val < simplexPos v s - 1 := by omega
    simp [hi1, hi2, hi3]
  · by_cases hi2 : i.val < simplexPos v s - 1
    · have hi3 : i.val + 1 < simplexPos v s := by omega
      simp [hi1, hi2, hi3]
    · by_cases hi3 : i.val = simplexPos v s - 1
      · have hi4 : ¬ (i.val + 1 < simplexPos v s) := by omega
        have hi5 : i.val + 1 = simplexPos v s := by omega
        have hx : ¬ (simplexPos v s - 1 < j.val) := by omega
        have hy : simplexPos v s - 1 + 1 = simplexPos v s := by omega
        simp [hi1, hi2, hi3, hi4, hi5, hx, hy]
      · have hi4 : ¬ (i.val + 1 < simplexPos v s) := by omega
        have hi5 : ¬ (i.val + 1 = simplexPos v s) := by omega
        have hi6 : ¬ (i.val - 1 < j.val) := by omega
        simp only [hi1, hi2, hi3, hi4, hi5, hi6, ↓reduceIte, ↓reduceDIte]
        congr 1; apply Fin.ext; simp; omega

lemma simplexInsert_face_ge {q : Nat} (v : Fin 6) (s : Simplex (q + 1)) (hv : ¬ s.hasVert v)
    (j : Fin (q + 2)) (hj : simplexPos v s ≤ j.val) :
    (simplexInsert v s hv).face ⟨j.val + 1, by omega⟩ =
      simplexInsert v (s.face j) (simplex_face_not_hasVert v s hv j) := by
  apply simplex_ext
  funext i
  have hpos := simplexPos_face_of_ge v s j hj
  simp only [simplexInsert, hpos]
  simp only [Simplex.face]
  by_cases hi1 : i.val < simplexPos v s
  · have hi2 : i.val < j.val + 1 := by omega
    have hi3 : i.val < j.val := by omega
    simp [hi1, hi2, hi3]
  · by_cases hi2 : i.val = simplexPos v s
    · have hi3 : i.val < j.val + 1 := by omega
      have hx : simplexPos v s ≤ j.val := hj
      simp [hi1, hi2, hi3, hx]
    · by_cases hi3 : i.val < j.val + 1
      · have hi4 : i.val - 1 < j.val := by omega
        simp [hi1, hi2, hi3, hi4]
      · have hi4 : ¬ (i.val + 1 < simplexPos v s) := by omega
        have hi5 : ¬ (i.val + 1 = simplexPos v s) := by omega
        have hi6 : ¬ (i.val - 1 < j.val) := by omega
        simp only [hi1, hi2, hi3, hi4, hi5, hi6, ↓reduceIte, ↓reduceDIte]
        congr 1; apply Fin.ext; simp; omega

lemma simplex_face_hasVert_eq {q : Nat} (v : Fin 6) (s : Simplex (q + 1))
    (p : Fin (q + 2)) (hp : s.verts p = v) :
    ¬ (s.face p).hasVert v ∧
    simplexPos v (s.face p) = p.val ∧
    (∀ h : ¬ (s.face p).hasVert v, simplexInsert v (s.face p) h = s) ∧
    (∀ j : Fin (q + 2), j ≠ p → (s.face j).hasVert v) := by
  have hpos_s : simplexPos v s = p.val := by
    have h : ∀ i : Fin (q + 2), i.val < simplexPos v s ↔ i.val < p.val := by
      intro i
      rw [simplex_lt_of_lt_pos, ← hp]
      constructor
      · intro hlt
        by_contra hge
        rcases eq_or_lt_of_le (show p.val ≤ i.val by omega) with heq | hgt
        · have : p = i := Fin.ext heq; rw [this] at hlt; omega
        · have := s.strictMono p i hgt; omega
      · intro hlt; exact s.strictMono i p hlt
    have hle := simplexPos_le v s
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (h ⟨simplexPos v s, by omega⟩).mpr (by simp; omega); simp at this
    · have := (h p).mp (by omega); omega
  have hnot : ¬ (s.face p).hasVert v := by
    rintro ⟨i, hi⟩
    simp only [Simplex.face] at hi
    by_cases h : i.val < p.val
    · simp only [h, ↓reduceIte] at hi
      have := s.strictMono ⟨i.val, by omega⟩ p (by simp; omega)
      rw [hi, hp] at this; omega
    · simp only [h, ↓reduceIte] at hi
      have := s.strictMono p ⟨i.val + 1, by omega⟩ (by simp; omega)
      rw [hi, hp] at this; omega
  have hpos_face : simplexPos v (s.face p) = p.val := by
    rw [simplexPos_face_of_ge v s p (by omega), hpos_s]
  refine ⟨hnot, hpos_face, ?_, ?_⟩
  · intro h
    apply simplex_ext
    funext i
    simp only [simplexInsert, hpos_face]
    simp only [Simplex.face]
    by_cases h1 : i.val < p.val
    · simp [h1]
    · by_cases h2 : i.val = p.val
      · simp only [h1, h2, ↓reduceDIte]
        have : i = p := Fin.ext h2
        subst this; simp [hp]
      · have h3 : ¬ (i.val - 1 < p.val) := by omega
        simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
        congr 1; apply Fin.ext; simp; omega
  · intro j hjp
    have hne : j.val ≠ p.val := fun h => hjp (Fin.ext h)
    by_cases h : p.val < j.val
    · refine ⟨⟨p.val, by omega⟩, ?_⟩
      simp [Simplex.face, h, hp]
    · refine ⟨⟨p.val - 1, by omega⟩, ?_⟩
      have h2 : ¬ (p.val - 1 < j.val) := by omega
      simp only [Simplex.face, h2, ↓reduceIte]
      have : (⟨p.val - 1 + 1, by omega⟩ : Fin (q + 2)) = p := Fin.ext (by simp; omega)
      rw [this, hp]

instance simplexHasVertDec {q : Nat} (s : Simplex q) (a : Fin 6) : Decidable (s.hasVert a) := by
  unfold Simplex.hasVert; infer_instance

noncomputable def coneOp {k : Type} [Field k] {q : Nat} (v : Fin 6)
    (c : Simplex (q + 1) → Exp6 → k) (s : Simplex q) (α : Exp6) : k :=
  if h : s.hasVert v then 0
  else (-1 : k) ^ (simplexPos v s) * c (simplexInsert v s h) α

lemma cechDiff1_coneOp_add {k : Type} [Field k] {q : Nat} (v : Fin 6)
    (c : Simplex (q + 1) → Exp6 → k) (s : Simplex (q + 1)) (α : Exp6) :
    cechDiff1 (coneOp v c) s α + coneOp v (cechDiff1 c) s α = c s α := by
  by_cases hv : s.hasVert v
  · obtain ⟨p, hp⟩ := hv
    have ⟨hnot, hpos, hins, hother⟩ := simplex_face_hasVert_eq v s p hp
    have hcone0 : coneOp v (cechDiff1 c) s α = 0 := by
      unfold coneOp; rw [dif_pos ⟨p, hp⟩]
    rw [hcone0, add_zero, cechDiff1_eq_sum]
    rw [Finset.sum_eq_single p]
    · simp only [coneOp, hnot, ↓reduceDIte, hpos, hins]
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    · intro j _ hjp
      simp [coneOp, hother j hjp]
    · intro hp'; exact (hp' (Finset.mem_univ p)).elim
  · simp only [cechDiff1_eq_sum, coneOp, hv, ↓reduceDIte]
    set p : Fin (q + 3) := ⟨simplexPos v s, by have := simplexPos_le v s; omega⟩
    rw [Finset.mul_sum]
    have hsplit :
        ∑ j : Fin (q + 3), (-1 : k) ^ simplexPos v s * ((-1 : k) ^ j.val * c ((simplexInsert v s hv).face j) α) =
        (-1 : k) ^ simplexPos v s * ((-1 : k) ^ p.val * c ((simplexInsert v s hv).face p) α) +
        ∑ j ∈ Finset.univ.erase p, (-1 : k) ^ simplexPos v s * ((-1 : k) ^ j.val * c ((simplexInsert v s hv).face j) α) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    rw [hsplit]
    have hpterm : (-1 : k) ^ simplexPos v s * ((-1 : k) ^ p.val * c ((simplexInsert v s hv).face p) α) = c s α := by
      rw [simplexInsert_face_pos]
      change (-1 : k) ^ simplexPos v s * ((-1 : k) ^ simplexPos v s * c s α) = c s α
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [hpterm]
    have hcancel :
        (∑ j : Fin (q + 2), (-1 : k) ^ j.val *
          (if h : (s.face j).hasVert v then 0
           else (-1 : k) ^ simplexPos v (s.face j) * c (simplexInsert v (s.face j) h) α)) +
        (∑ j ∈ Finset.univ.erase p, (-1 : k) ^ simplexPos v s * ((-1 : k) ^ j.val * c ((simplexInsert v s hv).face j) α)) = 0 := by
      have hbi : ∑ j ∈ Finset.univ.erase p,
          (-1 : k) ^ simplexPos v s * ((-1 : k) ^ j.val * c ((simplexInsert v s hv).face j) α) =
          ∑ j : Fin (q + 2),
            (-1 : k) ^ simplexPos v s *
              ((-1 : k) ^ (if j.val < simplexPos v s then j.val else j.val + 1) *
                c ((simplexInsert v s hv).face (if j.val < simplexPos v s then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩)) α) := by
        symm
        refine Finset.sum_nbij (fun j : Fin (q + 2) =>
            if j.val < simplexPos v s then (⟨j.val, by omega⟩ : Fin (q + 3))
            else ⟨j.val + 1, by omega⟩) ?_ ?_ ?_ ?_
        · intro j _
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
          by_cases hj : j.val < simplexPos v s <;> simp [hj, p, Fin.ext_iff] <;> omega
        · intro a _ b _ hab
          by_cases ha : a.val < simplexPos v s <;> by_cases hb : b.val < simplexPos v s
          · simp only [ha, hb, ↓reduceIte, Fin.mk.injEq] at hab; exact Fin.ext hab
          · simp only [ha, hb, ↓reduceIte, Fin.mk.injEq] at hab; omega
          · simp only [ha, hb, ↓reduceIte, Fin.mk.injEq] at hab; omega
          · simp only [ha, hb, ↓reduceIte, Fin.mk.injEq] at hab; exact Fin.ext (by omega)
        · intro y hy
          simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_diff, Set.mem_univ, true_and,
            Set.mem_singleton_iff] at hy
          have hyne : y.val ≠ simplexPos v s := fun h => hy (Fin.ext h)
          by_cases hy1 : y.val < simplexPos v s
          · refine ⟨⟨y.val, by have := simplexPos_le v s; omega⟩, Finset.mem_univ _, ?_⟩
            simp [hy1]
          · refine ⟨⟨y.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
            have hy2 : ¬ (y.val - 1 < simplexPos v s) := by omega
            simp only [hy2, ↓reduceIte]
            apply Fin.ext; simp; omega
        · intro j _
          by_cases hj : j.val < simplexPos v s <;> simp [hj]
      rw [hbi, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro j _
      have hnotj := simplex_face_not_hasVert v s hv j
      simp only [hnotj, ↓reduceDIte]
      by_cases hj : j.val < simplexPos v s
      · simp only [hj, ↓reduceIte]
        rw [simplexInsert_face_lt v s hv j hj, simplexPos_face_of_lt v s j hj]
        obtain ⟨m, hm⟩ : ∃ m, simplexPos v s = m + 1 := ⟨simplexPos v s - 1, by omega⟩
        simp only [hm, Nat.add_sub_cancel, pow_succ]
        ring
      · simp only [hj, ↓reduceIte]
        rw [simplexInsert_face_ge v s hv j (by omega), simplexPos_face_of_ge v s j (by omega)]
        rw [pow_succ]
        ring
    calc _ = c s α + ((∑ j : Fin (q + 2), (-1 : k) ^ j.val *
            (if h : (s.face j).hasVert v then 0
             else (-1 : k) ^ simplexPos v (s.face j) * c (simplexInsert v (s.face j) h) α)) +
          (∑ j ∈ Finset.univ.erase p, (-1 : k) ^ simplexPos v s * ((-1 : k) ^ j.val * c ((simplexInsert v s hv).face j) α))) := by ring
      _ = c s α := by rw [hcancel, add_zero]

/-! Section 3: Algebraic Properties of IsOP5, mulP, divP, mulQ, IsOGRel, matM, matMtilde -/

lemma isOP5_zero {k : Type} [Field k] (d : Int) {q : Nat} (s : Simplex q) :
    IsOP5 k d s (fun _ => 0) :=
  ⟨⟨[], fun _ h => (h rfl).elim⟩, fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩

lemma isOP5_add {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q} {f g : Exp6 → k}
    (hf : IsOP5 k d s f) (hg : IsOP5 k d s g) : IsOP5 k d s (fun α => f α + g α) := by
  obtain ⟨⟨Lf, hLf⟩, hdf, hpf⟩ := hf
  obtain ⟨⟨Lg, hLg⟩, hdg, hpg⟩ := hg
  refine ⟨⟨Lf ++ Lg, fun α h => ?_⟩, fun α h => ?_, fun α h a ha => ?_⟩
  · by_cases h1 : f α = 0
    · simp only [h1, zero_add] at h; exact List.mem_append_right _ (hLg α h)
    · exact List.mem_append_left _ (hLf α h1)
  · by_cases h1 : f α = 0
    · simp only [h1, zero_add] at h; exact hdg α h
    · exact hdf α h1
  · by_cases h1 : f α = 0
    · simp only [h1, zero_add] at h; exact hpg α h a ha
    · exact hpf α h1 a ha

lemma isOP5_neg {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q} {f : Exp6 → k}
    (hf : IsOP5 k d s f) : IsOP5 k d s (fun α => -(f α)) := by
  obtain ⟨⟨L, hL⟩, hd, hp⟩ := hf
  refine ⟨⟨L, fun α h => hL α (neg_ne_zero.mp h)⟩,
    fun α h => hd α (neg_ne_zero.mp h), fun α h => hp α (neg_ne_zero.mp h)⟩

lemma isOP5_sub {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q} {f g : Exp6 → k}
    (hf : IsOP5 k d s f) (hg : IsOP5 k d s g) : IsOP5 k d s (fun α => f α - g α) := by
  simpa [sub_eq_add_neg] using isOP5_add hf (isOP5_neg hg)

lemma isOP5_smul {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q} (c : k) {f : Exp6 → k}
    (hf : IsOP5 k d s f) : IsOP5 k d s (fun α => c * f α) := by
  obtain ⟨⟨L, hL⟩, hd, hp⟩ := hf
  refine ⟨⟨L, fun α h => hL α (right_ne_zero_of_mul h)⟩,
    fun α h => hd α (right_ne_zero_of_mul h), fun α h => hp α (right_ne_zero_of_mul h)⟩

lemma isOP5_sum {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q} {ι : Type*}
    (I : Finset ι) (f : ι → Exp6 → k) (hf : ∀ i ∈ I, IsOP5 k d s (f i)) :
    IsOP5 k d s (fun α => ∑ i ∈ I, f i α) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using isOP5_zero d s
  | insert a I ha ih =>
    have h1 := hf a (Finset.mem_insert_self a I)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun α => ∑ i ∈ insert a I, f i α) = (fun α => f a α + ∑ i ∈ I, f i α) := by
      funext α; exact Finset.sum_insert ha
    rw [heq]
    exact isOP5_add h1 h2

lemma isOP5_face {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex (q + 1)}
    (j : Fin (q + 2)) {f : Exp6 → k} (hf : IsOP5 k d (s.face j) f) : IsOP5 k d s f := by
  obtain ⟨hsupp, hdeg, hpole⟩ := hf
  refine ⟨hsupp, hdeg, fun α h a ha => ?_⟩
  obtain ⟨i, hi⟩ := hpole α h a ha
  exact ⟨_, hi⟩

lemma isOP5_cechDiff1 {k : Type} [Field k] {d : Int} {q : Nat} {c : Simplex q → Exp6 → k}
    (hc : ∀ s : Simplex q, IsOP5 k d s (c s)) (s : Simplex (q + 1)) :
    IsOP5 k d s (cechDiff1 c s) := by
  have heq : cechDiff1 c s = fun α => ∑ j : Fin (q + 2), (-1 : k) ^ j.val * c (s.face j) α := by
    funext α; exact cechDiff1_eq_sum c s α
  rw [heq]
  exact isOP5_sum Finset.univ _ (fun j _ => isOP5_smul _ (isOP5_face j (hc (s.face j))))

def expUnshift1 (a : Fin 6) (α : Exp6) : Exp6 :=
  fun i => α i + if i = a then 1 else 0

lemma expShift1_unshift1 (a : Fin 6) (α : Exp6) : expShift1 a (expUnshift1 a α) = α := by
  funext i; simp only [expShift1, expUnshift1]; split_ifs <;> omega

lemma expUnshift1_shift1 (a : Fin 6) (α : Exp6) : expUnshift1 a (expShift1 a α) = α := by
  funext i; simp only [expShift1, expUnshift1]; split_ifs <;> omega

lemma expDeg_expShift1 (a : Fin 6) (α : Exp6) : expDeg (expShift1 a α) = expDeg α - 1 := by
  simp only [expDeg, expShift1]
  fin_cases a <;> simp <;> omega

lemma expDeg_expShift (a b : Fin 6) (α : Exp6) : expDeg (expShift a b α) = expDeg α - 2 := by
  simp only [expDeg, expShift]
  fin_cases a <;> fin_cases b <;> simp <;> omega

lemma expDeg_expUnshift1 (a : Fin 6) (α : Exp6) : expDeg (expUnshift1 a α) = expDeg α + 1 := by
  simp only [expDeg, expUnshift1]
  fin_cases a <;> simp <;> omega

lemma isOP5_mulP {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q} (a : Fin 6)
    {f : Exp6 → k} (hf : IsOP5 k d s f) : IsOP5 k (d + 1) s (mulP a f) := by
  obtain ⟨⟨L, hL⟩, hd, hp⟩ := hf
  refine ⟨⟨L.map (expUnshift1 a), fun α h => ?_⟩, fun α h => ?_, fun α h b hb => ?_⟩
  · have hm := hL (expShift1 a α) h
    rw [← expUnshift1_shift1 a α]
    exact List.mem_map_of_mem hm
  · have := hd (expShift1 a α) h
    rw [expDeg_expShift1] at this; omega
  · apply hp (expShift1 a α) h b
    simp only [expShift1]; split_ifs <;> omega

def divP {k : Type} (a : Fin 6) (f : Exp6 → k) (α : Exp6) : k :=
  f (expUnshift1 a α)

lemma mulP_divP {k : Type} (a : Fin 6) (f : Exp6 → k) (α : Exp6) :
    mulP a (divP a f) α = f α := by
  simp [mulP, divP, expUnshift1_shift1]

lemma divP_mulP {k : Type} (a : Fin 6) (f : Exp6 → k) (α : Exp6) :
    divP a (mulP a f) α = f α := by
  simp [mulP, divP, expShift1_unshift1]

lemma isOP5_divP {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q} (a : Fin 6)
    (ha : s.hasVert a) {f : Exp6 → k} (hf : IsOP5 k d s f) :
    IsOP5 k (d - 1) s (divP a f) := by
  obtain ⟨⟨L, hL⟩, hd, hp⟩ := hf
  refine ⟨⟨L.map (expShift1 a), fun α h => ?_⟩, fun α h => ?_, fun α h b hb => ?_⟩
  · have hm := hL (expUnshift1 a α) h
    rw [← expShift1_unshift1 a α]
    exact List.mem_map_of_mem hm
  · have := hd (expUnshift1 a α) h
    rw [expDeg_expUnshift1] at this; omega
  · by_cases hba : b = a
    · rw [hba]; exact ha
    · apply hp (expUnshift1 a α) h b
      simp [expUnshift1, hba, hb]

lemma mulP_comm {k : Type} (a b : Fin 6) (f : Exp6 → k) (α : Exp6) :
    mulP a (mulP b f) α = mulP b (mulP a f) α := by
  simp only [mulP]
  congr 1; funext i; simp only [expShift1]; ring

lemma mulP_mulP_eq_shift {k : Type} (a b : Fin 6) (f : Exp6 → k) (α : Exp6) :
    mulP a (mulP b f) α = f (expShift a b α) := by
  simp only [mulP]
  congr 1

lemma mulP_mulQ {k : Type} [Field k] (a : Fin 6) (f : Exp6 → k) (α : Exp6) :
    mulP a (mulQ f) α = mulQ (mulP a f) α := by
  have e1 : ∀ b c : Fin 6, expShift b c (expShift1 a α) = expShift1 a (expShift b c α) := by
    intro b c; funext i; simp only [expShift1, expShift]; ring
  simp only [mulP, mulQ, e1]

lemma divP_mulQ {k : Type} [Field k] (a : Fin 6) (f : Exp6 → k) (α : Exp6) :
    divP a (mulQ f) α = mulQ (divP a f) α := by
  have e1 : ∀ b c : Fin 6, expShift b c (expUnshift1 a α) = expUnshift1 a (expShift b c α) := by
    intro b c; funext i; simp only [expUnshift1, expShift]; ring
  simp only [divP, mulQ, e1]

lemma isOP5_mulQ {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q} {f : Exp6 → k}
    (hf : IsOP5 k (d - 2) s f) : IsOP5 k d s (mulQ f) := by
  have heq : mulQ f = fun α =>
      mulP 0 (mulP 5 f) α - mulP 1 (mulP 4 f) α + mulP 2 (mulP 3 f) α := by
    funext α; simp only [mulQ, mulP_mulP_eq_shift]
  rw [heq]
  have hd : d - 2 + 1 + 1 = d := by omega
  have h1 := isOP5_mulP 0 (isOP5_mulP 5 hf)
  have h2 := isOP5_mulP 1 (isOP5_mulP 4 hf)
  have h3 := isOP5_mulP 2 (isOP5_mulP 3 hf)
  rw [hd] at h1 h2 h3
  exact isOP5_add (isOP5_sub h1 h2) h3

lemma mulQ_injective {k : Type} [Field k] {h : Exp6 → k}
    (hsupp : ∃ L : List Exp6, ∀ α, h α ≠ 0 → α ∈ L)
    (hmul : ∀ α, mulQ h α = 0) : ∀ α, h α = 0 := by
  classical
  obtain ⟨L, hL⟩ := hsupp
  by_contra hne
  push_neg at hne
  obtain ⟨α₀, hα₀⟩ := hne
  let S : Finset Exp6 := L.toFinset.filter (fun α => h α ≠ 0)
  have hS : S.Nonempty := ⟨α₀, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hL α₀ hα₀), hα₀⟩⟩
  obtain ⟨αm, hαm, hmax⟩ := S.exists_max_image (fun α => α 0) hS
  have hαm_ne : h αm ≠ 0 := (Finset.mem_filter.mp hαm).2
  let β : Exp6 := fun i => αm i + (if i = 0 then 1 else 0) + (if i = 5 then 1 else 0)
  have h05 : expShift 0 5 β = αm := by
    funext i; simp only [expShift, β]; split_ifs <;> omega
  have h14 : h (expShift 1 4 β) = 0 := by
    by_contra h1
    have hmem : expShift 1 4 β ∈ S :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hL _ h1), h1⟩
    have hle := hmax _ hmem
    simp [expShift, β] at hle <;> omega
  have h23 : h (expShift 2 3 β) = 0 := by
    by_contra h1
    have hmem : expShift 2 3 β ∈ S :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hL _ h1), h1⟩
    have hle := hmax _ hmem
    simp [expShift, β] at hle <;> omega
  have hq := hmul β
  simp only [mulQ, h05, h14, h23, sub_zero, add_zero] at hq
  exact hαm_ne hq

lemma mulQ_zero {k : Type} [Field k] (α : Exp6) : mulQ (fun _ : Exp6 => (0 : k)) α = 0 := by
  simp [mulQ]

lemma mulQ_add {k : Type} [Field k] (f g : Exp6 → k) (α : Exp6) :
    mulQ (fun β => f β + g β) α = mulQ f α + mulQ g α := by
  simp only [mulQ]; ring

lemma mulQ_sub {k : Type} [Field k] (f g : Exp6 → k) (α : Exp6) :
    mulQ (fun β => f β - g β) α = mulQ f α - mulQ g α := by
  simp only [mulQ]; ring

lemma mulQ_neg {k : Type} [Field k] (f : Exp6 → k) (α : Exp6) :
    mulQ (fun β => -(f β)) α = -(mulQ f α) := by
  simp only [mulQ]; ring

lemma mulQ_smul {k : Type} [Field k] (c : k) (f : Exp6 → k) (α : Exp6) :
    mulQ (fun β => c * f β) α = c * mulQ f α := by
  simp only [mulQ]; ring

lemma isOGRel_refl {k : Type} [Field k] (d : Int) {q : Nat} (s : Simplex q) (f : Exp6 → k) :
    IsOGRel k d s f f :=
  ⟨fun _ => 0, isOP5_zero (d - 2) s, fun α => by simp [mulQ]⟩

lemma isOGRel_symm {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q} {f g : Exp6 → k}
    (h : IsOGRel k d s f g) : IsOGRel k d s g f := by
  obtain ⟨u, hu, heq⟩ := h
  refine ⟨fun α => -(u α), isOP5_neg hu, fun α => ?_⟩
  rw [mulQ_neg, ← heq α]; ring

lemma isOGRel_trans {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q} {f g h : Exp6 → k}
    (h1 : IsOGRel k d s f g) (h2 : IsOGRel k d s g h) : IsOGRel k d s f h := by
  obtain ⟨u1, hu1, heq1⟩ := h1
  obtain ⟨u2, hu2, heq2⟩ := h2
  refine ⟨fun α => u1 α + u2 α, isOP5_add hu1 hu2, fun α => ?_⟩
  rw [mulQ_add, ← heq1 α, ← heq2 α]; ring

lemma isOGRel_sub_zero {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q} {f g : Exp6 → k} :
    IsOGRel k d s f g ↔ IsOGRel k d s (fun α => f α - g α) (fun _ => 0) := by
  simp [IsOGRel]

lemma expShift1_expShift1_lt {a b : Fin 6} (h : b < a) (α : Exp6) :
    expShift1 a (expShift1 b α) = expShift b a α := by
  funext i; simp only [expShift1, expShift] <;> ring

lemma expShift1_expShift1_gt {a b : Fin 6} (h : a < b) (α : Exp6) :
    expShift1 a (expShift1 b α) = expShift a b α := by
  funext i; simp only [expShift1, expShift] <;> ring

lemma matM_matMtilde {k : Type} [Field k] (v : Fin 4 → Exp6 → k) (r : Fin 4) (α : Exp6) :
    matM (matMtilde v) r α = -(mulQ (v r) α) := by
  fin_cases r <;> simp only [matM, matMtilde, mulP, mulQ] <;>
    simp (disch := decide) only [expShift1_expShift1_lt, expShift1_expShift1_gt, Fin.reduceFinMk,
      Fin.isValue, Fin.zero_eta, Fin.mk_one] <;> ring

lemma matMtilde_matM {k : Type} [Field k] (v : Fin 4 → Exp6 → k) (r : Fin 4) (α : Exp6) :
    matMtilde (matM v) r α = -(mulQ (v r) α) := by
  fin_cases r <;> simp only [matM, matMtilde, mulP, mulQ] <;>
    simp (disch := decide) only [expShift1_expShift1_lt, expShift1_expShift1_gt, Fin.reduceFinMk,
      Fin.isValue, Fin.zero_eta, Fin.mk_one] <;> ring

lemma matM_mulQ {k : Type} [Field k] (v : Fin 4 → Exp6 → k) (r : Fin 4) (α : Exp6) :
    matM (fun j => mulQ (v j)) r α = mulQ (matM v r) α := by
  fin_cases r <;>
    simp only [matM, mulP_mulQ, mulQ_add, mulQ_sub, mulQ_neg] <;> ring

lemma matMtilde_mulQ {k : Type} [Field k] (v : Fin 4 → Exp6 → k) (r : Fin 4) (α : Exp6) :
    matMtilde (fun j => mulQ (v j)) r α = mulQ (matMtilde v r) α := by
  fin_cases r <;>
    simp only [matMtilde, mulP_mulQ, mulQ_add, mulQ_sub, mulQ_neg] <;> ring

lemma isOP5_matM {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    {v : Fin 4 → Exp6 → k} (hv : ∀ r, IsOP5 k d s (v r)) (r : Fin 4) :
    IsOP5 k (d + 1) s (matM v r) := by
  fin_cases r
  · exact isOP5_add (isOP5_add (isOP5_mulP 0 (hv 1)) (isOP5_mulP 1 (hv 2))) (isOP5_mulP 2 (hv 3))
  · exact isOP5_add (isOP5_add (isOP5_neg (isOP5_mulP 0 (hv 0))) (isOP5_mulP 3 (hv 2))) (isOP5_mulP 4 (hv 3))
  · exact isOP5_add (isOP5_sub (isOP5_neg (isOP5_mulP 1 (hv 0))) (isOP5_mulP 3 (hv 1))) (isOP5_mulP 5 (hv 3))
  · exact isOP5_sub (isOP5_sub (isOP5_neg (isOP5_mulP 2 (hv 0))) (isOP5_mulP 4 (hv 1))) (isOP5_mulP 5 (hv 2))

lemma isOP5_matMtilde {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    {v : Fin 4 → Exp6 → k} (hv : ∀ r, IsOP5 k d s (v r)) (r : Fin 4) :
    IsOP5 k (d + 1) s (matMtilde v r) := by
  fin_cases r
  · exact isOP5_add (isOP5_sub (isOP5_mulP 5 (hv 1)) (isOP5_mulP 4 (hv 2))) (isOP5_mulP 3 (hv 3))
  · exact isOP5_sub (isOP5_add (isOP5_neg (isOP5_mulP 5 (hv 0))) (isOP5_mulP 2 (hv 2))) (isOP5_mulP 1 (hv 3))
  · exact isOP5_add (isOP5_sub (isOP5_mulP 4 (hv 0)) (isOP5_mulP 2 (hv 1))) (isOP5_mulP 0 (hv 3))
  · exact isOP5_sub (isOP5_add (isOP5_neg (isOP5_mulP 3 (hv 0))) (isOP5_mulP 1 (hv 1))) (isOP5_mulP 0 (hv 2))

/-! Section 4: Local Exactness of M and Mtilde on Every Simplex -/

def liftM {k : Type} [Field k] (a : Fin 6) (w : Fin 4 → Exp6 → k) : Fin 4 → Exp6 → k :=
  match a with
  | ⟨0, _⟩ => fun r =>
    match r with
    | ⟨0, _⟩ => fun α => -(divP 0 (w 1) α)
    | ⟨1, _⟩ => divP 0 (w 0)
    | ⟨2, _⟩ => fun _ => 0
    | ⟨3, _⟩ => fun _ => 0
  | ⟨1, _⟩ => fun r =>
    match r with
    | ⟨0, _⟩ => fun α => -(divP 1 (w 2) α)
    | ⟨1, _⟩ => fun _ => 0
    | ⟨2, _⟩ => divP 1 (w 0)
    | ⟨3, _⟩ => fun _ => 0
  | ⟨2, _⟩ => fun r =>
    match r with
    | ⟨0, _⟩ => fun α => -(divP 2 (w 3) α)
    | ⟨1, _⟩ => fun _ => 0
    | ⟨2, _⟩ => fun _ => 0
    | ⟨3, _⟩ => divP 2 (w 0)
  | ⟨3, _⟩ => fun r =>
    match r with
    | ⟨0, _⟩ => fun _ => 0
    | ⟨1, _⟩ => fun α => -(divP 3 (w 2) α)
    | ⟨2, _⟩ => divP 3 (w 1)
    | ⟨3, _⟩ => fun _ => 0
  | ⟨4, _⟩ => fun r =>
    match r with
    | ⟨0, _⟩ => fun _ => 0
    | ⟨1, _⟩ => fun α => -(divP 4 (w 3) α)
    | ⟨2, _⟩ => fun _ => 0
    | ⟨3, _⟩ => divP 4 (w 1)
  | ⟨5, _⟩ => fun r =>
    match r with
    | ⟨0, _⟩ => fun _ => 0
    | ⟨1, _⟩ => fun _ => 0
    | ⟨2, _⟩ => fun α => -(divP 5 (w 3) α)
    | ⟨3, _⟩ => divP 5 (w 2)

def liftMtilde {k : Type} [Field k] (a : Fin 6) (w : Fin 4 → Exp6 → k) : Fin 4 → Exp6 → k :=
  match a with
  | ⟨0, _⟩ => fun r =>
    match r with
    | ⟨0, _⟩ => fun _ => 0
    | ⟨1, _⟩ => fun _ => 0
    | ⟨2, _⟩ => fun α => -(divP 0 (w 3) α)
    | ⟨3, _⟩ => divP 0 (w 2)
  | ⟨1, _⟩ => fun r =>
    match r with
    | ⟨0, _⟩ => fun _ => 0
    | ⟨1, _⟩ => divP 1 (w 3)
    | ⟨2, _⟩ => fun _ => 0
    | ⟨3, _⟩ => fun α => -(divP 1 (w 1) α)
  | ⟨2, _⟩ => fun r =>
    match r with
    | ⟨0, _⟩ => fun _ => 0
    | ⟨1, _⟩ => fun α => -(divP 2 (w 2) α)
    | ⟨2, _⟩ => divP 2 (w 1)
    | ⟨3, _⟩ => fun _ => 0
  | ⟨3, _⟩ => fun r =>
    match r with
    | ⟨0, _⟩ => fun α => -(divP 3 (w 3) α)
    | ⟨1, _⟩ => fun _ => 0
    | ⟨2, _⟩ => fun _ => 0
    | ⟨3, _⟩ => divP 3 (w 0)
  | ⟨4, _⟩ => fun r =>
    match r with
    | ⟨0, _⟩ => divP 4 (w 2)
    | ⟨1, _⟩ => fun _ => 0
    | ⟨2, _⟩ => fun α => -(divP 4 (w 0) α)
    | ⟨3, _⟩ => fun _ => 0
  | ⟨5, _⟩ => fun r =>
    match r with
    | ⟨0, _⟩ => fun α => -(divP 5 (w 1) α)
    | ⟨1, _⟩ => divP 5 (w 0)
    | ⟨2, _⟩ => fun _ => 0
    | ⟨3, _⟩ => fun _ => 0

lemma isOP5_liftM {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q} (a : Fin 6)
    (ha : s.hasVert a) {w : Fin 4 → Exp6 → k} (hw : ∀ r, IsOP5 k (d + 1) s (w r)) (r : Fin 4) :
    IsOP5 k d s (liftM a w r) := by
  have hd : d + 1 - 1 = d := by omega
  have hdiv : ∀ j, IsOP5 k d s (divP a (w j)) := fun j => by
    have := isOP5_divP a ha (hw j); rwa [hd] at this
  fin_cases a <;> fin_cases r <;>
    dsimp only [liftM] <;>
    first | exact isOP5_zero d s | exact hdiv _ | exact isOP5_neg (hdiv _)

lemma isOP5_liftMtilde {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q} (a : Fin 6)
    (ha : s.hasVert a) {w : Fin 4 → Exp6 → k} (hw : ∀ r, IsOP5 k (d + 1) s (w r)) (r : Fin 4) :
    IsOP5 k d s (liftMtilde a w r) := by
  have hd : d + 1 - 1 = d := by omega
  have hdiv : ∀ j, IsOP5 k d s (divP a (w j)) := fun j => by
    have := isOP5_divP a ha (hw j); rwa [hd] at this
  fin_cases a <;> fin_cases r <;>
    dsimp only [liftMtilde] <;>
    first | exact isOP5_zero d s | exact hdiv _ | exact isOP5_neg (hdiv _)

lemma expUnshift1_expShift1_comm (a b : Fin 6) (α : Exp6) :
    expUnshift1 a (expShift1 b α) = expShift1 b (expUnshift1 a α) := by
  funext i; simp only [expUnshift1, expShift1]; ring

lemma mulP_divP_comm {k : Type} (a b : Fin 6) (f : Exp6 → k) (α : Exp6) :
    mulP a (divP b f) α = divP b (mulP a f) α := by
  simp only [mulP, divP, expUnshift1_expShift1_comm]

lemma matM_liftM_sub {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q} (a : Fin 6)
    (ha : s.hasVert a) {w : Fin 4 → Exp6 → k}
    (hker : ∀ r, IsOGRel k (d + 2) s (matMtilde w r) (fun _ => 0)) (r : Fin 4) :
    IsOGRel k (d + 1) s (matM (liftM a w) r) (w r) := by
  have hdivRel : ∀ j, IsOGRel k (d + 1) s (divP a (matMtilde w j)) (fun _ => 0) := by
    intro j
    obtain ⟨u, hu, heq⟩ := hker j
    refine ⟨divP a u, ?_, fun α => ?_⟩
    · have h1 := isOP5_divP a ha hu
      have hd : d + 2 - 2 - 1 = d + 1 - 2 := by omega
      rwa [hd] at h1
    · rw [sub_zero, ← divP_mulQ]
      simpa [divP, sub_zero] using heq (expUnshift1 a α)
  have hnegRel : ∀ j, IsOGRel k (d + 1) s (fun α => -(divP a (matMtilde w j) α)) (fun _ => 0) := by
    intro j
    obtain ⟨u, hu, heq⟩ := hdivRel j
    refine ⟨fun α => -(u α), isOP5_neg hu, fun α => ?_⟩
    rw [mulQ_neg, ← heq α]; ring
  rw [isOGRel_sub_zero]
  have htry : ∀ (a : Fin 6) (r : Fin 4),
      (fun α => matM (liftM a w) r α - w r α) = (fun _ => 0) ∨
      (∃ j : Fin 4, (fun α => matM (liftM a w) r α - w r α) = divP a (matMtilde w j)) ∨
      (∃ j : Fin 4, (fun α => matM (liftM a w) r α - w r α) = fun α => -(divP a (matMtilde w j) α)) := by
    intro a r
    fin_cases a <;> fin_cases r
    · left; funext α; simp only [matM, liftM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matM, liftM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; left; refine ⟨3, funext fun α => ?_⟩; simp only [matM, liftM, matMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; right; refine ⟨2, funext fun α => ?_⟩; simp only [matM, liftM, matMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matM, liftM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; right; refine ⟨3, funext fun α => ?_⟩; simp only [matM, liftM, matMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matM, liftM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; left; refine ⟨1, funext fun α => ?_⟩; simp only [matM, liftM, matMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matM, liftM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; left; refine ⟨2, funext fun α => ?_⟩; simp only [matM, liftM, matMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; right; refine ⟨1, funext fun α => ?_⟩; simp only [matM, liftM, matMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matM, liftM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; left; refine ⟨3, funext fun α => ?_⟩; simp only [matM, liftM, matMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matM, liftM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matM, liftM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; right; refine ⟨0, funext fun α => ?_⟩; simp only [matM, liftM, matMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; right; refine ⟨2, funext fun α => ?_⟩; simp only [matM, liftM, matMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matM, liftM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; left; refine ⟨0, funext fun α => ?_⟩; simp only [matM, liftM, matMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matM, liftM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; left; refine ⟨1, funext fun α => ?_⟩; simp only [matM, liftM, matMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; right; refine ⟨0, funext fun α => ?_⟩; simp only [matM, liftM, matMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matM, liftM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matM, liftM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
  rcases htry a r with h0 | ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [h0]; exact isOGRel_refl (d + 1) s _
  · rw [hj]; exact hdivRel j
  · rw [hj]; exact hnegRel j

lemma matMtilde_liftMtilde_sub {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q} (a : Fin 6)
    (ha : s.hasVert a) {w : Fin 4 → Exp6 → k}
    (hker : ∀ r, IsOGRel k (d + 2) s (matM w r) (fun _ => 0)) (r : Fin 4) :
    IsOGRel k (d + 1) s (matMtilde (liftMtilde a w) r) (w r) := by
  have hdivRel : ∀ j, IsOGRel k (d + 1) s (divP a (matM w j)) (fun _ => 0) := by
    intro j
    obtain ⟨u, hu, heq⟩ := hker j
    refine ⟨divP a u, ?_, fun α => ?_⟩
    · have h1 := isOP5_divP a ha hu
      have hd : d + 2 - 2 - 1 = d + 1 - 2 := by omega
      rwa [hd] at h1
    · rw [sub_zero, ← divP_mulQ]
      simpa [divP, sub_zero] using heq (expUnshift1 a α)
  have hnegRel : ∀ j, IsOGRel k (d + 1) s (fun α => -(divP a (matM w j) α)) (fun _ => 0) := by
    intro j
    obtain ⟨u, hu, heq⟩ := hdivRel j
    refine ⟨fun α => -(u α), isOP5_neg hu, fun α => ?_⟩
    rw [mulQ_neg, ← heq α]; ring
  rw [isOGRel_sub_zero]
  have htry : ∀ (a : Fin 6) (r : Fin 4),
      (fun α => matMtilde (liftMtilde a w) r α - w r α) = (fun _ => 0) ∨
      (∃ j : Fin 4, (fun α => matMtilde (liftMtilde a w) r α - w r α) = divP a (matM w j)) ∨
      (∃ j : Fin 4, (fun α => matMtilde (liftMtilde a w) r α - w r α) = fun α => -(divP a (matM w j) α)) := by
    intro a r
    fin_cases a <;> fin_cases r
    · right; left; refine ⟨1, funext fun α => ?_⟩; simp only [matMtilde, liftMtilde, matM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; right; refine ⟨0, funext fun α => ?_⟩; simp only [matMtilde, liftMtilde, matM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matMtilde, liftMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matMtilde, liftMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; left; refine ⟨2, funext fun α => ?_⟩; simp only [matMtilde, liftMtilde, matM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matMtilde, liftMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; right; refine ⟨0, funext fun α => ?_⟩; simp only [matMtilde, liftMtilde, matM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matMtilde, liftMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; left; refine ⟨3, funext fun α => ?_⟩; simp only [matMtilde, liftMtilde, matM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matMtilde, liftMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matMtilde, liftMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; right; refine ⟨0, funext fun α => ?_⟩; simp only [matMtilde, liftMtilde, matM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matMtilde, liftMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; left; refine ⟨2, funext fun α => ?_⟩; simp only [matMtilde, liftMtilde, matM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; right; refine ⟨1, funext fun α => ?_⟩; simp only [matMtilde, liftMtilde, matM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matMtilde, liftMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matMtilde, liftMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; left; refine ⟨3, funext fun α => ?_⟩; simp only [matMtilde, liftMtilde, matM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matMtilde, liftMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; right; refine ⟨1, funext fun α => ?_⟩; simp only [matMtilde, liftMtilde, matM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matMtilde, liftMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · left; funext α; simp only [matMtilde, liftMtilde, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; left; refine ⟨3, funext fun α => ?_⟩; simp only [matMtilde, liftMtilde, matM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
    · right; right; refine ⟨2, funext fun α => ?_⟩; simp only [matMtilde, liftMtilde, matM, divP, mulP, expShift1_unshift1, expUnshift1_expShift1_comm, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring
  rcases htry a r with h0 | ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [h0]; exact isOGRel_refl (d + 1) s _
  · rw [hj]; exact hdivRel j
  · rw [hj]; exact hnegRel j

/-! Section 5: General Dimension and Cochain Complex Machinery -/

def HasDim (k : Type) [Field k] (V : Type*) [AddCommGroup V] [Module k V] (n : Nat) : Prop :=
  FiniteDimensional k V ∧ Module.finrank k V = n

lemma hasDim_zero_iff {k : Type} [Field k] {V : Type*} [AddCommGroup V] [Module k V] :
    HasDim k V 0 ↔ Subsingleton V := by
  constructor
  · rintro ⟨hfin, hrank⟩
    exact Module.finrank_zero_iff.mp hrank
  · intro hsub
    refine ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩

lemma hasDim_congr {k : Type} [Field k] {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (e : V ≃ₗ[k] W) {n : Nat} :
    HasDim k V n ↔ HasDim k W n := by
  constructor
  · rintro ⟨hfin, hr⟩
    exact ⟨Module.Finite.equiv e, (e.finrank_eq.symm.trans hr)⟩
  · rintro ⟨hfin, hr⟩
    exact ⟨Module.Finite.equiv e.symm, (e.finrank_eq.trans hr)⟩

lemma hasDim_pi_fin4 {k : Type} [Field k] {V : Type*} [AddCommGroup V] [Module k V] {n : Nat}
    (h : HasDim k V n) : HasDim k (Fin 4 → V) (4 * n) := by
  obtain ⟨hfin, hr⟩ := h
  refine ⟨inferInstance, ?_⟩
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hr]

lemma hasDim_of_ses_left {k : Type} [Field k] {A B C : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : LinearMap.ker g = LinearMap.range f)
    {b c : Nat} (hb : HasDim k B b) (hc : HasDim k C c) :
    c ≤ b ∧ HasDim k A (b - c) := by
  obtain ⟨hfinB, hrB⟩ := hb
  obtain ⟨hfinC, hrC⟩ := hc
  have hfinA : FiniteDimensional k A := Module.Finite.of_injective f hf
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have hrange_g : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr hg
  rw [hrange_g, finrank_top, hex] at h1
  have hrange_f : Module.finrank k (LinearMap.range f) = Module.finrank k A :=
    LinearMap.finrank_range_of_inj hf
  rw [hrange_f, hrB, hrC] at h1
  exact ⟨by omega, hfinA, by omega⟩

lemma hasDim_of_ses_right {k : Type} [Field k] {A B C : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : LinearMap.ker g = LinearMap.range f)
    {a b : Nat} (ha : HasDim k A a) (hb : HasDim k B b) :
    a ≤ b ∧ HasDim k C (b - a) := by
  obtain ⟨hfinA, hrA⟩ := ha
  obtain ⟨hfinB, hrB⟩ := hb
  have hfinC : FiniteDimensional k C := Module.Finite.of_surjective g hg
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have hrange_g : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr hg
  rw [hrange_g, finrank_top, hex] at h1
  have hrange_f : Module.finrank k (LinearMap.range f) = Module.finrank k A :=
    LinearMap.finrank_range_of_inj hf
  rw [hrange_f, hrA, hrB] at h1
  exact ⟨by omega, hfinC, by omega⟩

lemma hasDim_of_fin_equiv {k : Type} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    {ι : Type*} [Fintype ι] (e : V ≃ₗ[k] (ι → k)) : HasDim k V (Fintype.card ι) := by
  rw [hasDim_congr e]
  exact ⟨inferInstance, Module.finrank_pi k⟩

structure Cochain (k : Type) [Field k] where
  C : Nat → Type
  [addCommGroup : ∀ q, AddCommGroup (C q)]
  [module : ∀ q, Module k (C q)]
  d : ∀ q, C q →ₗ[k] C (q + 1)
  d_comp_d : ∀ q (x : C q), d (q + 1) (d q x) = 0

instance {k : Type} [Field k] (X : Cochain k) (q : Nat) : AddCommGroup (X.C q) := X.addCommGroup q
instance {k : Type} [Field k] (X : Cochain k) (q : Nat) : Module k (X.C q) := X.module q

def Cochain.Z {k : Type} [Field k] (X : Cochain k) (q : Nat) : Submodule k (X.C q) :=
  LinearMap.ker (X.d q)

def Cochain.Bsucc {k : Type} [Field k] (X : Cochain k) (q : Nat) : Submodule k (X.Z (q + 1)) where
  carrier := {z | ∃ y : X.C q, X.d q y = z.1}
  add_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, by rw [map_add, hx, hy]; rfl⟩
  zero_mem' := ⟨0, by rw [map_zero]; rfl⟩
  smul_mem' := by
    rintro c a ⟨x, hx⟩
    exact ⟨c • x, by rw [map_smul, hx]; rfl⟩

def Cochain.B {k : Type} [Field k] (X : Cochain k) : ∀ q, Submodule k (X.Z q)
  | 0 => ⊥
  | q + 1 => X.Bsucc q

abbrev Cochain.H {k : Type} [Field k] (X : Cochain k) (q : Nat) : Type :=
  X.Z q ⧸ X.B q

instance {k : Type} [Field k] (X : Cochain k) (q : Nat) : AddCommGroup (X.H q) :=
  Submodule.Quotient.addCommGroup _

instance {k : Type} [Field k] (X : Cochain k) (q : Nat) : Module k (X.H q) :=
  Submodule.Quotient.module _

structure CochainMap {k : Type} [Field k] (X Y : Cochain k) where
  f : ∀ q, X.C q →ₗ[k] Y.C q
  comm : ∀ q (x : X.C q), Y.d q (f q x) = f (q + 1) (X.d q x)

def CochainMap.onZ {k : Type} [Field k] {X Y : Cochain k} (φ : CochainMap X Y) (q : Nat) :
    X.Z q →ₗ[k] Y.Z q where
  toFun z := ⟨φ.f q z.1, by simp [Cochain.Z, φ.comm, show X.d q z.1 = 0 from z.2]⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def CochainMap.onH {k : Type} [Field k] {X Y : Cochain k} (φ : CochainMap X Y) (q : Nat) :
    X.H q →ₗ[k] Y.H q :=
  Submodule.mapQ (X.B q) (Y.B q) (φ.onZ q) (by
    cases q with
    | zero => simp [Cochain.B]
    | succ q =>
      rintro ⟨z, hz⟩ ⟨x, hx⟩
      change ∃ y, Y.d q y = φ.f (q + 1) z
      exact ⟨φ.f q x, by rw [φ.comm, hx]⟩)

structure CochainSES {k : Type} [Field k] (A B C : Cochain k) where
  ι : CochainMap A B
  π : CochainMap B C
  inj : ∀ q, Function.Injective (ι.f q)
  surj : ∀ q, Function.Surjective (π.f q)
  exact : ∀ q, LinearMap.ker (π.f q) = LinearMap.range (ι.f q)

noncomputable def CochainSES.delta {k : Type} [Field k] {A B C : Cochain k}
    (E : CochainSES A B C) (q : Nat) : C.H q →ₗ[k] A.H (q + 1) := by
  have hlift : ∀ z : C.Z q, ∃ a : A.Z (q + 1),
      ∃ b : B.C q, E.π.f q b = z.1 ∧ E.ι.f (q + 1) a.1 = B.d q b := by
    intro ⟨z, hz⟩
    obtain ⟨b, hb⟩ := E.surj q z
    have hker : B.d q b ∈ LinearMap.ker (E.π.f (q + 1)) := by
      simp only [LinearMap.mem_ker, ← E.π.comm, hb]
      exact hz
    rw [E.exact (q + 1)] at hker
    obtain ⟨a, ha⟩ := hker
    have haZ : A.d (q + 1) a = 0 := by
      apply E.inj (q + 2)
      rw [map_zero, ← E.ι.comm, ha, B.d_comp_d]
    exact ⟨⟨a, haZ⟩, b, hb, ha⟩
  have huniq : ∀ (z : C.Z q) (a₁ a₂ : A.Z (q + 1)) (b₁ b₂ : B.C q),
      E.π.f q b₁ = z.1 → E.ι.f (q + 1) a₁.1 = B.d q b₁ →
      E.π.f q b₂ = z.1 → E.ι.f (q + 1) a₂.1 = B.d q b₂ →
      Submodule.Quotient.mk (p := A.B (q + 1)) a₁ = Submodule.Quotient.mk (p := A.B (q + 1)) a₂ := by
    intro z a₁ a₂ b₁ b₂ hb1 ha1 hb2 ha2
    rw [Submodule.Quotient.eq]
    have hker : b₁ - b₂ ∈ LinearMap.ker (E.π.f q) := by
      simp [LinearMap.mem_ker, hb1, hb2]
    rw [E.exact q] at hker
    obtain ⟨a₀, ha₀⟩ := hker
    change ∃ x : A.C q, A.d q x = a₁.1 - a₂.1
    refine ⟨a₀, ?_⟩
    apply E.inj (q + 1)
    rw [← E.ι.comm, ha₀]; simp only [map_sub, Submodule.coe_sub, ha1, ha2]
  let g : C.Z q →ₗ[k] A.H (q + 1) := {
    toFun := fun z => Submodule.Quotient.mk (p := A.B (q + 1)) (Classical.choose (hlift z))
    map_add' := fun z₁ z₂ => by
      obtain ⟨b₁, hb1, ha1⟩ := Classical.choose_spec (hlift z₁)
      obtain ⟨b₂, hb2, ha2⟩ := Classical.choose_spec (hlift z₂)
      obtain ⟨b12, hb12, ha12⟩ := Classical.choose_spec (hlift (z₁ + z₂))
      rw [← Submodule.Quotient.mk_add]
      exact huniq (z₁ + z₂) _ _ b12 (b₁ + b₂) hb12 ha12
        (by simp [hb1, hb2]) (by simp [ha1, ha2])
    map_smul' := fun c z => by
      obtain ⟨b, hb, ha⟩ := Classical.choose_spec (hlift z)
      obtain ⟨bc, hbc, hac⟩ := Classical.choose_spec (hlift (c • z))
      simp only [RingHom.id_apply]
      rw [← Submodule.Quotient.mk_smul]
      exact huniq (c • z) _ _ bc (c • b) hbc hac
        (by simp [hb]) (by simp [ha])
  }
  refine Submodule.liftQ (C.B q) g ?_
  intro z hz
  rw [LinearMap.mem_ker]
  change Submodule.Quotient.mk (p := A.B (q + 1)) (Classical.choose (hlift z)) = 0
  obtain ⟨b, hb, ha⟩ := Classical.choose_spec (hlift z)
  cases q with
  | zero =>
    have hz0 : z = 0 := hz
    have h0 : Submodule.Quotient.mk (p := A.B 1) (0 : A.Z 1) = 0 := rfl
    rw [← h0]
    exact huniq z _ 0 b 0 hb ha (by simp [hz0]) (by simp)
  | succ q =>
    obtain ⟨c, hc⟩ := hz
    obtain ⟨b₀, hb₀⟩ := E.surj q c
    have h0 : Submodule.Quotient.mk (p := A.B (q + 2)) (0 : A.Z (q + 2)) = 0 := rfl
    rw [← h0]
    exact huniq z _ 0 b (B.d q b₀) hb ha
      (by rw [← E.π.comm, hb₀]; exact hc) (by simp [B.d_comp_d])

lemma CochainSES.delta_spec {k : Type} [Field k] {A B C : Cochain k}
    (E : CochainSES A B C) (q : Nat) (z : C.Z q) (a : A.Z (q + 1)) (b : B.C q)
    (hb : E.π.f q b = z.1) (ha : E.ι.f (q + 1) a.1 = B.d q b) :
    E.delta q (Submodule.Quotient.mk z) = Submodule.Quotient.mk a := by
  have hker_mem : ∀ (a₁ a₂ : A.Z (q + 1)) (b₁ b₂ : B.C q),
      E.π.f q b₁ = z.1 → E.ι.f (q + 1) a₁.1 = B.d q b₁ →
      E.π.f q b₂ = z.1 → E.ι.f (q + 1) a₂.1 = B.d q b₂ →
      Submodule.Quotient.mk (p := A.B (q + 1)) a₁ = Submodule.Quotient.mk (p := A.B (q + 1)) a₂ := by
    intro a₁ a₂ b₁ b₂ hb1 ha1 hb2 ha2
    rw [Submodule.Quotient.eq]
    have hker : b₁ - b₂ ∈ LinearMap.ker (E.π.f q) := by simp [LinearMap.mem_ker, hb1, hb2]
    rw [E.exact q] at hker
    obtain ⟨a₀, ha₀⟩ := hker
    refine ⟨a₀, ?_⟩
    apply E.inj (q + 1)
    rw [← E.ι.comm, ha₀]; simp only [map_sub, Submodule.coe_sub, ha1, ha2]
  simp only [CochainSES.delta, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk]
  have hspec := Classical.choose_spec (show ∃ a' : A.Z (q + 1), ∃ b' : B.C q,
    E.π.f q b' = z.1 ∧ E.ι.f (q + 1) a'.1 = B.d q b' from ⟨a, b, hb, ha⟩)
  obtain ⟨b', hb', ha'⟩ := hspec
  exact hker_mem _ a b' b hb' ha' hb ha

lemma CochainSES.inj_zero {k : Type} [Field k] {A B C : Cochain k} (E : CochainSES A B C) :
    Function.Injective (E.ι.onH 0) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearMap.mem_ker, CochainMap.onH, Submodule.mapQ_apply, CochainMap.onZ,
    LinearMap.coe_mk, AddHom.coe_mk] at hx
  rw [Submodule.Quotient.mk_eq_zero] at hx
  have h0 : E.ι.f 0 a = 0 := congrArg Subtype.val hx
  have ha0 : a = 0 := E.inj 0 (by simpa using h0)
  rw [Submodule.Quotient.mk_eq_zero]
  exact Subtype.ext ha0

lemma CochainSES.exact_B {k : Type} [Field k] {A B C : Cochain k} (E : CochainSES A B C) (q : Nat) :
    LinearMap.ker (E.π.onH q) = LinearMap.range (E.ι.onH q) := by
  ext x
  obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearMap.mem_ker, LinearMap.mem_range, CochainMap.onH, Submodule.mapQ_apply,
    CochainMap.onZ, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · intro hx
    rw [Submodule.Quotient.mk_eq_zero] at hx
    cases q with
    | zero =>
      have h0 : E.π.f 0 b = 0 := congrArg Subtype.val hx
      have hmem : b ∈ LinearMap.ker (E.π.f 0) := h0
      rw [E.exact 0] at hmem
      obtain ⟨a, ha⟩ := hmem
      have haZ : A.d 0 a = 0 := by
        apply E.inj 1
        rw [map_zero, ← E.ι.comm, ha]; exact hb
      refine ⟨Submodule.Quotient.mk ⟨a, haZ⟩, ?_⟩
      simp [CochainMap.onZ, ha]
    | succ q =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨b₀, hb₀⟩ := E.surj q c
      have hmem : b - B.d q b₀ ∈ LinearMap.ker (E.π.f (q + 1)) := by
        simp only [LinearMap.mem_ker, map_sub, ← E.π.comm, hb₀]
        change E.π.f (q + 1) b - C.d q c = 0
        rw [hc, sub_self]
      rw [E.exact (q + 1)] at hmem
      obtain ⟨a, ha⟩ := hmem
      have haZ : A.d (q + 1) a = 0 := by
        apply E.inj (q + 2)
        rw [map_zero, ← E.ι.comm, ha, map_sub, B.d_comp_d, sub_zero]
        exact hb
      refine ⟨Submodule.Quotient.mk ⟨a, haZ⟩, ?_⟩
      rw [Submodule.mapQ_apply, Submodule.Quotient.eq]
      refine ⟨-b₀, ?_⟩
      simp only [map_neg]
      change -(B.d q b₀) = E.ι.f (q + 1) a - b
      rw [ha]; abel
  · rintro ⟨y, hy⟩
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have h0 : E.π.f q (E.ι.f q a) = 0 := by
      have : E.ι.f q a ∈ LinearMap.ker (E.π.f q) := by rw [E.exact q]; exact ⟨a, rfl⟩
      exact this
    have key : E.π.onH q (E.ι.onH q (Submodule.Quotient.mk ⟨a, ha⟩)) = 0 := by
      simp only [CochainMap.onH, Submodule.mapQ_apply, CochainMap.onZ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Submodule.Quotient.mk_eq_zero]
      cases q with
      | zero => exact Subtype.ext h0
      | succ q => exact ⟨0, by simp [h0]⟩
    have hy' : E.ι.onH q (Submodule.Quotient.mk ⟨a, ha⟩) = Submodule.Quotient.mk ⟨b, hb⟩ := hy
    rw [hy'] at key
    exact key

lemma CochainSES.exact_C {k : Type} [Field k] {A B C : Cochain k} (E : CochainSES A B C) (q : Nat) :
    LinearMap.ker (E.delta q) = LinearMap.range (E.π.onH q) := by
  ext x
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hx
    obtain ⟨b, hb⟩ := E.surj q c
    have hker : B.d q b ∈ LinearMap.ker (E.π.f (q + 1)) := by
      simp only [LinearMap.mem_ker, ← E.π.comm, hb]; exact hc
    rw [E.exact (q + 1)] at hker
    obtain ⟨a, ha⟩ := hker
    have haZ : A.d (q + 1) a = 0 := by
      apply E.inj (q + 2)
      rw [map_zero, ← E.ι.comm, ha, B.d_comp_d]
    rw [E.delta_spec q ⟨c, hc⟩ ⟨a, haZ⟩ b hb ha] at hx
    rw [Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨a₀, ha₀⟩ := hx
    have hbZ : B.d q (b - E.ι.f q a₀) = 0 := by
      rw [map_sub, E.ι.comm, ha₀, ha, sub_self]
    refine ⟨Submodule.Quotient.mk ⟨b - E.ι.f q a₀, hbZ⟩, ?_⟩
    simp only [CochainMap.onH, Submodule.mapQ_apply, CochainMap.onZ, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1; apply Subtype.ext
    have h0 : E.π.f q (E.ι.f q a₀) = 0 := by
      have : E.ι.f q a₀ ∈ LinearMap.ker (E.π.f q) := by rw [E.exact q]; exact ⟨a₀, rfl⟩
      exact this
    simp [hb, h0]
  · rintro ⟨y, hy⟩
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← hy]
    simp only [CochainMap.onH, Submodule.mapQ_apply, CochainMap.onZ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [E.delta_spec q _ 0 b rfl (by rw [ZeroMemClass.coe_zero, map_zero]; exact (LinearMap.mem_ker.mp hb).symm)]
    rfl

lemma CochainSES.exact_A {k : Type} [Field k] {A B C : Cochain k} (E : CochainSES A B C) (q : Nat) :
    LinearMap.ker (E.ι.onH (q + 1)) = LinearMap.range (E.delta q) := by
  ext x
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hx
    simp only [CochainMap.onH, Submodule.mapQ_apply, CochainMap.onZ, LinearMap.coe_mk, AddHom.coe_mk] at hx
    rw [Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨b, hb⟩ := hx
    have hcZ : C.d q (E.π.f q b) = 0 := by
      rw [E.π.comm, hb]
      have : E.ι.f (q + 1) a ∈ LinearMap.ker (E.π.f (q + 1)) := by rw [E.exact]; exact ⟨a, rfl⟩
      exact this
    refine ⟨Submodule.Quotient.mk ⟨E.π.f q b, hcZ⟩, ?_⟩
    exact E.delta_spec q ⟨E.π.f q b, hcZ⟩ ⟨a, ha⟩ b rfl hb.symm
  · rintro ⟨y, hy⟩
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨b, hb⟩ := E.surj q c
    have hker : B.d q b ∈ LinearMap.ker (E.π.f (q + 1)) := by
      simp only [LinearMap.mem_ker, ← E.π.comm, hb]; exact hc
    rw [E.exact (q + 1)] at hker
    obtain ⟨a', ha'⟩ := hker
    have ha'Z : A.d (q + 1) a' = 0 := by
      apply E.inj (q + 2)
      rw [map_zero, ← E.ι.comm, ha', B.d_comp_d]
    rw [← hy, E.delta_spec q ⟨c, hc⟩ ⟨a', ha'Z⟩ b hb ha']
    simp only [CochainMap.onH, Submodule.mapQ_apply, CochainMap.onZ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨b, ha'.symm⟩

/-! Section 6: Counting Monomials and Binomial Identities -/

lemma binom_eq_choose : ∀ n m : Nat, binom n m = Nat.choose n m
  | _, 0 => by simp [binom]
  | 0, _ + 1 => by simp [binom]
  | n + 1, m + 1 => by simp [binom, Nat.choose_succ_succ, binom_eq_choose n m, binom_eq_choose n (m + 1)]

lemma sum_range_binom (m : Nat) :
    ∀ n : Nat, (∑ b ∈ Finset.range (n + 1), binom (b + m) m) = binom (n + m + 1) (m + 1)
  | 0 => by
    simp only [Finset.range_one, Finset.sum_singleton, zero_add]
    rw [binom_eq_choose, binom_eq_choose, Nat.choose_self, Nat.choose_self]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_binom m n]
    have h3 : binom (n + 1 + m + 1) (m + 1) = binom (n + m + 1) m + binom (n + m + 1) (m + 1) := by
      rw [show n + 1 + m + 1 = (n + m + 1) + 1 by omega]; rfl
    rw [h3, show n + 1 + m = n + m + 1 by omega]; omega

def monoType (m n : Nat) : Type :=
  { α : Fin (m + 1) → Nat // (∑ i : Fin (m + 1), α i) = n }

noncomputable instance (m n : Nat) : Fintype (monoType m n) := by
  let emb : monoType m n ↪ (Fin (m + 1) → Fin (n + 1)) :=
    ⟨fun x i => ⟨x.1 i, by
        have hle : x.1 i ≤ ∑ j : Fin (m + 1), x.1 j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have := x.2
        omega⟩,
      fun x y h => Subtype.ext (funext fun i => by
        have := congrFun h i
        simpa using congrArg Fin.val this)⟩
  exact Fintype.ofInjective emb emb.injective

lemma card_monoType : ∀ m n : Nat, Fintype.card (monoType m n) = binom (n + m) m
  | 0, n => by
    have heq : monoType 0 n ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨fun _ => n, by simp⟩
        left_inv := fun ⟨α, hα⟩ => Subtype.ext (funext fun i => by
          fin_cases i; simpa using hα.symm)
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_unit, binom]
  | m + 1, n => by
    let e : monoType (m + 1) n ≃ Σ b : Fin (n + 1), monoType m b.val :=
      { toFun := fun ⟨α, hα⟩ =>
          ⟨⟨∑ i : Fin (m + 1), α i.succ, by
              rw [Fin.sum_univ_succ] at hα; omega⟩,
            ⟨fun i => α i.succ, rfl⟩⟩
        invFun := fun ⟨b, ⟨β, hβ⟩⟩ =>
          ⟨Fin.cons (n - b.val) β, by
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, hβ]
            omega⟩
        left_inv := fun ⟨α, hα⟩ => by
          apply Subtype.ext; funext i
          refine Fin.cases ?_ ?_ i
          · simp only [Fin.cons_zero]
            rw [Fin.sum_univ_succ] at hα; omega
          · intro j; simp
        right_inv := fun ⟨b, ⟨β, hβ⟩⟩ => by
          ext
          · simp [hβ]
          · simp }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp_rw [card_monoType m]
    have hsum : (∑ b : Fin (n + 1), binom (b.val + m) m) =
        ∑ b ∈ Finset.range (n + 1), binom (b + m) m := by
      exact Fin.sum_univ_eq_sum_range (fun b => binom (b + m) m) (n + 1)
    rw [hsum, sum_range_binom]
    congr 1 <;> omega

/-! Section 7: Čech Cohomology of O_{P^5}(d) -/

def OP5Sub (k : Type) [Field k] (d : Int) (q : Nat) : Submodule k (Simplex q → Exp6 → k) where
  carrier := { c | ∀ s : Simplex q, IsOP5 k d s (c s) }
  add_mem' ha hb s := isOP5_add (ha s) (hb s)
  zero_mem' s := isOP5_zero d s
  smul_mem' a _ hx s := isOP5_smul a (hx s)

def OP5Complex (k : Type) [Field k] (d : Int) : Cochain k where
  C q := OP5Sub k d q
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d q := {
    toFun := fun c => ⟨cechDiff1 c.1, isOP5_cechDiff1 c.2⟩
    map_add' := fun a b => by
      apply Subtype.ext; funext s α
      simp only [cechDiff1_eq_sum, Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun r a => by
      apply Subtype.ext; funext s α
      simp only [cechDiff1_eq_sum, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
  }
  d_comp_d q c := by
    apply Subtype.ext; funext s α
    exact cechDiff1_cechDiff1 c.1 s α

noncomputable def pickNonNeg (α : Exp6) (h : ∃ v : Fin 6, 0 ≤ α v) : Fin 6 :=
  Classical.choose h

lemma pickNonNeg_spec (α : Exp6) (h : ∃ v : Fin 6, 0 ≤ α v) : 0 ≤ α (pickNonNeg α h) :=
  Classical.choose_spec h

lemma op5_vanish_mid (k : Type) [Field k] (d : Int) (q : Nat) (hq1 : 1 ≤ q) (hq4 : q ≤ 4) :
    Subsingleton ((OP5Complex k d).H q) := by
  classical
  cases q with
  | zero => omega
  | succ q =>
    refine ⟨fun x y => ?_⟩
    rw [← sub_eq_zero]
    obtain ⟨⟨c, hcZ⟩, hxy⟩ := Submodule.Quotient.mk_surjective _ (x - y)
    rw [← hxy, Submodule.Quotient.mk_eq_zero]
    have : Finite (Simplex (q + 1)) := simplex_finite (q + 1)
    have : Fintype (Simplex (q + 1)) := Fintype.ofFinite _
    let bfun : Simplex q → Exp6 → k := fun s α =>
      if h : ∃ v : Fin 6, 0 ≤ α v then
        coneOp (pickNonNeg α h) c.1 s α
      else 0
    have hbOP5 : ∀ s : Simplex q, IsOP5 k d s (bfun s) := by
      intro s
      have hsupp : ∃ L : List Exp6, ∀ α, bfun s α ≠ 0 → α ∈ L := by
        let Ls : Simplex (q + 1) → List Exp6 := fun t => Classical.choose (c.2 t).1
        refine ⟨(Finset.univ.toList.map Ls).flatten, fun α hα => ?_⟩
        simp only [bfun] at hα
        split_ifs at hα with h
        · simp only [coneOp] at hα
          split_ifs at hα with hv
          · exact (hα rfl).elim
          · have hne : c.1 (simplexInsert (pickNonNeg α h) s hv) α ≠ 0 := right_ne_zero_of_mul hα
            have hm := Classical.choose_spec (c.2 (simplexInsert (pickNonNeg α h) s hv)).1 α hne
            exact List.mem_flatten.mpr ⟨Ls _, List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ _)), hm⟩
        · exact (hα rfl).elim
      refine ⟨hsupp, fun α hα => ?_, fun α hα a ha => ?_⟩
      · simp only [bfun] at hα
        split_ifs at hα with h
        · simp only [coneOp] at hα
          split_ifs at hα with hv
          · exact (hα rfl).elim
          · exact (c.2 _).2.1 α (right_ne_zero_of_mul hα)
        · exact (hα rfl).elim
      · simp only [bfun] at hα
        split_ifs at hα with h
        · simp only [coneOp] at hα
          split_ifs at hα with hv
          · exact (hα rfl).elim
          · have hm := (c.2 _).2.2 α (right_ne_zero_of_mul hα) a ha
            rw [simplexInsert_hasVert] at hm
            rcases hm with rfl | hs
            · have := pickNonNeg_spec α h; omega
            · exact hs
        · exact (hα rfl).elim
    change ∃ b : (OP5Complex k d).C q, (OP5Complex k d).d q b = c
    refine ⟨⟨bfun, hbOP5⟩, ?_⟩
    apply Subtype.ext; funext s α
    change cechDiff1 bfun s α = c.1 s α
    by_cases h : ∃ v : Fin 6, 0 ≤ α v
    · have hbfun : cechDiff1 bfun s α = cechDiff1 (coneOp (pickNonNeg α h) c.1) s α := by
        simp only [cechDiff1_eq_sum, bfun, h, ↓reduceDIte]
      rw [hbfun]
      have hcd : cechDiff1 c.1 = fun _ _ => 0 := by
        funext t β
        exact congrFun (congrFun (congrArg Subtype.val hcZ) t) β
      have hcone0 : coneOp (pickNonNeg α h) (cechDiff1 c.1) s α = 0 := by
        simp [coneOp, hcd]
      have hadd := cechDiff1_coneOp_add (pickNonNeg α h) c.1 s α
      rw [hcone0, add_zero] at hadd
      exact hadd
    · have hbfun : cechDiff1 bfun s α = 0 := by
        simp only [cechDiff1_eq_sum, bfun, h, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
      rw [hbfun]
      symm
      by_contra hne
      push_neg at h
      have hall : ∀ a : Fin 6, s.hasVert a := fun a => (c.2 s).2.2 α hne a (h a)
      have hcard : Fintype.card (Fin 6) ≤ Fintype.card (Fin (q + 2)) := by
        refine Fintype.card_le_of_surjective s.verts (fun a => hall a)
      simp only [Fintype.card_fin] at hcard
      omega

lemma op5_vanish_ge_6 (k : Type) [Field k] (d : Int) (q : Nat) (hq : 6 ≤ q) :
    Subsingleton ((OP5Complex k d).H q) := by
  have : IsEmpty (Simplex q) := simplex_isEmpty_of_ge_6 hq
  have : Subsingleton ((OP5Complex k d).C q) :=
    ⟨fun a b => Subtype.ext (funext fun s => isEmptyElim s)⟩
  have : Subsingleton ((OP5Complex k d).Z q) := inferInstance
  exact ⟨fun x y => by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [Subsingleton.elim a b]⟩

def simplex0 (a : Fin 6) : Simplex 0 where
  verts _ := a
  strictMono _ _ h := by omega

def simplex1 (a b : Fin 6) (hab : a.val < b.val) : Simplex 1 where
  verts i := if i.val = 0 then a else b
  strictMono i j hij := by fin_cases i <;> fin_cases j <;> simp_all

lemma sum_fin6 (g : Fin (5 + 1) → Nat) :
    (∑ i : Fin (5 + 1), g i) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 := by
  exact Fin.sum_univ_six g

lemma op5_H0_dim (k : Type) [Field k] (d : Int) :
    HasDim k ((OP5Complex k d).H 0) (if 0 ≤ d then binom (d.toNat + 5) 5 else 0) := by
  by_cases hd : 0 ≤ d
  · simp only [hd, ↓reduceIte]
    let toFunL : (OP5Complex k d).H 0 →ₗ[k] (monoType 5 d.toNat → k) :=
      Submodule.liftQ (p := (OP5Complex k d).B 0)
        { toFun := fun z α => z.1.1 (simplex0 0) (fun i => (α.1 i : Int))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        (by simp [Cochain.B])
    have heq : (OP5Complex k d).H 0 ≃ₗ[k] (monoType 5 d.toNat → k) := {
      toFun := toFunL
      map_add' := toFunL.map_add
      map_smul' := toFunL.map_smul
      invFun := fun f =>
        Submodule.Quotient.mk ⟨⟨fun _ α =>
          if h : (∀ i : Fin 6, 0 ≤ α i) ∧ expDeg α = d then
            f ⟨fun i => (α i).toNat, by
              have h1 := h.1; have h2 := h.2
              rw [sum_fin6]
              simp only [expDeg] at h2
              have h0 := h1 0; have h1' := h1 1; have h2' := h1 2
              have h3 := h1 3; have h4 := h1 4; have h5 := h1 5
              omega⟩
          else 0, by
            intro s
            refine ⟨⟨Finset.univ.toList.map (fun α : monoType 5 d.toNat => fun i => (α.1 i : Int)),
              fun α hα => ?_⟩, fun α hα => ?_, fun α hα a ha => ?_⟩
            · dsimp only at hα
              split_ifs at hα with h
              · refine List.mem_map.mpr ⟨⟨fun i => (α i).toNat, by
                  have h1 := h.1; have h2 := h.2
                  rw [sum_fin6]
                  simp only [expDeg] at h2
                  have h0 := h1 0; have h1' := h1 1; have h2' := h1 2
                  have h3 := h1 3; have h4 := h1 4; have h5 := h1 5
                  omega⟩, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
                funext i; have := h.1 i; show ((α i).toNat : Int) = α i; omega
              · exact (hα rfl).elim
            · dsimp only at hα
              split_ifs at hα with h
              · exact h.2
              · exact (hα rfl).elim
            · dsimp only at hα
              split_ifs at hα with h
              · have := h.1 a; omega
              · exact (hα rfl).elim⟩, by
            apply Subtype.ext; funext s α
            show cechDiff1 _ s α = (0 : k)
            simp [cechDiff1, altSum]⟩
      left_inv := fun x => by
        obtain ⟨⟨⟨c, hcOP⟩, hcZ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        simp only [toFunL, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk]
        congr 1; apply Subtype.ext; apply Subtype.ext; funext s α
        have hconst : ∀ t₁ t₂ : Simplex 0, c t₁ α = c t₂ α := by
          intro t₁ t₂
          by_cases h : t₁.verts 0 = t₂.verts 0
          · have : t₁ = t₂ := simplex_ext (funext fun i => by fin_cases i; exact h)
            rw [this]
          · have hne : (t₁.verts 0).val ≠ (t₂.verts 0).val := fun he => h (Fin.ext he)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hz := congrFun (congrFun (congrArg Subtype.val hcZ) (simplex1 (t₁.verts 0) (t₂.verts 0) hlt)) α
              change cechDiff1 c (simplex1 (t₁.verts 0) (t₂.verts 0) hlt) α = 0 at hz
              simp only [cechDiff1, altSum, sub_zero] at hz
              have hf0 : (simplex1 (t₁.verts 0) (t₂.verts 0) hlt).face 0 = t₂ := by
                apply simplex_ext; funext i; fin_cases i; rfl
              have hf1 : (simplex1 (t₁.verts 0) (t₂.verts 0) hlt).face 1 = t₁ := by
                apply simplex_ext; funext i; fin_cases i; rfl
              rw [Fin.succ_zero_eq_one, hf0, hf1] at hz
              exact (sub_eq_zero.mp hz).symm
            · have hz := congrFun (congrFun (congrArg Subtype.val hcZ) (simplex1 (t₂.verts 0) (t₁.verts 0) hgt)) α
              change cechDiff1 c (simplex1 (t₂.verts 0) (t₁.verts 0) hgt) α = 0 at hz
              simp only [cechDiff1, altSum, sub_zero] at hz
              have hf0 : (simplex1 (t₂.verts 0) (t₁.verts 0) hgt).face 0 = t₁ := by
                apply simplex_ext; funext i; fin_cases i; rfl
              have hf1 : (simplex1 (t₂.verts 0) (t₁.verts 0) hgt).face 1 = t₂ := by
                apply simplex_ext; funext i; fin_cases i; rfl
              rw [Fin.succ_zero_eq_one, hf0, hf1] at hz
              exact sub_eq_zero.mp hz
        by_cases h : (∀ i : Fin 6, 0 ≤ α i) ∧ expDeg α = d
        · dsimp only; rw [dif_pos h]
          have hαeq : (fun i : Fin 6 => ((α i).toNat : Int)) = α := by
            funext i; have := h.1 i; omega
          show c (simplex0 0) (fun i => ((α i).toNat : Int)) = c s α
          rw [hαeq, hconst (simplex0 0) s]
        · dsimp only; rw [dif_neg h]
          symm
          by_contra hne
          apply h
          refine ⟨fun i => ?_, (hcOP s).2.1 α hne⟩
          by_contra hlt
          push_neg at hlt
          have hne0 : c (simplex0 (if i = 0 then 1 else 0)) α ≠ 0 := by
            rw [hconst _ s]; exact hne
          obtain ⟨j, hj⟩ := (hcOP (simplex0 (if i = 0 then 1 else 0))).2.2 α hne0 i hlt
          simp only [simplex0] at hj
          split_ifs at hj with hi0
          · rw [hi0] at hj; exact absurd hj (by decide)
          · exact hi0 hj.symm
      right_inv := fun f => by
        funext ⟨α, hα⟩
        have h : (∀ i : Fin 6, 0 ≤ (α i : Int)) ∧ expDeg (fun i => (α i : Int)) = d := by
          refine ⟨fun i => Int.natCast_nonneg _, ?_⟩
          rw [sum_fin6] at hα
          simp only [expDeg]
          omega
        show dite _ _ _ = f ⟨α, hα⟩
        rw [dif_pos h]
        congr 1
    }
    have hdim := hasDim_of_fin_equiv heq
    rwa [card_monoType] at hdim
  · simp only [hd, ↓reduceIte, hasDim_zero_iff]
    refine ⟨fun x y => ?_⟩
    rw [← sub_eq_zero]
    obtain ⟨⟨⟨c, hcOP⟩, hcZ⟩, hxy⟩ := Submodule.Quotient.mk_surjective _ (x - y)
    rw [← hxy, Submodule.Quotient.mk_eq_zero]
    apply Subtype.ext; apply Subtype.ext; funext s α
    have hconst : ∀ t₁ t₂ : Simplex 0, c t₁ α = c t₂ α := by
      intro t₁ t₂
      by_cases h : t₁.verts 0 = t₂.verts 0
      · have : t₁ = t₂ := simplex_ext (funext fun i => by fin_cases i; exact h)
        rw [this]
      · have hne : (t₁.verts 0).val ≠ (t₂.verts 0).val := fun he => h (Fin.ext he)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hz := congrFun (congrFun (congrArg Subtype.val hcZ) (simplex1 (t₁.verts 0) (t₂.verts 0) hlt)) α
          change cechDiff1 c (simplex1 (t₁.verts 0) (t₂.verts 0) hlt) α = 0 at hz
          simp only [cechDiff1, altSum, sub_zero] at hz
          have hf0 : (simplex1 (t₁.verts 0) (t₂.verts 0) hlt).face 0 = t₂ := by
            apply simplex_ext; funext i; fin_cases i; rfl
          have hf1 : (simplex1 (t₁.verts 0) (t₂.verts 0) hlt).face 1 = t₁ := by
            apply simplex_ext; funext i; fin_cases i; rfl
          rw [Fin.succ_zero_eq_one, hf0, hf1] at hz; exact (sub_eq_zero.mp hz).symm
        · have hz := congrFun (congrFun (congrArg Subtype.val hcZ) (simplex1 (t₂.verts 0) (t₁.verts 0) hgt)) α
          change cechDiff1 c (simplex1 (t₂.verts 0) (t₁.verts 0) hgt) α = 0 at hz
          simp only [cechDiff1, altSum, sub_zero] at hz
          have hf0 : (simplex1 (t₂.verts 0) (t₁.verts 0) hgt).face 0 = t₁ := by
            apply simplex_ext; funext i; fin_cases i; rfl
          have hf1 : (simplex1 (t₂.verts 0) (t₁.verts 0) hgt).face 1 = t₂ := by
            apply simplex_ext; funext i; fin_cases i; rfl
          rw [Fin.succ_zero_eq_one, hf0, hf1] at hz; exact sub_eq_zero.mp hz
    by_contra hne
    have hdeg := (hcOP s).2.1 α hne
    have hall : ∀ i : Fin 6, 0 ≤ α i := by
      intro i; by_contra hlt; push_neg at hlt
      have hne0 : c (simplex0 (if i = 0 then 1 else 0)) α ≠ 0 := by rw [hconst _ s]; exact hne
      obtain ⟨j, hj⟩ := (hcOP (simplex0 (if i = 0 then 1 else 0))).2.2 α hne0 i hlt
      simp only [simplex0] at hj
      split_ifs at hj with hi0
      · rw [hi0] at hj; exact absurd hj (by decide)
      · exact hi0 hj.symm
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
    have h3 := hall 3; have h4 := hall 4; have h5 := hall 5
    simp only [expDeg] at hdeg
    omega

lemma op5_H5_coboundary_iff {k : Type} [Field k] {d : Int} (c : (OP5Complex k d).Z 5) :
    c ∈ (OP5Complex k d).B 5 ↔ ∀ α : Exp6, (∀ i : Fin 6, α i ≤ -1) → c.1.1 sTop α = 0 := by
  classical
  constructor
  · rintro ⟨b, hb⟩ α hneg
    have hcech : cechDiff1 b.1 sTop α = c.1.1 sTop α := congrFun (congrFun (congrArg Subtype.val hb) sTop) α
    rw [← hcech, cechDiff1_eq_sum]
    apply Finset.sum_eq_zero
    intro j _
    suffices h0 : b.1 (sTop.face j) α = 0 by simp [h0]
    by_contra hne
    have hv := (b.2 (sTop.face j)).2.2 α hne j (by have := hneg j; omega)
    have ⟨hnot, _, _, _⟩ := simplex_face_hasVert_eq j sTop j rfl
    exact hnot hv
  · intro hzero
    let bfun : Simplex 4 → Exp6 → k := fun s α =>
      if h : ∃ v : Fin 6, 0 ≤ α v then
        coneOp (pickNonNeg α h) c.1.1 s α
      else 0
    have hbOP5 : ∀ s : Simplex 4, IsOP5 k d s (bfun s) := by
      intro s
      obtain ⟨⟨L, hL⟩, hdeg, hpole⟩ := c.1.2 sTop
      refine ⟨⟨L, fun α hα => ?_⟩, fun α hα => ?_, fun α hα a ha => ?_⟩
      · simp only [bfun] at hα
        split_ifs at hα with h
        · simp only [coneOp] at hα
          split_ifs at hα with hv
          · exact (hα rfl).elim
          · rw [simplex_eq_sTop (simplexInsert (pickNonNeg α h) s hv)] at hα
            exact hL α (right_ne_zero_of_mul hα)
        · exact (hα rfl).elim
      · simp only [bfun] at hα
        split_ifs at hα with h
        · simp only [coneOp] at hα
          split_ifs at hα with hv
          · exact (hα rfl).elim
          · rw [simplex_eq_sTop (simplexInsert (pickNonNeg α h) s hv)] at hα
            exact hdeg α (right_ne_zero_of_mul hα)
        · exact (hα rfl).elim
      · simp only [bfun] at hα
        split_ifs at hα with h
        · simp only [coneOp] at hα
          split_ifs at hα with hv
          · exact (hα rfl).elim
          · have hm := (c.1.2 _).2.2 α (right_ne_zero_of_mul hα) a ha
            rw [simplexInsert_hasVert] at hm
            rcases hm with rfl | hs
            · have := pickNonNeg_spec α h; omega
            · exact hs
        · exact (hα rfl).elim
    change ∃ b : (OP5Complex k d).C 4, (OP5Complex k d).d 4 b = c.1
    refine ⟨⟨bfun, hbOP5⟩, ?_⟩
    apply Subtype.ext; funext s α
    rw [simplex_eq_sTop s]
    change cechDiff1 bfun sTop α = c.1.1 sTop α
    by_cases h : ∃ v : Fin 6, 0 ≤ α v
    · have hbfun : cechDiff1 bfun sTop α = cechDiff1 (coneOp (pickNonNeg α h) c.1.1) sTop α := by
        simp only [cechDiff1_eq_sum, bfun, h, ↓reduceDIte]
      rw [hbfun]
      have hcone0 : coneOp (pickNonNeg α h) (cechDiff1 c.1.1) sTop α = 0 := by
        have htop : sTop.hasVert (pickNonNeg α h) := ⟨pickNonNeg α h, rfl⟩
        simp [coneOp, htop]
      have hadd := cechDiff1_coneOp_add (pickNonNeg α h) c.1.1 sTop α
      rw [hcone0, add_zero] at hadd
      exact hadd
    · have hbfun : cechDiff1 bfun sTop α = 0 := by
        simp only [cechDiff1_eq_sum, bfun, h, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
      rw [hbfun]
      symm
      apply hzero α
      intro i; push_neg at h; have := h i; omega

lemma op5_H5_dim (k : Type) [Field k] (d : Int) :
    HasDim k ((OP5Complex k d).H 5) (if d ≤ -6 then binom ((-d - 1).toNat) 5 else 0) := by
  by_cases hd : d ≤ -6
  · simp only [hd, ↓reduceIte]
    have hto : (-d - 6).toNat + 5 = (-d - 1).toNat := by omega
    let toFunL : (OP5Complex k d).H 5 →ₗ[k] (monoType 5 (-d - 6).toNat → k) :=
      Submodule.liftQ (p := (OP5Complex k d).B 5)
        { toFun := fun z α => z.1.1 sTop (fun i => -((α.1 i : Int) + 1))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        (by
          intro z hz
          rw [LinearMap.mem_ker]
          funext α
          exact (op5_H5_coboundary_iff z).mp hz _ (fun i => by omega))
    have heq : (OP5Complex k d).H 5 ≃ₗ[k] (monoType 5 (-d - 6).toNat → k) := {
      toFun := toFunL
      map_add' := toFunL.map_add
      map_smul' := toFunL.map_smul
      invFun := fun f =>
        Submodule.Quotient.mk ⟨⟨fun _ α =>
          if h : (∀ i : Fin 6, α i ≤ -1) ∧ expDeg α = d then
            f ⟨fun i => (-α i - 1).toNat, by
              have h1 := h.1; have h2 := h.2
              rw [sum_fin6]
              simp only [expDeg] at h2
              have h0 := h1 0; have h1' := h1 1; have h2' := h1 2
              have h3 := h1 3; have h4 := h1 4; have h5 := h1 5
              omega⟩
          else 0, by
            intro s
            refine ⟨⟨Finset.univ.toList.map (fun α : monoType 5 (-d - 6).toNat => fun i => -((α.1 i : Int) + 1)),
              fun α hα => ?_⟩, fun α hα => ?_, fun α hα a ha => ?_⟩
            · dsimp only at hα
              split_ifs at hα with h
              · refine List.mem_map.mpr ⟨⟨fun i => (-α i - 1).toNat, by
                  have h1 := h.1; have h2 := h.2
                  rw [sum_fin6]
                  simp only [expDeg] at h2
                  have h0 := h1 0; have h1' := h1 1; have h2' := h1 2
                  have h3 := h1 3; have h4 := h1 4; have h5 := h1 5
                  omega⟩, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
                funext i; have := h.1 i; show -(((-α i - 1).toNat : Int) + 1) = α i; omega
              · exact (hα rfl).elim
            · dsimp only at hα
              split_ifs at hα with h
              · exact h.2
              · exact (hα rfl).elim
            · rw [simplex_eq_sTop s]; exact ⟨a, rfl⟩⟩, by
            apply Subtype.ext; funext s
            have := simplex_isEmpty_of_ge_6 (q := 6) (by omega)
            exact isEmptyElim s⟩
      left_inv := fun x => by
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        simp only [toFunL, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Submodule.Quotient.eq]
        rw [op5_H5_coboundary_iff]
        intro α hneg
        change _ - z.1.1 sTop α = 0
        by_cases hdeg : expDeg α = d
        · have h : (∀ i : Fin 6, α i ≤ -1) ∧ expDeg α = d := ⟨hneg, hdeg⟩
          dsimp only; rw [dif_pos h]
          have hαeq : (fun i : Fin 6 => -(((-α i - 1).toNat : Int) + 1)) = α := by
            funext i; have := hneg i; omega
          show z.1.1 sTop (fun i : Fin 6 => -(((-α i - 1).toNat : Int) + 1)) - z.1.1 sTop α = 0
          rw [hαeq, sub_self]
        · have h : ¬ ((∀ i : Fin 6, α i ≤ -1) ∧ expDeg α = d) := fun h' => hdeg h'.2
          dsimp only; rw [dif_neg h]
          have hz0 : z.1.1 sTop α = 0 := by
            by_contra hne; exact hdeg ((z.1.2 sTop).2.1 α hne)
          simp [hz0]
      right_inv := fun f => by
        funext ⟨α, hα⟩
        have h : (∀ i : Fin 6, -((α i : Int) + 1) ≤ -1) ∧ expDeg (fun i => -((α i : Int) + 1)) = d := by
          refine ⟨fun i => by omega, ?_⟩
          rw [sum_fin6] at hα
          simp only [expDeg]
          omega
        show dite _ _ _ = f ⟨α, hα⟩
        rw [dif_pos h]
        congr 1; apply Subtype.ext; funext i; show (-(-((α i : Int) + 1)) - 1).toNat = α i; omega
    }
    have hdim := hasDim_of_fin_equiv heq
    rwa [card_monoType, hto] at hdim
  · simp only [hd, ↓reduceIte, hasDim_zero_iff]
    refine ⟨fun x y => ?_⟩
    rw [← sub_eq_zero]
    obtain ⟨z, hxy⟩ := Submodule.Quotient.mk_surjective _ (x - y)
    rw [← hxy, Submodule.Quotient.mk_eq_zero, op5_H5_coboundary_iff]
    intro α hneg
    by_contra hne
    have hdeg := (z.1.2 sTop).2.1 α hne
    have h0 := hneg 0; have h1 := hneg 1; have h2 := hneg 2
    have h3 := hneg 3; have h4 := hneg 4; have h5 := hneg 5
    simp only [expDeg] at hdeg
    omega

/-! Section 8: Čech Cohomology of O_G(d) -/

def mulQMap (k : Type) [Field k] (d : Int) : CochainMap (OP5Complex k (d - 2)) (OP5Complex k d) where
  f q := {
    toFun := fun c => ⟨fun s => mulQ (c.1 s), fun s => isOP5_mulQ (c.2 s)⟩
    map_add' := fun a b => by apply Subtype.ext; funext s α; exact mulQ_add (a.1 s) (b.1 s) α
    map_smul' := fun r a => by
      apply Subtype.ext; funext s α
      change mulQ (fun β => r * a.1 s β) α = r * mulQ (a.1 s) α
      exact mulQ_smul r (a.1 s) α
  }
  comm q c := by
    apply Subtype.ext; funext s α
    show cechDiff1 (fun s => mulQ (c.1 s)) s α = mulQ (fun β => cechDiff1 c.1 s β) α
    simp only [mulQ, cechDiff1_eq_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring

lemma mulQMap_inj (k : Type) [Field k] (d : Int) (q : Nat) :
    Function.Injective ((mulQMap k d).f q) := by
  intro a b hab
  apply Subtype.ext; funext s α
  have h0 : ∀ β, mulQ (fun γ => a.1 s γ - b.1 s γ) β = 0 := by
    intro β
    rw [mulQ_sub]
    have h := congrFun (congrFun (congrArg Subtype.val hab) s) β
    exact sub_eq_zero.mpr h
  have hdiff := mulQ_injective (isOP5_sub (a.2 s) (b.2 s)).1 h0 α
  exact sub_eq_zero.mp hdiff

def OGComplex (k : Type) [Field k] (d : Int) : Cochain k where
  C q := (OP5Complex k d).C q ⧸ LinearMap.range ((mulQMap k d).f q)
  addCommGroup _ := Submodule.Quotient.addCommGroup _
  module _ := Submodule.Quotient.module _
  d q := Submodule.mapQ (LinearMap.range ((mulQMap k d).f q))
    (LinearMap.range ((mulQMap k d).f (q + 1))) ((OP5Complex k d).d q) (by
    intro x hx
    rw [Submodule.mem_comap]
    obtain ⟨c, rfl⟩ := hx
    exact ⟨(OP5Complex k (d - 2)).d q c, ((mulQMap k d).comm q c).symm⟩)
  d_comp_d q x := by
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [Submodule.mapQ_apply, (OP5Complex k d).d_comp_d, Submodule.Quotient.mk_zero]

def OGProj (k : Type) [Field k] (d : Int) : CochainMap (OP5Complex k d) (OGComplex k d) where
  f q := Submodule.mkQ _
  comm _ _ := rfl

def OGSES (k : Type) [Field k] (d : Int) :
    CochainSES (OP5Complex k (d - 2)) (OP5Complex k d) (OGComplex k d) where
  ι := mulQMap k d
  π := OGProj k d
  inj := mulQMap_inj k d
  surj q := Submodule.mkQ_surjective (LinearMap.range ((mulQMap k d).f q))
  exact q := Submodule.ker_mkQ (LinearMap.range ((mulQMap k d).f q))

lemma og_mk_surj {k : Type} [Field k] {d : Int} {q : Nat} (x : (OGComplex k d).C q) :
    ∃ c : (OP5Complex k d).C q, (OGProj k d).f q c = x :=
  (OGSES k d).surj q x

lemma op5_H5_mulQ_surj (k : Type) [Field k] (d : Int) :
    Function.Surjective ((mulQMap k d).onH 5) := by
  classical
  have hsingle : ∀ (m : Nat) (β : Exp6),
      (∀ i : Fin 6, β i ≤ -1) → expDeg β = d → (-β 1 - β 2).toNat = m →
      ∃ h : (OP5Complex k (d - 2)).Z 5,
        ∀ γ : Exp6, (∀ i : Fin 6, γ i ≤ -1) →
          mulQ (h.1.1 sTop) γ = if γ = β then 1 else 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro β hneg hdeg hm
      let α : Exp6 := fun i => β i - (if i = 0 then 1 else 0) - (if i = 5 then 1 else 0)
      have hαdeg : expDeg α = d - 2 := by
        simp only [expDeg, α] at hdeg ⊢; norm_num; omega
      let h0 : (OP5Complex k (d - 2)).Z 5 :=
        ⟨⟨fun _ γ => if γ = α then 1 else 0, by
          intro s
          refine ⟨⟨[α], fun γ hγ => ?_⟩, fun γ hγ => ?_, fun γ hγ a _ => ?_⟩
          · dsimp only at hγ
            split_ifs at hγ with heq
            · simp [heq]
            · exact (hγ rfl).elim
          · dsimp only at hγ
            split_ifs at hγ with heq
            · rw [heq]; exact hαdeg
            · exact (hγ rfl).elim
          · rw [simplex_eq_sTop s]; exact ⟨a, rfl⟩⟩, by
          apply Subtype.ext; funext s
          have := simplex_isEmpty_of_ge_6 (q := 6) (by omega); exact isEmptyElim s⟩
      let β1 : Exp6 := fun i => α i + (if i = 1 then 1 else 0) + (if i = 4 then 1 else 0)
      let β2 : Exp6 := fun i => α i + (if i = 2 then 1 else 0) + (if i = 3 then 1 else 0)
      have hq0 : ∀ γ : Exp6, mulQ (h0.1.1 sTop) γ =
          (if γ = β then 1 else 0) - (if γ = β1 then 1 else 0) + (if γ = β2 then 1 else 0) := by
        intro γ
        simp only [mulQ, h0]
        have e05 : expShift 0 5 γ = α ↔ γ = β := by
          constructor <;> intro he <;> funext i
          · have := congrFun he i; simp only [expShift, α] at this; split_ifs at this <;> omega
          · rw [he]; simp only [expShift, α]
        have e14 : expShift 1 4 γ = α ↔ γ = β1 := by
          constructor <;> intro he <;> funext i
          · have := congrFun he i; simp only [expShift] at this; simp only [β1]; split_ifs at this ⊢ <;> omega
          · rw [he]; simp only [expShift, β1]; split_ifs <;> omega
        have e23 : expShift 2 3 γ = α ↔ γ = β2 := by
          constructor <;> intro he <;> funext i
          · have := congrFun he i; simp only [expShift] at this; simp only [β2]; split_ifs at this ⊢ <;> omega
          · rw [he]; simp only [expShift, β2]; split_ifs <;> omega
        simp only [e05, e14, e23]
      have h1 : ∃ h1 : (OP5Complex k (d - 2)).Z 5,
          ∀ γ, (∀ i, γ i ≤ -1) → mulQ (h1.1.1 sTop) γ = if γ = β1 then 1 else 0 := by
        by_cases hneg1 : ∀ i : Fin 6, β1 i ≤ -1
        · have hdeg1 : expDeg β1 = d := by
            simp only [expDeg, β1, α] at hdeg ⊢; norm_num; omega
          have hm1 : (-β1 1 - β1 2).toNat < m := by
            have h1' : β1 1 = β 1 + 1 := by simp [β1, α]
            have h2' : β1 2 = β 2 := by simp [β1, α]
            have := hneg 1; have := hneg 2
            omega
          exact ih _ hm1 β1 hneg1 hdeg1 rfl
        · refine ⟨0, fun γ hγ => ?_⟩
          have hne : γ ≠ β1 := fun he => hneg1 (he ▸ hγ)
          change mulQ (fun _ => 0) γ = if γ = β1 then 1 else 0
          simp [hne, mulQ]
      have h2 : ∃ h2 : (OP5Complex k (d - 2)).Z 5,
          ∀ γ, (∀ i, γ i ≤ -1) → mulQ (h2.1.1 sTop) γ = if γ = β2 then 1 else 0 := by
        by_cases hneg2 : ∀ i : Fin 6, β2 i ≤ -1
        · have hdeg2 : expDeg β2 = d := by
            simp only [expDeg, β2, α] at hdeg ⊢; norm_num; omega
          have hm2 : (-β2 1 - β2 2).toNat < m := by
            have h1' : β2 1 = β 1 := by simp [β2, α]
            have h2' : β2 2 = β 2 + 1 := by simp [β2, α]
            have := hneg 1; have := hneg 2
            omega
          exact ih _ hm2 β2 hneg2 hdeg2 rfl
        · refine ⟨0, fun γ hγ => ?_⟩
          have hne : γ ≠ β2 := fun he => hneg2 (he ▸ hγ)
          change mulQ (fun _ => 0) γ = if γ = β2 then 1 else 0
          simp [hne, mulQ]
      obtain ⟨h1, hh1⟩ := h1
      obtain ⟨h2, hh2⟩ := h2
      refine ⟨h0 + h1 - h2, fun γ hγ => ?_⟩
      change mulQ (fun δ => h0.1.1 sTop δ + h1.1.1 sTop δ - h2.1.1 sTop δ) γ = _
      rw [mulQ_sub, mulQ_add, hq0 γ, hh1 γ hγ, hh2 γ hγ]
      ring
  intro y
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨L, hL⟩ := (z.1.2 sTop).1
  let S : Finset Exp6 := L.toFinset.filter (fun β => z.1.1 sTop β ≠ 0 ∧ ∀ i : Fin 6, β i ≤ -1)
  have hex : ∀ β ∈ S, ∃ h : (OP5Complex k (d - 2)).Z 5,
      ∀ γ, (∀ i, γ i ≤ -1) → mulQ (h.1.1 sTop) γ = if γ = β then 1 else 0 := by
    intro β hβ
    have ⟨_, hne, hneg⟩ := Finset.mem_filter.mp hβ
    exact hsingle _ β hneg ((z.1.2 sTop).2.1 β hne) rfl
  let hsum : (OP5Complex k (d - 2)).Z 5 :=
    ∑ β ∈ S.attach, z.1.1 sTop β.1 • Classical.choose (hex β.1 β.2)
  refine ⟨Submodule.Quotient.mk hsum, ?_⟩
  simp only [CochainMap.onH, Submodule.mapQ_apply, CochainMap.onZ, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Submodule.Quotient.eq, op5_H5_coboundary_iff]
  intro γ hγ
  change mulQ (hsum.1.1 sTop) γ - z.1.1 sTop γ = 0
  have hmulsum : mulQ (hsum.1.1 sTop) γ =
      ∑ β ∈ S.attach, z.1.1 sTop β.1 * mulQ ((Classical.choose (hex β.1 β.2)).1.1 sTop) γ := by
    have heval : ∀ (T : Finset { x // x ∈ S }),
        mulQ ((∑ β ∈ T, z.1.1 sTop β.1 • Classical.choose (hex β.1 β.2)).1.1 sTop) γ =
        ∑ β ∈ T, z.1.1 sTop β.1 * mulQ ((Classical.choose (hex β.1 β.2)).1.1 sTop) γ := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        change mulQ (fun _ => 0) γ = 0
        exact mulQ_zero γ
      | insert a T ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hadd : ((z.1.1 sTop a.1 • Classical.choose (hex a.1 a.2) +
            ∑ β ∈ T, z.1.1 sTop β.1 • Classical.choose (hex β.1 β.2)).1.1 sTop) =
            fun δ => z.1.1 sTop a.1 * (Classical.choose (hex a.1 a.2)).1.1 sTop δ +
              (∑ β ∈ T, z.1.1 sTop β.1 • Classical.choose (hex β.1 β.2)).1.1 sTop δ := rfl
        rw [hadd, mulQ_add, mulQ_smul, ih]
    exact heval S.attach
  rw [hmulsum]
  have hterm : ∑ β ∈ S.attach, z.1.1 sTop β.1 * mulQ ((Classical.choose (hex β.1 β.2)).1.1 sTop) γ =
      ∑ β ∈ S, if γ = β then z.1.1 sTop β else 0 := by
    rw [← Finset.sum_attach (s := S) (f := fun β => if γ = β then z.1.1 sTop β else 0)]
    apply Finset.sum_congr rfl
    intro β _
    rw [Classical.choose_spec (hex β.1 β.2) γ hγ]
    split_ifs <;> ring
  rw [hterm]
  by_cases hmem : γ ∈ S
  · rw [Finset.sum_eq_single γ]
    · simp
    · intro β _ hne; simp [Ne.symm hne]
    · intro h'; exact (h' hmem).elim
  · have h0 : z.1.1 sTop γ = 0 := by
      by_contra hne
      exact hmem (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hL γ hne), hne, hγ⟩)
    rw [Finset.sum_eq_zero]
    · simp [h0]
    · intro β hβ
      have hne : γ ≠ β := fun he => hmem (he ▸ hβ)
      simp [hne]

lemma og_cohom_dim (k : Type) [Field k] (i : Nat) (d : Int) :
    HasDim k ((OGComplex k d).H i) (dimO i d) := by
  let E := OGSES k d
  match i with
  | 0 =>
    have hsurj : Function.Surjective (E.π.onH 0) := by
      rw [← LinearMap.range_eq_top, ← E.exact_C 0]
      have := op5_vanish_mid k (d - 2) 1 (by omega) (by omega)
      ext x; simp [Subsingleton.elim (E.delta 0 x) 0]
    have h1 := hasDim_of_ses_right (E.ι.onH 0) (E.π.onH 0) E.inj_zero hsurj (E.exact_B 0)
      (op5_H0_dim k (d - 2)) (op5_H0_dim k d)
    convert h1.2 using 1
    simp only [dimO, true_and]
    by_cases hd : 0 ≤ d
    · by_cases hd2 : 0 ≤ d - 2
      · have hto : (d - 2).toNat + 5 = d.toNat + 3 := by omega
        simp only [hd, hd2, ↓reduceIte, hto]
      · have hb0 : binom (d.toNat + 3) 5 = 0 := by
          have : d.toNat + 3 < 5 := by omega
          rw [binom_eq_choose]; exact Nat.choose_eq_zero_of_lt this
        simp only [hd, hd2, ↓reduceIte, hb0, Nat.sub_zero]
    · have hd2 : ¬ (0 ≤ d - 2) := by omega
      simp only [hd, hd2, show (0 : Nat) ≠ 4 by decide, false_and, ↓reduceIte, Nat.sub_self]
  | 1 =>
    have hdim0 : dimO 1 d = 0 := by simp [dimO]
    rw [hdim0, hasDim_zero_iff]
    have : Subsingleton ((OP5Complex k d).H 1) := op5_vanish_mid k d 1 (by omega) (by omega)
    have : Subsingleton ((OP5Complex k (d - 2)).H 2) := op5_vanish_mid k (d - 2) 2 (by omega) (by omega)
    refine ⟨fun x y => ?_⟩
    rw [← sub_eq_zero]
    have hker : x - y ∈ LinearMap.ker (E.delta 1) := by
      simp [LinearMap.mem_ker, Subsingleton.elim (E.delta 1 (x - y)) 0]
    rw [E.exact_C 1] at hker
    obtain ⟨b, hb⟩ := hker
    rw [← hb, Subsingleton.elim b 0, map_zero]
  | 2 =>
    have hdim0 : dimO 2 d = 0 := by simp [dimO]
    rw [hdim0, hasDim_zero_iff]
    have : Subsingleton ((OP5Complex k d).H 2) := op5_vanish_mid k d 2 (by omega) (by omega)
    have : Subsingleton ((OP5Complex k (d - 2)).H 3) := op5_vanish_mid k (d - 2) 3 (by omega) (by omega)
    refine ⟨fun x y => ?_⟩
    rw [← sub_eq_zero]
    have hker : x - y ∈ LinearMap.ker (E.delta 2) := by
      simp [LinearMap.mem_ker, Subsingleton.elim (E.delta 2 (x - y)) 0]
    rw [E.exact_C 2] at hker
    obtain ⟨b, hb⟩ := hker
    rw [← hb, Subsingleton.elim b 0, map_zero]
  | 3 =>
    have hdim0 : dimO 3 d = 0 := by simp [dimO]
    rw [hdim0, hasDim_zero_iff]
    have : Subsingleton ((OP5Complex k d).H 3) := op5_vanish_mid k d 3 (by omega) (by omega)
    have : Subsingleton ((OP5Complex k (d - 2)).H 4) := op5_vanish_mid k (d - 2) 4 (by omega) (by omega)
    refine ⟨fun x y => ?_⟩
    rw [← sub_eq_zero]
    have hker : x - y ∈ LinearMap.ker (E.delta 3) := by
      simp [LinearMap.mem_ker, Subsingleton.elim (E.delta 3 (x - y)) 0]
    rw [E.exact_C 3] at hker
    obtain ⟨b, hb⟩ := hker
    rw [← hb, Subsingleton.elim b 0, map_zero]
  | 4 =>
    have hδinj : Function.Injective (E.delta 4) := by
      rw [← LinearMap.ker_eq_bot, E.exact_C 4]
      have := op5_vanish_mid k d 4 (by omega) (by omega)
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨b, rfl⟩
      rw [Subsingleton.elim b 0, map_zero]
    have h1 := hasDim_of_ses_left (E.delta 4) (E.ι.onH 5) hδinj (op5_H5_mulQ_surj k d)
      (E.exact_A 4) (op5_H5_dim k (d - 2)) (op5_H5_dim k d)
    convert h1.2 using 1
    simp only [dimO, show (4 : Nat) ≠ 0 by decide, false_and, ↓reduceIte, true_and]
    by_cases hd : d ≤ -4
    · have hd2 : d - 2 ≤ -6 := by omega
      have hto1 : (-(d - 2) - 1).toNat = (-d + 1).toNat := by omega
      by_cases hd6 : d ≤ -6
      · simp only [hd, hd2, hd6, ↓reduceIte, hto1]
      · have hb0 : binom ((-d - 1).toNat) 5 = 0 := by
          have : (-d - 1).toNat < 5 := by omega
          rw [binom_eq_choose]; exact Nat.choose_eq_zero_of_lt this
        simp only [hd, hd2, hd6, ↓reduceIte, hto1, hb0, Nat.sub_zero]
    · have hd2 : ¬ (d - 2 ≤ -6) := by omega
      have hd6 : ¬ (d ≤ -6) := by omega
      simp only [hd, hd2, hd6, ↓reduceIte, Nat.sub_self]
  | 5 =>
    have hdim0 : dimO 5 d = 0 := by simp [dimO]
    rw [hdim0, hasDim_zero_iff]
    refine ⟨fun x y => ?_⟩
    rw [← sub_eq_zero]
    have := op5_vanish_ge_6 k (d - 2) 6 (by omega)
    have hker : x - y ∈ LinearMap.ker (E.delta 5) := by
      simp [LinearMap.mem_ker, Subsingleton.elim (E.delta 5 (x - y)) 0]
    rw [E.exact_C 5] at hker
    obtain ⟨b, hb⟩ := hker
    obtain ⟨a, ha⟩ := op5_H5_mulQ_surj k d b
    rw [← hb, ← ha]
    have hmem : E.ι.onH 5 a ∈ LinearMap.ker (E.π.onH 5) := by
      rw [E.exact_B 5]; exact ⟨a, rfl⟩
    exact hmem
  | n + 6 =>
    have hdim0 : dimO (n + 6) d = 0 := by simp [dimO]
    rw [hdim0, hasDim_zero_iff]
    have : IsEmpty (Simplex (n + 6)) := simplex_isEmpty_of_ge_6 (by omega)
    have : Subsingleton ((OP5Complex k d).C (n + 6)) :=
      ⟨fun a b => Subtype.ext (funext fun s => isEmptyElim s)⟩
    have : Subsingleton ((OGComplex k d).C (n + 6)) :=
      ⟨fun x y => by
        dsimp only [OGComplex] at x y
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        rw [Subsingleton.elim a b]⟩
    have : Subsingleton ((OGComplex k d).Z (n + 6)) := inferInstance
    exact ⟨fun x y => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [Subsingleton.elim a b]⟩

/-! Section 9: Rank-4 Complex O_G(d)^4, Subbundle S(d), and Quotient Bundle Q(d) -/

abbrev OG4Complex (k : Type) [Field k] (d : Int) : Cochain k where
  C q := Fin 4 → (OGComplex k d).C q
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d q := {
    toFun := fun v r => (OGComplex k d).d q (v r)
    map_add' := fun _ _ => funext fun _ => map_add _ _ _
    map_smul' := fun c v => funext fun r => by
      simp only [RingHom.id_apply, Pi.smul_apply]; exact map_smul _ _ _
  }
  d_comp_d q v := funext fun r => (OGComplex k d).d_comp_d q (v r)

instance og4CoeFun (k : Type) [Field k] (d : Int) (q : Nat) :
    CoeFun ((OG4Complex k d).C q) (fun _ => Fin 4 → (OGComplex k d).C q) := ⟨fun v => v⟩

noncomputable def og4_cohom_equiv (k : Type) [Field k] (d : Int) (q : Nat) :
    (OG4Complex k d).H q ≃ₗ[k] (Fin 4 → (OGComplex k d).H q) := by
  let toZ : (OG4Complex k d).Z q →ₗ[k] (Fin 4 → (OGComplex k d).Z q) := {
    toFun := fun z r => ⟨z.1 r, show (OGComplex k d).d q (z.1 r) = 0 from congrFun (show (OG4Complex k d).d q z.1 = 0 from z.2) r⟩
    map_add' := fun _ _ => funext fun _ => Subtype.ext rfl
    map_smul' := fun c z => funext fun r => Subtype.ext (by simp only [RingHom.id_apply]; exact Pi.smul_apply c z.1 r)
  }
  let toH : (OG4Complex k d).H q →ₗ[k] (Fin 4 → (OGComplex k d).H q) :=
    Submodule.liftQ _ ({
      toFun := fun z r => Submodule.Quotient.mk (toZ z r)
      map_add' := fun x y => funext fun r => by simp [map_add]
      map_smul' := fun c x => funext fun r => by simp [map_smul]
    }) (by
      intro z hz
      rw [LinearMap.mem_ker]; funext r
      change Submodule.Quotient.mk (p := (OGComplex k d).B q) (toZ z r) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      cases q with
      | zero => exact Subtype.ext (congrFun (congrArg Subtype.val hz) r)
      | succ q =>
        change ∃ b : (OG4Complex k d).C q, (OG4Complex k d).d q b = z.1 at hz
        obtain ⟨b, hb⟩ := hz
        exact ⟨b r, congrFun hb r⟩)
  refine LinearEquiv.ofBijective toH ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.Quotient.mk_eq_zero]
    have hr : ∀ r : Fin 4, toZ z r ∈ (OGComplex k d).B q := by
      intro r
      have := congrFun hx r
      exact (Submodule.Quotient.mk_eq_zero _).mp this
    cases q with
    | zero =>
      apply Subtype.ext; funext r
      exact congrArg Subtype.val (hr r)
    | succ q =>
      have hr' : ∀ r : Fin 4, ∃ b : (OGComplex k d).C q, (OGComplex k d).d q b = (toZ z r).1 := hr
      choose b hb using hr'
      exact ⟨b, funext hb⟩
  · intro f
    choose z hz using fun r => Submodule.Quotient.mk_surjective _ (f r)
    refine ⟨Submodule.Quotient.mk ⟨fun r => (z r).1, funext fun r => show (OGComplex k d).d q (z r).1 = 0 from (z r).2⟩, ?_⟩
    funext r
    exact hz r

lemma og4_cohom_dim (k : Type) [Field k] (i : Nat) (d : Int) :
    HasDim k ((OG4Complex k d).H i) (4 * dimO i d) := by
  rw [hasDim_congr (og4_cohom_equiv k d i)]
  exact hasDim_pi_fin4 (og_cohom_dim k i d)

def matM_OP5 (k : Type) [Field k] (d : Int) (q : Nat) :
    (Fin 4 → (OP5Complex k d).C q) →ₗ[k] (Fin 4 → (OP5Complex k (d + 1)).C q) where
  toFun v r := ⟨fun s => matM (fun j => (v j).1 s) r,
    fun s => isOP5_matM (fun j => (v j).2 s) r⟩
  map_add' a b := by
    funext r; apply Subtype.ext; funext s α
    change matM (fun j => (a j).1 s + (b j).1 s) r α =
      matM (fun j => (a j).1 s) r α + matM (fun j => (b j).1 s) r α
    fin_cases r <;> simp only [matM, mulP, Pi.add_apply] <;> ring
  map_smul' c a := by
    funext r; apply Subtype.ext; funext s α
    change matM (fun j β => c * (a j).1 s β) r α = c * matM (fun j => (a j).1 s) r α
    fin_cases r <;> simp only [matM, mulP] <;> ring

def matMtilde_OP5 (k : Type) [Field k] (d : Int) (q : Nat) :
    (Fin 4 → (OP5Complex k d).C q) →ₗ[k] (Fin 4 → (OP5Complex k (d + 1)).C q) where
  toFun v r := ⟨fun s => matMtilde (fun j => (v j).1 s) r,
    fun s => isOP5_matMtilde (fun j => (v j).2 s) r⟩
  map_add' a b := by
    funext r; apply Subtype.ext; funext s α
    change matMtilde (fun j => (a j).1 s + (b j).1 s) r α =
      matMtilde (fun j => (a j).1 s) r α + matMtilde (fun j => (b j).1 s) r α
    fin_cases r <;> simp only [matMtilde, mulP, Pi.add_apply] <;> ring
  map_smul' c a := by
    funext r; apply Subtype.ext; funext s α
    change matMtilde (fun j β => c * (a j).1 s β) r α = c * matMtilde (fun j => (a j).1 s) r α
    fin_cases r <;> simp only [matMtilde, mulP] <;> ring

def piMkQ (k : Type) [Field k] (d : Int) (q : Nat) :
    (Fin 4 → (OP5Complex k d).C q) →ₗ[k] (OG4Complex k d).C q where
  toFun v r := (OGProj k d).f q (v r)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' c v := funext fun r => by simp only [RingHom.id_apply, Pi.smul_apply, map_smul]

lemma piMkQ_surj (k : Type) [Field k] (d : Int) (q : Nat) :
    Function.Surjective (piMkQ k d q) := by
  intro v
  choose u hu using fun r => og_mk_surj (v r)
  exact ⟨u, funext hu⟩

lemma piMkQ_ker (k : Type) [Field k] (d : Int) (q : Nat) (v : Fin 4 → (OP5Complex k d).C q) :
    piMkQ k d q v = 0 ↔ ∀ r, ∃ u : (OP5Complex k (d - 2)).C q, (mulQMap k d).f q u = v r := by
  constructor
  · intro h r
    have hr : v r ∈ LinearMap.ker ((OGSES k d).π.f q) := congrFun h r
    rw [(OGSES k d).exact q] at hr
    exact hr
  · intro h
    funext r
    have hr : v r ∈ LinearMap.range ((OGSES k d).ι.f q) := h r
    rw [← (OGSES k d).exact q] at hr
    exact hr

noncomputable def matM_OG (k : Type) [Field k] (d : Int) :
    CochainMap (OG4Complex k d) (OG4Complex k (d + 1)) where
  f q := {
    toFun := fun v =>
      let u := fun r => Classical.choose (og_mk_surj (v r))
      piMkQ k (d + 1) q (matM_OP5 k d q u)
    map_add' := fun a b => by
      have hdesc : ∀ u₁ u₂ : Fin 4 → (OP5Complex k d).C q,
          piMkQ k d q u₁ = piMkQ k d q u₂ →
          piMkQ k (d + 1) q (matM_OP5 k d q u₁) = piMkQ k (d + 1) q (matM_OP5 k d q u₂) := by
        intro u₁ u₂ h
        rw [← sub_eq_zero, ← map_sub, ← map_sub, piMkQ_ker]
        have hker : ∀ r, ∃ w : (OP5Complex k (d - 2)).C q, (mulQMap k d).f q w = u₁ r - u₂ r :=
          (piMkQ_ker k d q (u₁ - u₂)).mp (by simp [h])
        choose w hw using hker
        intro r
        have hd : d + 1 - 2 = d - 2 + 1 := by omega
        refine ⟨⟨fun s => matM (fun j => (w j).1 s) r, fun s => by
          have := isOP5_matM (fun j => (w j).2 s) r; rwa [← hd] at this⟩, ?_⟩
        apply Subtype.ext; funext s α
        change mulQ (matM (fun j => (w j).1 s) r) α = matM (fun j => (u₁ j - u₂ j).1 s) r α
        rw [← matM_mulQ]
        have heq : (fun j => mulQ ((w j).1 s)) = (fun j => (u₁ j - u₂ j).1 s) := by
          funext j α'
          exact congrFun (congrFun (congrArg Subtype.val (hw j)) s) α'
        rw [heq]
      rw [← map_add, ← map_add]
      apply hdesc
      funext r
      simp only [piMkQ, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, map_add]
      rw [Classical.choose_spec (og_mk_surj ((a + b) r)),
        Classical.choose_spec (og_mk_surj (a r)),
        Classical.choose_spec (og_mk_surj (b r))]
      rfl
    map_smul' := fun c a => by
      have hdesc : ∀ u₁ u₂ : Fin 4 → (OP5Complex k d).C q,
          piMkQ k d q u₁ = piMkQ k d q u₂ →
          piMkQ k (d + 1) q (matM_OP5 k d q u₁) = piMkQ k (d + 1) q (matM_OP5 k d q u₂) := by
        intro u₁ u₂ h
        rw [← sub_eq_zero, ← map_sub, ← map_sub, piMkQ_ker]
        have hker : ∀ r, ∃ w : (OP5Complex k (d - 2)).C q, (mulQMap k d).f q w = u₁ r - u₂ r :=
          (piMkQ_ker k d q (u₁ - u₂)).mp (by simp [h])
        choose w hw using hker
        intro r
        have hd : d + 1 - 2 = d - 2 + 1 := by omega
        refine ⟨⟨fun s => matM (fun j => (w j).1 s) r, fun s => by
          have := isOP5_matM (fun j => (w j).2 s) r; rwa [← hd] at this⟩, ?_⟩
        apply Subtype.ext; funext s α
        change mulQ (matM (fun j => (w j).1 s) r) α = matM (fun j => (u₁ j - u₂ j).1 s) r α
        rw [← matM_mulQ]
        have heq : (fun j => mulQ ((w j).1 s)) = (fun j => (u₁ j - u₂ j).1 s) := by
          funext j α'
          exact congrFun (congrFun (congrArg Subtype.val (hw j)) s) α'
        rw [heq]
      simp only [RingHom.id_apply]
      rw [← map_smul, ← map_smul]
      apply hdesc
      funext r
      simp only [piMkQ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, map_smul]
      rw [Classical.choose_spec (og_mk_surj ((c • a) r)),
        Classical.choose_spec (og_mk_surj (a r))]
      rfl
  }
  comm q v := by
    let u := fun r => Classical.choose (og_mk_surj (v r))
    have hu : piMkQ k d q u = v := funext fun r => Classical.choose_spec (og_mk_surj (v r))
    let u' := fun r => Classical.choose (og_mk_surj ((OG4Complex k d).d q v r))
    have hdesc : ∀ u₁ u₂ : Fin 4 → (OP5Complex k d).C (q + 1),
        piMkQ k d (q + 1) u₁ = piMkQ k d (q + 1) u₂ →
        piMkQ k (d + 1) (q + 1) (matM_OP5 k d (q + 1) u₁) = piMkQ k (d + 1) (q + 1) (matM_OP5 k d (q + 1) u₂) := by
      intro u₁ u₂ h
      rw [← sub_eq_zero, ← map_sub, ← map_sub, piMkQ_ker]
      have hker : ∀ r, ∃ w : (OP5Complex k (d - 2)).C (q + 1), (mulQMap k d).f (q + 1) w = u₁ r - u₂ r :=
        (piMkQ_ker k d (q + 1) (u₁ - u₂)).mp (by simp [h])
      choose w hw using hker
      intro r
      have hd : d + 1 - 2 = d - 2 + 1 := by omega
      refine ⟨⟨fun s => matM (fun j => (w j).1 s) r, fun s => by
        have := isOP5_matM (fun j => (w j).2 s) r; rwa [← hd] at this⟩, ?_⟩
      apply Subtype.ext; funext s α
      change mulQ (matM (fun j => (w j).1 s) r) α = matM (fun j => (u₁ j - u₂ j).1 s) r α
      rw [← matM_mulQ]
      have heq : (fun j => mulQ ((w j).1 s)) = (fun j => (u₁ j - u₂ j).1 s) := by
        funext j α'
        exact congrFun (congrFun (congrArg Subtype.val (hw j)) s) α'
      rw [heq]
    have hu' : piMkQ k d (q + 1) (fun r => (OP5Complex k d).d q (u r)) = piMkQ k d (q + 1) u' := by
      funext r
      have h1 : (OGProj k d).f (q + 1) ((OP5Complex k d).d q (u r)) = (OGComplex k d).d q (v r) := by
        have := Classical.choose_spec (og_mk_surj (v r))
        rw [← this, (OGProj k d).comm]
      exact h1.trans (Classical.choose_spec (og_mk_surj ((OG4Complex k d).d q v r))).symm
    change (OG4Complex k (d + 1)).d q (piMkQ k (d + 1) q (matM_OP5 k d q u)) =
      piMkQ k (d + 1) (q + 1) (matM_OP5 k d (q + 1) u')
    rw [← hdesc _ _ hu']
    funext r
    change (OGComplex k (d + 1)).d q ((OGProj k (d + 1)).f q (matM_OP5 k d q u r)) =
      (OGProj k (d + 1)).f (q + 1) (matM_OP5 k d (q + 1) (fun j => (OP5Complex k d).d q (u j)) r)
    rw [(OGProj k (d + 1)).comm]
    congr 1; apply Subtype.ext; funext s α
    show cechDiff1 (fun t => matM (fun j => (u j).1 t) r) s α = matM (fun j => cechDiff1 (u j).1 s) r α
    fin_cases r <;> simp only [matM, mulP, cechDiff1_eq_sum, mul_add, mul_sub, mul_neg,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] <;> ring

lemma matM_OG_mk (k : Type) [Field k] (d : Int) (q : Nat) (u : Fin 4 → (OP5Complex k d).C q) :
    (matM_OG k d).f q (piMkQ k d q u) = piMkQ k (d + 1) q (matM_OP5 k d q u) := by
  have hdesc : ∀ u₁ u₂ : Fin 4 → (OP5Complex k d).C q,
      piMkQ k d q u₁ = piMkQ k d q u₂ →
      piMkQ k (d + 1) q (matM_OP5 k d q u₁) = piMkQ k (d + 1) q (matM_OP5 k d q u₂) := by
    intro u₁ u₂ h
    rw [← sub_eq_zero, ← map_sub, ← map_sub, piMkQ_ker]
    have hker : ∀ r, ∃ w : (OP5Complex k (d - 2)).C q, (mulQMap k d).f q w = u₁ r - u₂ r :=
      (piMkQ_ker k d q (u₁ - u₂)).mp (by simp [h])
    choose w hw using hker
    intro r
    have hd : d + 1 - 2 = d - 2 + 1 := by omega
    refine ⟨⟨fun s => matM (fun j => (w j).1 s) r, fun s => by
      have := isOP5_matM (fun j => (w j).2 s) r; rwa [← hd] at this⟩, ?_⟩
    apply Subtype.ext; funext s α
    change mulQ (matM (fun j => (w j).1 s) r) α = matM (fun j => (u₁ j - u₂ j).1 s) r α
    rw [← matM_mulQ]
    have heq : (fun j => mulQ ((w j).1 s)) = (fun j => (u₁ j - u₂ j).1 s) := by
      funext j α'
      exact congrFun (congrFun (congrArg Subtype.val (hw j)) s) α'
    rw [heq]
  apply hdesc
  funext r
  exact Classical.choose_spec (og_mk_surj (piMkQ k d q u r))

noncomputable def matMtilde_OG (k : Type) [Field k] (d : Int) :
    CochainMap (OG4Complex k d) (OG4Complex k (d + 1)) where
  f q := {
    toFun := fun v =>
      let u := fun r => Classical.choose (og_mk_surj (v r))
      piMkQ k (d + 1) q (matMtilde_OP5 k d q u)
    map_add' := fun a b => by
      have hdesc : ∀ u₁ u₂ : Fin 4 → (OP5Complex k d).C q,
          piMkQ k d q u₁ = piMkQ k d q u₂ →
          piMkQ k (d + 1) q (matMtilde_OP5 k d q u₁) = piMkQ k (d + 1) q (matMtilde_OP5 k d q u₂) := by
        intro u₁ u₂ h
        rw [← sub_eq_zero, ← map_sub, ← map_sub, piMkQ_ker]
        have hker : ∀ r, ∃ w : (OP5Complex k (d - 2)).C q, (mulQMap k d).f q w = u₁ r - u₂ r :=
          (piMkQ_ker k d q (u₁ - u₂)).mp (by simp [h])
        choose w hw using hker
        intro r
        have hd : d + 1 - 2 = d - 2 + 1 := by omega
        refine ⟨⟨fun s => matMtilde (fun j => (w j).1 s) r, fun s => by
          have := isOP5_matMtilde (fun j => (w j).2 s) r; rwa [← hd] at this⟩, ?_⟩
        apply Subtype.ext; funext s α
        change mulQ (matMtilde (fun j => (w j).1 s) r) α = matMtilde (fun j => (u₁ j - u₂ j).1 s) r α
        rw [← matMtilde_mulQ]
        have heq : (fun j => mulQ ((w j).1 s)) = (fun j => (u₁ j - u₂ j).1 s) := by
          funext j α'
          exact congrFun (congrFun (congrArg Subtype.val (hw j)) s) α'
        rw [heq]
      rw [← map_add, ← map_add]
      apply hdesc
      funext r
      simp only [piMkQ, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, map_add]
      rw [Classical.choose_spec (og_mk_surj ((a + b) r)),
        Classical.choose_spec (og_mk_surj (a r)),
        Classical.choose_spec (og_mk_surj (b r))]
      rfl
    map_smul' := fun c a => by
      have hdesc : ∀ u₁ u₂ : Fin 4 → (OP5Complex k d).C q,
          piMkQ k d q u₁ = piMkQ k d q u₂ →
          piMkQ k (d + 1) q (matMtilde_OP5 k d q u₁) = piMkQ k (d + 1) q (matMtilde_OP5 k d q u₂) := by
        intro u₁ u₂ h
        rw [← sub_eq_zero, ← map_sub, ← map_sub, piMkQ_ker]
        have hker : ∀ r, ∃ w : (OP5Complex k (d - 2)).C q, (mulQMap k d).f q w = u₁ r - u₂ r :=
          (piMkQ_ker k d q (u₁ - u₂)).mp (by simp [h])
        choose w hw using hker
        intro r
        have hd : d + 1 - 2 = d - 2 + 1 := by omega
        refine ⟨⟨fun s => matMtilde (fun j => (w j).1 s) r, fun s => by
          have := isOP5_matMtilde (fun j => (w j).2 s) r; rwa [← hd] at this⟩, ?_⟩
        apply Subtype.ext; funext s α
        change mulQ (matMtilde (fun j => (w j).1 s) r) α = matMtilde (fun j => (u₁ j - u₂ j).1 s) r α
        rw [← matMtilde_mulQ]
        have heq : (fun j => mulQ ((w j).1 s)) = (fun j => (u₁ j - u₂ j).1 s) := by
          funext j α'
          exact congrFun (congrFun (congrArg Subtype.val (hw j)) s) α'
        rw [heq]
      simp only [RingHom.id_apply]
      rw [← map_smul, ← map_smul]
      apply hdesc
      funext r
      simp only [piMkQ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, map_smul]
      rw [Classical.choose_spec (og_mk_surj ((c • a) r)),
        Classical.choose_spec (og_mk_surj (a r))]
      rfl
  }
  comm q v := by
    let u := fun r => Classical.choose (og_mk_surj (v r))
    let u' := fun r => Classical.choose (og_mk_surj ((OG4Complex k d).d q v r))
    have hdesc : ∀ u₁ u₂ : Fin 4 → (OP5Complex k d).C (q + 1),
        piMkQ k d (q + 1) u₁ = piMkQ k d (q + 1) u₂ →
        piMkQ k (d + 1) (q + 1) (matMtilde_OP5 k d (q + 1) u₁) = piMkQ k (d + 1) (q + 1) (matMtilde_OP5 k d (q + 1) u₂) := by
      intro u₁ u₂ h
      rw [← sub_eq_zero, ← map_sub, ← map_sub, piMkQ_ker]
      have hker : ∀ r, ∃ w : (OP5Complex k (d - 2)).C (q + 1), (mulQMap k d).f (q + 1) w = u₁ r - u₂ r :=
        (piMkQ_ker k d (q + 1) (u₁ - u₂)).mp (by simp [h])
      choose w hw using hker
      intro r
      have hd : d + 1 - 2 = d - 2 + 1 := by omega
      refine ⟨⟨fun s => matMtilde (fun j => (w j).1 s) r, fun s => by
        have := isOP5_matMtilde (fun j => (w j).2 s) r; rwa [← hd] at this⟩, ?_⟩
      apply Subtype.ext; funext s α
      change mulQ (matMtilde (fun j => (w j).1 s) r) α = matMtilde (fun j => (u₁ j - u₂ j).1 s) r α
      rw [← matMtilde_mulQ]
      have heq : (fun j => mulQ ((w j).1 s)) = (fun j => (u₁ j - u₂ j).1 s) := by
        funext j α'
        exact congrFun (congrFun (congrArg Subtype.val (hw j)) s) α'
      rw [heq]
    have hu' : piMkQ k d (q + 1) (fun r => (OP5Complex k d).d q (u r)) = piMkQ k d (q + 1) u' := by
      funext r
      have h1 : (OGProj k d).f (q + 1) ((OP5Complex k d).d q (u r)) = (OGComplex k d).d q (v r) := by
        have := Classical.choose_spec (og_mk_surj (v r))
        rw [← this, (OGProj k d).comm]
      exact h1.trans (Classical.choose_spec (og_mk_surj ((OG4Complex k d).d q v r))).symm
    change (OG4Complex k (d + 1)).d q (piMkQ k (d + 1) q (matMtilde_OP5 k d q u)) =
      piMkQ k (d + 1) (q + 1) (matMtilde_OP5 k d (q + 1) u')
    rw [← hdesc _ _ hu']
    funext r
    change (OGComplex k (d + 1)).d q ((OGProj k (d + 1)).f q (matMtilde_OP5 k d q u r)) =
      (OGProj k (d + 1)).f (q + 1) (matMtilde_OP5 k d (q + 1) (fun j => (OP5Complex k d).d q (u j)) r)
    rw [(OGProj k (d + 1)).comm]
    congr 1; apply Subtype.ext; funext s α
    show cechDiff1 (fun t => matMtilde (fun j => (u j).1 t) r) s α = matMtilde (fun j => cechDiff1 (u j).1 s) r α
    fin_cases r <;> simp only [matMtilde, mulP, cechDiff1_eq_sum, mul_add, mul_sub, mul_neg,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] <;> ring

lemma matMtilde_OG_mk (k : Type) [Field k] (d : Int) (q : Nat) (u : Fin 4 → (OP5Complex k d).C q) :
    (matMtilde_OG k d).f q (piMkQ k d q u) = piMkQ k (d + 1) q (matMtilde_OP5 k d q u) := by
  have hdesc : ∀ u₁ u₂ : Fin 4 → (OP5Complex k d).C q,
      piMkQ k d q u₁ = piMkQ k d q u₂ →
      piMkQ k (d + 1) q (matMtilde_OP5 k d q u₁) = piMkQ k (d + 1) q (matMtilde_OP5 k d q u₂) := by
    intro u₁ u₂ h
    rw [← sub_eq_zero, ← map_sub, ← map_sub, piMkQ_ker]
    have hker : ∀ r, ∃ w : (OP5Complex k (d - 2)).C q, (mulQMap k d).f q w = u₁ r - u₂ r :=
      (piMkQ_ker k d q (u₁ - u₂)).mp (by simp [h])
    choose w hw using hker
    intro r
    have hd : d + 1 - 2 = d - 2 + 1 := by omega
    refine ⟨⟨fun s => matMtilde (fun j => (w j).1 s) r, fun s => by
      have := isOP5_matMtilde (fun j => (w j).2 s) r; rwa [← hd] at this⟩, ?_⟩
    apply Subtype.ext; funext s α
    change mulQ (matMtilde (fun j => (w j).1 s) r) α = matMtilde (fun j => (u₁ j - u₂ j).1 s) r α
    rw [← matMtilde_mulQ]
    have heq : (fun j => mulQ ((w j).1 s)) = (fun j => (u₁ j - u₂ j).1 s) := by
      funext j α'
      exact congrFun (congrFun (congrArg Subtype.val (hw j)) s) α'
    rw [heq]
  apply hdesc
  funext r
  exact Classical.choose_spec (og_mk_surj (piMkQ k d q u r))

noncomputable def SubComplex (k : Type) [Field k] (d : Int) : Cochain k where
  C q := LinearMap.ker ((matM_OG k d).f q)
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d q := {
    toFun := fun x => ⟨(OG4Complex k d).d q x.1, by
      have h := (matM_OG k d).comm q x.1
      rw [show (matM_OG k d).f q x.1 = 0 from x.2, map_zero] at h
      exact h.symm⟩
    map_add' := fun _ _ => by ext; simp
    map_smul' := fun _ _ => by ext; simp
  }
  d_comp_d q x := by ext; exact congrFun ((OG4Complex k d).d_comp_d q x.1) _

noncomputable def QuotComplex (k : Type) [Field k] (d : Int) : Cochain k where
  C q := LinearMap.ker ((matMtilde_OG k (d + 1)).f q)
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d q := {
    toFun := fun x => ⟨(OG4Complex k (d + 1)).d q x.1, by
      have h := (matMtilde_OG k (d + 1)).comm q x.1
      rw [show (matMtilde_OG k (d + 1)).f q x.1 = 0 from x.2, map_zero] at h
      exact h.symm⟩
    map_add' := fun _ _ => by ext; simp
    map_smul' := fun _ _ => by ext; simp
  }
  d_comp_d q x := by ext; exact congrFun ((OG4Complex k (d + 1)).d_comp_d q x.1) _

noncomputable def SES1 (k : Type) [Field k] (d : Int) :
    CochainSES (SubComplex k d) (OG4Complex k d) (QuotComplex k d) where
  ι := {
    f := fun q => {
      toFun := fun x => x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    comm := fun _ _ => rfl
  }
  π := {
    f := fun q => {
      toFun := fun v => ⟨(matM_OG k d).f q v, by
        obtain ⟨u, rfl⟩ := piMkQ_surj k d q v
        rw [LinearMap.mem_ker, matM_OG_mk, matMtilde_OG_mk]
        change piMkQ k (d + 1 + 1) q (matMtilde_OP5 k (d + 1) q (matM_OP5 k d q u)) = 0
        rw [piMkQ_ker]
        intro r
        have hd : d + 1 + 1 - 2 = d := by omega
        refine ⟨⟨fun s α => -((u r).1 s α), fun s => by
          rw [hd]; exact isOP5_neg ((u r).2 s)⟩, ?_⟩
        apply Subtype.ext; funext s α
        change mulQ (fun β => -((u r).1 s β)) α = matMtilde (matM (fun j => (u j).1 s)) r α
        rw [mulQ_neg, matMtilde_matM]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun c v => Subtype.ext (map_smul _ c v)
    }
    comm := fun q v => Subtype.ext ((matM_OG k d).comm q v)
  }
  inj _ := Subtype.val_injective
  surj q := by
    rintro ⟨w, hw⟩
    obtain ⟨u, rfl⟩ := piMkQ_surj k (d + 1) q w
    have hker : ∀ s : Simplex q, ∀ r : Fin 4,
        IsOGRel k (d + 2) s (matMtilde (fun j => (u j).1 s) r) (fun _ => 0) := by
      have hw' : piMkQ k (d + 1 + 1) q (matMtilde_OP5 k (d + 1) q u) = 0 := by
        rw [← matMtilde_OG_mk]; exact hw
      have h1 := (piMkQ_ker k (d + 1 + 1) q _).mp hw'
      intro s r
      obtain ⟨h, hh⟩ := h1 r
      have hd : d + 2 - 2 = d + 1 + 1 - 2 := by omega
      refine ⟨h.1 s, by rw [hd]; exact h.2 s, fun α => ?_⟩
      rw [sub_zero]
      exact (congrFun (congrFun (congrArg Subtype.val hh) s) α).symm
    let v : Fin 4 → (OP5Complex k d).C q := fun r =>
      ⟨fun s => liftM (s.verts 0) (fun j => (u j).1 s) r,
        fun s => isOP5_liftM (s.verts 0) ⟨0, rfl⟩ (fun j => (u j).2 s) r⟩
    refine ⟨piMkQ k d q v, ?_⟩
    apply Subtype.ext
    change (matM_OG k d).f q (piMkQ k d q v) = piMkQ k (d + 1) q u
    rw [matM_OG_mk, ← sub_eq_zero, ← map_sub, piMkQ_ker]
    intro r
    have hrel : ∀ s : Simplex q,
        IsOGRel k (d + 1) s (matM (fun j => (v j).1 s) r) ((u r).1 s) :=
      fun s => matM_liftM_sub (s.verts 0) ⟨0, rfl⟩ (hker s) r
    choose h hhOP hhEq using hrel
    refine ⟨⟨h, hhOP⟩, ?_⟩
    apply Subtype.ext; funext s α
    exact (hhEq s α).symm
  exact q := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h
      exact ⟨⟨v, congrArg Subtype.val h⟩, rfl⟩
    · rintro ⟨⟨w, hw⟩, rfl⟩
      exact Subtype.ext hw

noncomputable def SES2 (k : Type) [Field k] (d : Int) :
    CochainSES (QuotComplex k d) (OG4Complex k (d + 1)) (SubComplex k (d + 1 + 1)) where
  ι := {
    f := fun q => {
      toFun := fun x => x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    comm := fun _ _ => rfl
  }
  π := {
    f := fun q => {
      toFun := fun v => ⟨(matMtilde_OG k (d + 1)).f q v, by
        obtain ⟨u, rfl⟩ := piMkQ_surj k (d + 1) q v
        rw [LinearMap.mem_ker, matMtilde_OG_mk, matM_OG_mk]
        change piMkQ k (d + 1 + 1 + 1) q (matM_OP5 k (d + 1 + 1) q (matMtilde_OP5 k (d + 1) q u)) = 0
        rw [piMkQ_ker]
        intro r
        have hd2 : d + 1 + 1 + 1 - 2 = d + 1 := by omega
        refine ⟨⟨fun s α => -((u r).1 s α), fun s => by
          rw [hd2]; exact isOP5_neg ((u r).2 s)⟩, ?_⟩
        apply Subtype.ext; funext s α
        change mulQ (fun β => -((u r).1 s β)) α = matM (matMtilde (fun j => (u j).1 s)) r α
        rw [mulQ_neg, matM_matMtilde]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun c v => Subtype.ext (map_smul _ c v)
    }
    comm := fun q v => Subtype.ext ((matMtilde_OG k (d + 1)).comm q v)
  }
  inj _ := Subtype.val_injective
  surj q := by
    rintro ⟨w, hw⟩
    obtain ⟨u, rfl⟩ := piMkQ_surj k (d + 1 + 1) q w
    have hker : ∀ s : Simplex q, ∀ r : Fin 4,
        IsOGRel k (d + 1 + 2) s (matM (fun j => (u j).1 s) r) (fun _ => 0) := by
      have hw' : piMkQ k (d + 1 + 1 + 1) q (matM_OP5 k (d + 1 + 1) q u) = 0 := by
        rw [← matM_OG_mk]; exact hw
      have h1 := (piMkQ_ker k (d + 1 + 1 + 1) q _).mp hw'
      intro s r
      obtain ⟨h, hh⟩ := h1 r
      have hd2 : d + 1 + 2 - 2 = d + 1 + 1 + 1 - 2 := by omega
      refine ⟨h.1 s, by rw [hd2]; exact h.2 s, fun α => ?_⟩
      rw [sub_zero]
      exact (congrFun (congrFun (congrArg Subtype.val hh) s) α).symm
    let v : Fin 4 → (OP5Complex k (d + 1)).C q := fun r =>
      ⟨fun s => liftMtilde (s.verts 0) (fun j => (u j).1 s) r,
        fun s => isOP5_liftMtilde (s.verts 0) ⟨0, rfl⟩ (fun j => (u j).2 s) r⟩
    refine ⟨piMkQ k (d + 1) q v, ?_⟩
    apply Subtype.ext
    change (matMtilde_OG k (d + 1)).f q (piMkQ k (d + 1) q v) = piMkQ k (d + 1 + 1) q u
    rw [matMtilde_OG_mk, ← sub_eq_zero, ← map_sub, piMkQ_ker]
    intro r
    have hrel : ∀ s : Simplex q,
        IsOGRel k (d + 1 + 1) s (matMtilde (fun j => (v j).1 s) r) ((u r).1 s) :=
      fun s => matMtilde_liftMtilde_sub (s.verts 0) ⟨0, rfl⟩ (hker s) r
    choose h hhOP hhEq using hrel
    refine ⟨⟨h, hhOP⟩, ?_⟩
    apply Subtype.ext; funext s α
    exact (hhEq s α).symm
  exact q := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h
      exact ⟨⟨v, congrArg Subtype.val h⟩, rfl⟩
    · rintro ⟨⟨w, hw⟩, rfl⟩
      exact Subtype.ext hw

/-! Section 10: Key Vanishing & Surjectivity Lemmas for S(d) and Q(d) -/

lemma op5_H0_to_og_H0_surj (k : Type) [Field k] (d : Int) :
    Function.Surjective ((OGProj k d).onH 0) := by
  let E := OGSES k d
  change Function.Surjective (E.π.onH 0)
  rw [← LinearMap.range_eq_top, ← E.exact_C 0]
  have := op5_vanish_mid k (d - 2) 1 (by omega) (by omega)
  ext x; simp [Subsingleton.elim (E.delta 0 x) 0]

lemma op5_Z0_const {k : Type} [Field k] {d : Int} (z : (OP5Complex k d).Z 0) :
    (∀ s t : Simplex 0, ∀ α : Exp6, z.1.1 s α = z.1.1 t α) ∧
    (∀ s : Simplex 0, ∀ α : Exp6, z.1.1 s α ≠ 0 → ∀ i : Fin 6, 0 ≤ α i) := by
  have hconst : ∀ t₁ t₂ : Simplex 0, ∀ α : Exp6, z.1.1 t₁ α = z.1.1 t₂ α := by
    intro t₁ t₂ α
    by_cases h : t₁.verts 0 = t₂.verts 0
    · have : t₁ = t₂ := simplex_ext (funext fun i => by fin_cases i; exact h)
      rw [this]
    · have hne : (t₁.verts 0).val ≠ (t₂.verts 0).val := fun he => h (Fin.ext he)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hz := congrFun (congrFun (congrArg Subtype.val z.2) (simplex1 (t₁.verts 0) (t₂.verts 0) hlt)) α
        change cechDiff1 z.1.1 (simplex1 (t₁.verts 0) (t₂.verts 0) hlt) α = 0 at hz
        simp only [cechDiff1, altSum, sub_zero] at hz
        have hf0 : (simplex1 (t₁.verts 0) (t₂.verts 0) hlt).face 0 = t₂ := by
          apply simplex_ext; funext i; fin_cases i; rfl
        have hf1 : (simplex1 (t₁.verts 0) (t₂.verts 0) hlt).face 1 = t₁ := by
          apply simplex_ext; funext i; fin_cases i; rfl
        rw [Fin.succ_zero_eq_one, hf0, hf1] at hz; exact (sub_eq_zero.mp hz).symm
      · have hz := congrFun (congrFun (congrArg Subtype.val z.2) (simplex1 (t₂.verts 0) (t₁.verts 0) hgt)) α
        change cechDiff1 z.1.1 (simplex1 (t₂.verts 0) (t₁.verts 0) hgt) α = 0 at hz
        simp only [cechDiff1, altSum, sub_zero] at hz
        have hf0 : (simplex1 (t₂.verts 0) (t₁.verts 0) hgt).face 0 = t₁ := by
          apply simplex_ext; funext i; fin_cases i; rfl
        have hf1 : (simplex1 (t₂.verts 0) (t₁.verts 0) hgt).face 1 = t₂ := by
          apply simplex_ext; funext i; fin_cases i; rfl
        rw [Fin.succ_zero_eq_one, hf0, hf1] at hz; exact sub_eq_zero.mp hz
  refine ⟨hconst, fun s α hne i => ?_⟩
  by_contra hlt; push_neg at hlt
  have hne0 : z.1.1 (simplex0 (if i = 0 then 1 else 0)) α ≠ 0 := by rw [hconst _ s]; exact hne
  obtain ⟨j, hj⟩ := (z.1.2 (simplex0 (if i = 0 then 1 else 0))).2.2 α hne0 i hlt
  simp only [simplex0] at hj
  split_ifs at hj with hi0
  · rw [hi0] at hj; exact absurd hj (by decide)
  · exact hi0 hj.symm

lemma op5_Z0_matM {k : Type} [Field k] {d : Int} (z : Fin 4 → (OP5Complex k d).Z 0) (r : Fin 4) :
    (OP5Complex k (d + 1)).d 0 (matM_OP5 k d 0 (fun j => (z j).1) r) = 0 := by
  apply Subtype.ext; funext s α
  change cechDiff1 (fun t => matM (fun j => (z j).1.1 t) r) s α = 0
  have hconst : ∀ j : Fin 4, ∀ t₁ t₂ : Simplex 0, ∀ β : Exp6, (z j).1.1 t₁ β = (z j).1.1 t₂ β :=
    fun j => (op5_Z0_const (z j)).1
  simp only [cechDiff1, altSum, sub_zero]
  have heq : matM (fun j => (z j).1.1 (s.face 0)) r α = matM (fun j => (z j).1.1 (s.face 1)) r α := by
    fin_cases r <;> simp only [matM, mulP, hconst _ (s.face 0) (s.face 1)]
  exact sub_eq_zero.mpr heq

lemma op5_Z0_matMtilde {k : Type} [Field k] {d : Int} (z : Fin 4 → (OP5Complex k d).Z 0) (r : Fin 4) :
    (OP5Complex k (d + 1)).d 0 (matMtilde_OP5 k d 0 (fun j => (z j).1) r) = 0 := by
  apply Subtype.ext; funext s α
  change cechDiff1 (fun t => matMtilde (fun j => (z j).1.1 t) r) s α = 0
  have hconst : ∀ j : Fin 4, ∀ t₁ t₂ : Simplex 0, ∀ β : Exp6, (z j).1.1 t₁ β = (z j).1.1 t₂ β :=
    fun j => (op5_Z0_const (z j)).1
  simp only [cechDiff1, altSum, sub_zero]
  have heq : matMtilde (fun j => (z j).1.1 (s.face 0)) r α = matMtilde (fun j => (z j).1.1 (s.face 1)) r α := by
    fin_cases r <;> simp only [matMtilde, mulP, hconst _ (s.face 0) (s.face 1)]
  exact sub_eq_zero.mpr heq

lemma cast_op5_Z0 {k : Type} [Field k] {d₁ d₂ : Int} (h : d₁ = d₂) (u : (OP5Complex k d₁).Z 0) :
    ∃ u' : (OP5Complex k d₂).Z 0, ∀ s α, u'.1.1 s α = u.1.1 s α := by
  subst h; exact ⟨u, fun _ _ => rfl⟩

lemma cast_op5_C5 {k : Type} [Field k] {d₁ d₂ : Int} (h : d₁ = d₂) (u : (OP5Complex k d₁).C 5) :
    ∃ u' : (OP5Complex k d₂).C 5, ∀ s α, u'.1 s α = u.1 s α := by
  subst h; exact ⟨u, fun _ _ => rfl⟩

lemma op5_Z0_ker_OGProj {k : Type} [Field k] {d : Int} (w : (OP5Complex k d).Z 0)
    (hw : (OGProj k d).f 0 w.1 = 0) :
    ∃ u : (OP5Complex k (d - 2)).Z 0, (mulQMap k d).f 0 u.1 = w.1 := by
  let E := OGSES k d
  have hker : Submodule.Quotient.mk (p := (OP5Complex k d).B 0) w ∈ LinearMap.ker (E.π.onH 0) := by
    simp only [LinearMap.mem_ker, CochainMap.onH, Submodule.mapQ_apply, CochainMap.onZ,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [Submodule.Quotient.mk_eq_zero]
    exact (Submodule.mem_bot k).mpr (Subtype.ext hw)
  rw [E.exact_B 0] at hker
  obtain ⟨y, hy⟩ := hker
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  simp only [CochainMap.onH, Submodule.mapQ_apply, CochainMap.onZ, LinearMap.coe_mk, AddHom.coe_mk] at hy
  have heq := sub_eq_zero.mp ((Submodule.mem_bot k).mp ((Submodule.Quotient.eq _).mp hy))
  exact ⟨u, congrArg Subtype.val heq⟩

lemma sub_H0_vanish (k : Type) [Field k] (d : Int) (hd : d ≤ 0) :
    Subsingleton ((SubComplex k d).H 0) := by
  let E := SES1 k d
  by_cases hd0 : d < 0
  · have h0 : dimO 0 d = 0 := by simp [dimO]; omega
    have hdim := og4_cohom_dim k 0 d
    rw [h0, mul_zero, hasDim_zero_iff] at hdim
    have := hdim
    exact ⟨fun x y => E.inj_zero (Subsingleton.elim _ _)⟩
  · have hd' : d = 0 := by omega
    subst hd'
    refine ⟨fun x y => E.inj_zero ?_⟩
    rw [← sub_eq_zero, ← map_sub]
    obtain ⟨⟨⟨v, hvker⟩, hvZ⟩, hxy⟩ := Submodule.Quotient.mk_surjective _ (x - y)
    rw [← hxy]
    have hsurj := op5_H0_to_og_H0_surj k 0
    have hlifts : ∀ r : Fin 4, ∃ z : (OP5Complex k 0).Z 0,
        (OGProj k 0).f 0 (z.1) = v r := by
      intro r
      obtain ⟨w, hw⟩ := hsurj (Submodule.Quotient.mk ⟨v r, congrFun (congrArg Subtype.val hvZ) r⟩)
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      simp only [CochainMap.onH, Submodule.mapQ_apply, CochainMap.onZ, LinearMap.coe_mk, AddHom.coe_mk] at hw
      exact ⟨z, congrArg Subtype.val (sub_eq_zero.mp ((Submodule.mem_bot k).mp ((Submodule.Quotient.eq _).mp hw)))⟩
    choose z hz using hlifts
    have hv_eq : piMkQ k 0 0 (fun r => (z r).1) = v := funext hz
    have hMz : piMkQ k 1 0 (matM_OP5 k 0 0 (fun r => (z r).1)) = 0 := by
      change piMkQ k (0 + 1) 0 (matM_OP5 k 0 0 (fun r => (z r).1)) = 0
      rw [← matM_OG_mk, hv_eq]; exact hvker
    have hMz0 : ∀ r : Fin 4, matM_OP5 k 0 0 (fun j => (z j).1) r = 0 := by
      intro r
      have h0 : (OGProj k 1).f 0 (matM_OP5 k 0 0 (fun j => (z j).1) r) = 0 := congrFun hMz r
      obtain ⟨u, hu⟩ := op5_Z0_ker_OGProj ⟨_, op5_Z0_matM z r⟩ h0
      have hneg := op5_H0_dim k (1 - 2)
      have : Subsingleton ((OP5Complex k (1 - 2)).H 0) := by
        simpa [hasDim_zero_iff] using hneg
      have hu0 : u = 0 := by
        have hq : Submodule.Quotient.mk (p := (OP5Complex k (1 - 2)).B 0) u = 0 := Subsingleton.elim _ _
        exact (Submodule.mem_bot k).mp ((Submodule.Quotient.mk_eq_zero _).mp hq)
      have hu' : (mulQMap k 1).f 0 u.1 = matM_OP5 k 0 0 (fun j => (z j).1) r := hu
      rw [← hu', hu0, ZeroMemClass.coe_zero, map_zero]
    have hz_supp : ∀ j : Fin 4, ∀ α : Exp6, (z j).1.1 (simplex0 0) α ≠ 0 → α = fun _ => 0 := by
      intro j α hne
      have hnn := (op5_Z0_const (z j)).2 (simplex0 0) α hne
      have hdeg := ((z j).1.2 (simplex0 0)).2.1 α hne
      have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2
      have h3 := hnn 3; have h4 := hnn 4; have h5 := hnn 5
      simp only [expDeg] at hdeg
      have hα0 : α 0 = 0 := by omega
      have hα1 : α 1 = 0 := by omega
      have hα2 : α 2 = 0 := by omega
      have hα3 : α 3 = 0 := by omega
      have hα4 : α 4 = 0 := by omega
      have hα5 : α 5 = 0 := by omega
      funext i; fin_cases i
      · exact hα0
      · exact hα1
      · exact hα2
      · exact hα3
      · exact hα4
      · exact hα5
    have hz_zero : ∀ j : Fin 4, (z j).1.1 (simplex0 0) (fun _ => 0) = 0 := by
      let e : Fin 6 → Exp6 := fun a i => if i = a then 1 else 0
      have hshift_eq : ∀ a : Fin 6, expShift1 a (e a) = fun _ => 0 := by
        intro a; funext i; simp only [expShift1, e]; split_ifs <;> omega
      have hshift_ne : ∀ a b : Fin 6, a ≠ b → ∀ j : Fin 4, (z j).1.1 (simplex0 0) (expShift1 a (e b)) = 0 := by
        intro a b hab j
        by_contra hne
        have h := hz_supp j _ hne
        have ha := congrFun h a
        simp only [expShift1, e, hab.symm, ↓reduceIte] at ha
        omega
      intro j
      fin_cases j
      · have h := congrFun (congrFun (congrArg Subtype.val (hMz0 1)) (simplex0 0)) (e 0)
        change -(mulP 0 ((z 0).1.1 (simplex0 0)) (e 0)) + mulP 3 ((z 2).1.1 (simplex0 0)) (e 0) +
          mulP 4 ((z 3).1.1 (simplex0 0)) (e 0) = 0 at h
        simp only [mulP, hshift_eq, hshift_ne 3 0 (by decide), hshift_ne 4 0 (by decide), add_zero, neg_eq_zero] at h
        exact h
      · have h := congrFun (congrFun (congrArg Subtype.val (hMz0 0)) (simplex0 0)) (e 0)
        change mulP 0 ((z 1).1.1 (simplex0 0)) (e 0) + mulP 1 ((z 2).1.1 (simplex0 0)) (e 0) +
          mulP 2 ((z 3).1.1 (simplex0 0)) (e 0) = 0 at h
        simp only [mulP, hshift_eq, hshift_ne 1 0 (by decide), hshift_ne 2 0 (by decide), add_zero] at h
        exact h
      · have h := congrFun (congrFun (congrArg Subtype.val (hMz0 0)) (simplex0 0)) (e 1)
        change mulP 0 ((z 1).1.1 (simplex0 0)) (e 1) + mulP 1 ((z 2).1.1 (simplex0 0)) (e 1) +
          mulP 2 ((z 3).1.1 (simplex0 0)) (e 1) = 0 at h
        simp only [mulP, hshift_eq, hshift_ne 0 1 (by decide), hshift_ne 2 1 (by decide), zero_add, add_zero] at h
        exact h
      · have h := congrFun (congrFun (congrArg Subtype.val (hMz0 0)) (simplex0 0)) (e 2)
        change mulP 0 ((z 1).1.1 (simplex0 0)) (e 2) + mulP 1 ((z 2).1.1 (simplex0 0)) (e 2) +
          mulP 2 ((z 3).1.1 (simplex0 0)) (e 2) = 0 at h
        simp only [mulP, hshift_eq, hshift_ne 0 2 (by decide), hshift_ne 1 2 (by decide), zero_add] at h
        exact h
    have hv0 : v = 0 := by
      rw [← hv_eq]
      have hz0 : (fun r => (z r).1) = 0 := by
        funext r; apply Subtype.ext; funext s α
        rw [(op5_Z0_const (z r)).1 s (simplex0 0) α]
        by_contra hne
        have h := hz_supp r α hne
        rw [h] at hne
        exact hne (hz_zero r)
      rw [hz0, map_zero]
    simp only [CochainMap.onH, Submodule.mapQ_apply, CochainMap.onZ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Submodule.Quotient.mk_eq_zero]
    exact (Submodule.mem_bot k).mpr (Subtype.ext hv0)

lemma quot_H0_vanish (k : Type) [Field k] (d : Int) (hd : d ≤ -1) :
    Subsingleton ((QuotComplex k d).H 0) := by
  let E := SES2 k d
  by_cases hd0 : d < -1
  · have h0 : dimO 0 (d + 1) = 0 := by simp [dimO]; omega
    have hdim := og4_cohom_dim k 0 (d + 1)
    rw [h0, mul_zero, hasDim_zero_iff] at hdim
    have := hdim
    exact ⟨fun x y => E.inj_zero (Subsingleton.elim _ _)⟩
  · have hd' : d = -1 := by omega
    subst hd'
    refine ⟨fun x y => (SES2 k (-1)).inj_zero ?_⟩
    rw [← sub_eq_zero, ← map_sub]
    obtain ⟨⟨⟨v, hvker⟩, hvZ⟩, hxy⟩ := Submodule.Quotient.mk_surjective _ (x - y)
    rw [← hxy]
    have hsurj := op5_H0_to_og_H0_surj k (-1 + 1)
    have hlifts : ∀ r : Fin 4, ∃ z : (OP5Complex k (-1 + 1)).Z 0,
        (OGProj k (-1 + 1)).f 0 z.1 = v r := by
      intro r
      obtain ⟨w, hw⟩ := hsurj (Submodule.Quotient.mk ⟨v r, congrFun (congrArg Subtype.val hvZ) r⟩)
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      simp only [CochainMap.onH, Submodule.mapQ_apply, CochainMap.onZ, LinearMap.coe_mk, AddHom.coe_mk] at hw
      exact ⟨z, congrArg Subtype.val (sub_eq_zero.mp ((Submodule.mem_bot k).mp ((Submodule.Quotient.eq _).mp hw)))⟩
    choose z hz using hlifts
    have hv_eq : piMkQ k (-1 + 1) 0 (fun r => (z r).1) = v := funext hz
    have hMz : piMkQ k (-1 + 1 + 1) 0 (matMtilde_OP5 k (-1 + 1) 0 (fun r => (z r).1)) = 0 := by
      rw [← matMtilde_OG_mk, hv_eq]; exact hvker
    have hMz0 : ∀ r : Fin 4, matMtilde_OP5 k (-1 + 1) 0 (fun j => (z j).1) r = 0 := by
      intro r
      have h0 : (OGProj k (-1 + 1 + 1)).f 0 (matMtilde_OP5 k (-1 + 1) 0 (fun j => (z j).1) r) = 0 := congrFun hMz r
      obtain ⟨u, hu⟩ := op5_Z0_ker_OGProj ⟨_, op5_Z0_matMtilde z r⟩ h0
      have hneg := op5_H0_dim k (-1 + 1 + 1 - 2)
      have : Subsingleton ((OP5Complex k (-1 + 1 + 1 - 2)).H 0) := by
        simpa [hasDim_zero_iff] using hneg
      have hu0 : u = 0 := by
        have hq : Submodule.Quotient.mk (p := (OP5Complex k (-1 + 1 + 1 - 2)).B 0) u = 0 := Subsingleton.elim _ _
        exact (Submodule.mem_bot k).mp ((Submodule.Quotient.mk_eq_zero _).mp hq)
      have hu' : (mulQMap k (-1 + 1 + 1)).f 0 u.1 = matMtilde_OP5 k (-1 + 1) 0 (fun j => (z j).1) r := hu
      rw [← hu', hu0, ZeroMemClass.coe_zero, map_zero]
    have hz_supp : ∀ j : Fin 4, ∀ α : Exp6, (z j).1.1 (simplex0 0) α ≠ 0 → α = fun _ => 0 := by
      intro j α hne
      have hnn := (op5_Z0_const (z j)).2 (simplex0 0) α hne
      have hdeg := ((z j).1.2 (simplex0 0)).2.1 α hne
      have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2
      have h3 := hnn 3; have h4 := hnn 4; have h5 := hnn 5
      simp only [expDeg] at hdeg
      have hα0 : α 0 = 0 := by omega
      have hα1 : α 1 = 0 := by omega
      have hα2 : α 2 = 0 := by omega
      have hα3 : α 3 = 0 := by omega
      have hα4 : α 4 = 0 := by omega
      have hα5 : α 5 = 0 := by omega
      funext i; fin_cases i
      · exact hα0
      · exact hα1
      · exact hα2
      · exact hα3
      · exact hα4
      · exact hα5
    have hz_zero : ∀ j : Fin 4, (z j).1.1 (simplex0 0) (fun _ => 0) = 0 := by
      let e : Fin 6 → Exp6 := fun a i => if i = a then 1 else 0
      have hshift_eq : ∀ a : Fin 6, expShift1 a (e a) = fun _ => 0 := by
        intro a; funext i; simp only [expShift1, e]; split_ifs <;> omega
      have hshift_ne : ∀ a b : Fin 6, a ≠ b → ∀ j : Fin 4, (z j).1.1 (simplex0 0) (expShift1 a (e b)) = 0 := by
        intro a b hab j
        by_contra hne
        have h := hz_supp j _ hne
        have ha := congrFun h a
        simp only [expShift1, e, hab.symm, ↓reduceIte] at ha
        omega
      intro j
      fin_cases j
      · have h := congrFun (congrFun (congrArg Subtype.val (hMz0 1)) (simplex0 0)) (e 5)
        change -(mulP 5 ((z 0).1.1 (simplex0 0)) (e 5)) + mulP 2 ((z 2).1.1 (simplex0 0)) (e 5) -
          mulP 1 ((z 3).1.1 (simplex0 0)) (e 5) = 0 at h
        simp only [mulP, hshift_eq, hshift_ne 2 5 (by decide), hshift_ne 1 5 (by decide),
          add_zero, sub_zero, neg_eq_zero] at h
        exact h
      · have h := congrFun (congrFun (congrArg Subtype.val (hMz0 0)) (simplex0 0)) (e 5)
        change mulP 5 ((z 1).1.1 (simplex0 0)) (e 5) - mulP 4 ((z 2).1.1 (simplex0 0)) (e 5) +
          mulP 3 ((z 3).1.1 (simplex0 0)) (e 5) = 0 at h
        simp only [mulP, hshift_eq, hshift_ne 4 5 (by decide), hshift_ne 3 5 (by decide),
          sub_zero, add_zero] at h
        exact h
      · have h := congrFun (congrFun (congrArg Subtype.val (hMz0 0)) (simplex0 0)) (e 4)
        change mulP 5 ((z 1).1.1 (simplex0 0)) (e 4) - mulP 4 ((z 2).1.1 (simplex0 0)) (e 4) +
          mulP 3 ((z 3).1.1 (simplex0 0)) (e 4) = 0 at h
        simp only [mulP, hshift_eq, hshift_ne 5 4 (by decide), hshift_ne 3 4 (by decide),
          zero_sub, add_zero, neg_eq_zero] at h
        exact h
      · have h := congrFun (congrFun (congrArg Subtype.val (hMz0 0)) (simplex0 0)) (e 3)
        change mulP 5 ((z 1).1.1 (simplex0 0)) (e 3) - mulP 4 ((z 2).1.1 (simplex0 0)) (e 3) +
          mulP 3 ((z 3).1.1 (simplex0 0)) (e 3) = 0 at h
        simp only [mulP, hshift_eq, hshift_ne 5 3 (by decide), hshift_ne 4 3 (by decide),
          sub_zero, zero_add] at h
        exact h
    have hv0 : v = 0 := by
      rw [← hv_eq]
      have hz0 : (fun r => (z r).1) = 0 := by
        funext r; apply Subtype.ext; funext s α
        rw [(op5_Z0_const (z r)).1 s (simplex0 0) α]
        by_contra hne
        have h := hz_supp r α hne
        rw [h] at hne
        exact hne (hz_zero r)
      rw [hz0, map_zero]
    simp only [CochainMap.onH, Submodule.mapQ_apply, CochainMap.onZ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Submodule.Quotient.mk_eq_zero]
    exact (Submodule.mem_bot k).mpr (Subtype.ext hv0)

lemma ses1_H0_surj (k : Type) [Field k] (d : Int) :
    Function.Surjective ((SES1 k d).π.onH 0) := by
  intro y
  obtain ⟨⟨⟨w, hwker⟩, hwZ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hsurj := op5_H0_to_og_H0_surj k (d + 1)
  have hlifts : ∀ r : Fin 4, ∃ z : (OP5Complex k (d + 1)).Z 0,
      (OGProj k (d + 1)).f 0 z.1 = w r := by
    intro r
    obtain ⟨a, ha⟩ := hsurj (Submodule.Quotient.mk ⟨w r, congrFun (congrArg Subtype.val hwZ) r⟩)
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    simp only [CochainMap.onH, Submodule.mapQ_apply, CochainMap.onZ, LinearMap.coe_mk, AddHom.coe_mk] at ha
    exact ⟨z, congrArg Subtype.val (sub_eq_zero.mp ((Submodule.mem_bot k).mp ((Submodule.Quotient.eq _).mp ha)))⟩
  choose z hz using hlifts
  have hw_eq : piMkQ k (d + 1) 0 (fun r => (z r).1) = w := funext hz
  have hMz : piMkQ k (d + 1 + 1) 0 (matMtilde_OP5 k (d + 1) 0 (fun r => (z r).1)) = 0 := by
    rw [← matMtilde_OG_mk, hw_eq]; exact hwker
  have hu_ex : ∀ r : Fin 4, ∃ u : (OP5Complex k d).Z 0,
      ∀ s α, mulQ (u.1.1 s) α = matMtilde (fun j => (z j).1.1 s) r α := by
    intro r
    have h0 : (OGProj k (d + 1 + 1)).f 0 (matMtilde_OP5 k (d + 1) 0 (fun j => (z j).1) r) = 0 := congrFun hMz r
    obtain ⟨u, hu⟩ := op5_Z0_ker_OGProj ⟨_, op5_Z0_matMtilde z r⟩ h0
    obtain ⟨u', hu'⟩ := cast_op5_Z0 (show d + 1 + 1 - 2 = d by omega) u
    refine ⟨u', fun s α => ?_⟩
    have heq : u'.1.1 s = u.1.1 s := funext (hu' s)
    rw [heq]
    exact congrFun (congrFun (congrArg Subtype.val hu) s) α
  choose u hu using hu_ex
  have hneg_u_Z : (OG4Complex k d).d 0 (piMkQ k d 0 (fun r => -((u r).1))) = 0 := by
    funext r
    change (OGComplex k d).d 0 ((OGProj k d).f 0 (-((u r).1))) = 0
    rw [(OGProj k d).comm, map_neg, show (OP5Complex k d).d 0 (u r).1 = 0 from (u r).2, neg_zero, map_zero]
  refine ⟨Submodule.Quotient.mk ⟨piMkQ k d 0 (fun r => -((u r).1)), hneg_u_Z⟩, ?_⟩
  simp only [CochainMap.onH, Submodule.mapQ_apply, CochainMap.onZ, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1; apply Subtype.ext; apply Subtype.ext
  change (matM_OG k d).f 0 (piMkQ k d 0 (fun r => -((u r).1))) = w
  rw [matM_OG_mk, ← hw_eq]
  congr 1; funext r; apply Subtype.ext; funext s α
  change matM (fun j => (-((u j).1)).1 s) r α = (z r).1.1 s α
  have hdiff : ∀ β, mulQ (fun γ => matM (fun j => (-((u j).1)).1 s) r γ - (z r).1.1 s γ) β = 0 := by
    intro β
    rw [mulQ_sub, ← matM_mulQ]
    have hmul : (fun j => mulQ ((-((u j).1)).1 s)) = fun j γ => -(matMtilde (fun i => (z i).1.1 s) j γ) := by
      funext j γ
      change mulQ (fun δ => -((u j).1.1 s δ)) γ = _
      rw [mulQ_neg, hu j s γ]
    rw [hmul]
    have hneg_matM : matM (fun j γ => -(matMtilde (fun i => (z i).1.1 s) j γ)) r β =
        -(matM (matMtilde (fun i => (z i).1.1 s)) r β) := by
      fin_cases r <;> simp only [matM, mulP] <;> ring
    rw [hneg_matM, matM_matMtilde]
    ring
  have h0 := mulQ_injective
    (isOP5_sub (isOP5_matM (fun j => isOP5_neg ((u j).1.2 s)) r) ((z r).1.2 s)).1 hdiff α
  exact sub_eq_zero.mp h0

lemma ses2_H0_surj (k : Type) [Field k] (d : Int) :
    Function.Surjective ((SES2 k d).π.onH 0) := by
  intro y
  obtain ⟨⟨⟨w, hwker⟩, hwZ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hsurj := op5_H0_to_og_H0_surj k (d + 1 + 1)
  have hlifts : ∀ r : Fin 4, ∃ z : (OP5Complex k (d + 1 + 1)).Z 0,
      (OGProj k (d + 1 + 1)).f 0 z.1 = w r := by
    intro r
    obtain ⟨a, ha⟩ := hsurj (Submodule.Quotient.mk ⟨w r, congrFun (congrArg Subtype.val hwZ) r⟩)
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    simp only [CochainMap.onH, Submodule.mapQ_apply, CochainMap.onZ, LinearMap.coe_mk, AddHom.coe_mk] at ha
    exact ⟨z, congrArg Subtype.val (sub_eq_zero.mp ((Submodule.mem_bot k).mp ((Submodule.Quotient.eq _).mp ha)))⟩
  choose z hz using hlifts
  have hw_eq : piMkQ k (d + 1 + 1) 0 (fun r => (z r).1) = w := funext hz
  have hMz : piMkQ k (d + 1 + 1 + 1) 0 (matM_OP5 k (d + 1 + 1) 0 (fun r => (z r).1)) = 0 := by
    rw [← matM_OG_mk, hw_eq]; exact hwker
  have hu_ex : ∀ r : Fin 4, ∃ u : (OP5Complex k (d + 1)).Z 0,
      ∀ s α, mulQ (u.1.1 s) α = matM (fun j => (z j).1.1 s) r α := by
    intro r
    have h0 : (OGProj k (d + 1 + 1 + 1)).f 0 (matM_OP5 k (d + 1 + 1) 0 (fun j => (z j).1) r) = 0 := congrFun hMz r
    obtain ⟨u, hu⟩ := op5_Z0_ker_OGProj ⟨_, op5_Z0_matM z r⟩ h0
    obtain ⟨u', hu'⟩ := cast_op5_Z0 (show d + 1 + 1 + 1 - 2 = d + 1 by omega) u
    refine ⟨u', fun s α => ?_⟩
    have heq : u'.1.1 s = u.1.1 s := funext (hu' s)
    rw [heq]
    exact congrFun (congrFun (congrArg Subtype.val hu) s) α
  choose u hu using hu_ex
  have hneg_u_Z : (OG4Complex k (d + 1)).d 0 (piMkQ k (d + 1) 0 (fun r => -((u r).1))) = 0 := by
    funext r
    change (OGComplex k (d + 1)).d 0 ((OGProj k (d + 1)).f 0 (-((u r).1))) = 0
    rw [(OGProj k (d + 1)).comm, map_neg, show (OP5Complex k (d + 1)).d 0 (u r).1 = 0 from (u r).2, neg_zero, map_zero]
  refine ⟨Submodule.Quotient.mk ⟨piMkQ k (d + 1) 0 (fun r => -((u r).1)), hneg_u_Z⟩, ?_⟩
  simp only [CochainMap.onH, Submodule.mapQ_apply, CochainMap.onZ, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1; apply Subtype.ext; apply Subtype.ext
  change (matMtilde_OG k (d + 1)).f 0 (piMkQ k (d + 1) 0 (fun r => -((u r).1))) = w
  rw [matMtilde_OG_mk, ← hw_eq]
  congr 1; funext r; apply Subtype.ext; funext s α
  change matMtilde (fun j => (-((u j).1)).1 s) r α = (z r).1.1 s α
  have hdiff : ∀ β, mulQ (fun γ => matMtilde (fun j => (-((u j).1)).1 s) r γ - (z r).1.1 s γ) β = 0 := by
    intro β
    rw [mulQ_sub, ← matMtilde_mulQ]
    have hmul : (fun j => mulQ ((-((u j).1)).1 s)) = fun j γ => -(matM (fun i => (z i).1.1 s) j γ) := by
      funext j γ
      change mulQ (fun δ => -((u j).1.1 s δ)) γ = _
      rw [mulQ_neg, hu j s γ]
    rw [hmul]
    have hneg_matM : matMtilde (fun j γ => -(matM (fun i => (z i).1.1 s) j γ)) r β =
        -(matMtilde (matM (fun i => (z i).1.1 s)) r β) := by
      fin_cases r <;> simp only [matMtilde, mulP] <;> ring
    rw [hneg_matM, matMtilde_matM]
    ring
  have h0 := mulQ_injective
    (isOP5_sub (isOP5_matMtilde (fun j => isOP5_neg ((u j).1.2 s)) r) ((z r).1.2 s)).1 hdiff α
  exact sub_eq_zero.mp h0

lemma sub_H5_vanish (k : Type) [Field k] (d : Int) :
    Subsingleton ((SubComplex k d).H 5) := by
  have hd_eq : (d - 2) + 1 + 1 = d := by omega
  suffices h : ∀ e : Int, Subsingleton ((SubComplex k (e + 1 + 1)).H 5) by
    have := h (d - 2); rwa [hd_eq] at this
  intro e
  refine ⟨fun x y => ?_⟩
  rw [← sub_eq_zero]
  obtain ⟨⟨⟨v, hvker⟩, hvZ⟩, hxy⟩ := Submodule.Quotient.mk_surjective _ (x - y)
  rw [← hxy, Submodule.Quotient.mk_eq_zero]
  obtain ⟨z, hz⟩ := piMkQ_surj k (e + 1 + 1) 5 v
  have hMz : piMkQ k (e + 1 + 1 + 1) 5 (matM_OP5 k (e + 1 + 1) 5 z) = 0 := by
    rw [← matM_OG_mk, hz]; exact hvker
  have hu_ex := (piMkQ_ker k (e + 1 + 1 + 1) 5 _).mp hMz
  choose u hu using hu_ex
  have hu'_ex : ∀ r : Fin 4, ∃ u' : (OP5Complex k (e + 1)).C 5,
      ∀ s α, mulQ (u'.1 s) α = matM (fun j => (z j).1 s) r α := by
    intro r
    obtain ⟨u', hu'⟩ := cast_op5_C5 (show e + 1 + 1 + 1 - 2 = e + 1 by omega) (u r)
    refine ⟨u', fun s α => ?_⟩
    rw [show u'.1 s = (u r).1 s from funext (hu' s)]
    exact congrFun (congrFun (congrArg Subtype.val (hu r)) s) α
  choose u' hu' using hu'_ex
  have hz_eq : ∀ r, matMtilde_OP5 k (e + 1) 5 (fun j => -(u' j)) r = z r := by
    intro r
    apply Subtype.ext; funext s α
    change matMtilde (fun j => (-(u' j)).1 s) r α = (z r).1 s α
    have hdiff : ∀ β, mulQ (fun γ => matMtilde (fun j => (-(u' j)).1 s) r γ - (z r).1 s γ) β = 0 := by
      intro β
      rw [mulQ_sub, ← matMtilde_mulQ]
      have hmul : (fun j => mulQ ((-(u' j)).1 s)) = fun j γ => -(matM (fun i => (z i).1 s) j γ) := by
        funext j γ
        change mulQ (fun δ => -((u' j).1 s δ)) γ = _
        rw [mulQ_neg, hu' j s γ]
      rw [hmul]
      have hneg_m : matMtilde (fun j γ => -(matM (fun i => (z i).1 s) j γ)) r β =
          -(matMtilde (matM (fun i => (z i).1 s)) r β) := by
        fin_cases r <;> simp only [matMtilde, mulP] <;> ring
      rw [hneg_m, matMtilde_matM]
      ring
    have h0 := mulQ_injective
      (isOP5_sub (isOP5_matMtilde (fun j => isOP5_neg ((u' j).2 s)) r) ((z r).2 s)).1 hdiff α
    exact sub_eq_zero.mp h0
  have : Subsingleton ((OG4Complex k (e + 1)).H 5) := by
    have h := og4_cohom_dim k 5 (e + 1)
    have hdim0 : dimO 5 (e + 1) = 0 := by simp [dimO]
    rw [hdim0, mul_zero, hasDim_zero_iff] at h
    exact h
  have huZ : (OG4Complex k (e + 1)).d 5 (piMkQ k (e + 1) 5 (fun j => -(u' j))) = 0 := by
    funext r
    have : IsEmpty (Simplex 6) := simplex_isEmpty_of_ge_6 (by omega)
    have : Subsingleton ((OP5Complex k (e + 1)).C 6) :=
      ⟨fun a b => Subtype.ext (funext fun s => isEmptyElim s)⟩
    have : Subsingleton ((OGComplex k (e + 1)).C 6) :=
      ⟨fun a b => by
        obtain ⟨a', rfl⟩ := og_mk_surj a
        obtain ⟨b', rfl⟩ := og_mk_surj b
        rw [Subsingleton.elim a' b']⟩
    exact Subsingleton.elim _ _
  have hcb : (⟨piMkQ k (e + 1) 5 (fun j => -(u' j)), huZ⟩ : (OG4Complex k (e + 1)).Z 5) ∈
      (OG4Complex k (e + 1)).B 5 := by
    have hq : Submodule.Quotient.mk (p := (OG4Complex k (e + 1)).B 5)
        ⟨piMkQ k (e + 1) 5 (fun j => -(u' j)), huZ⟩ = 0 := Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp hq
  change ∃ c : (OG4Complex k (e + 1)).C 4, (OG4Complex k (e + 1)).d 4 c = _ at hcb
  obtain ⟨c, hc⟩ := hcb
  change ∃ b : (SubComplex k (e + 1 + 1)).C 4, (SubComplex k (e + 1 + 1)).d 4 b = _
  refine ⟨(SES2 k e).π.f 4 c, ?_⟩
  apply Subtype.ext
  change (OG4Complex k (e + 1 + 1)).d 4 ((matMtilde_OG k (e + 1)).f 4 c) = v
  rw [(matMtilde_OG k (e + 1)).comm 4 c, hc, matMtilde_OG_mk,
    show matMtilde_OP5 k (e + 1) 5 (fun j => -(u' j)) = z from funext hz_eq, hz]

lemma quot_H5_vanish (k : Type) [Field k] (d : Int) :
    Subsingleton ((QuotComplex k d).H 5) := by
  refine ⟨fun x y => ?_⟩
  rw [← sub_eq_zero]
  obtain ⟨⟨⟨v, hvker⟩, hvZ⟩, hxy⟩ := Submodule.Quotient.mk_surjective _ (x - y)
  rw [← hxy, Submodule.Quotient.mk_eq_zero]
  obtain ⟨z, hz⟩ := piMkQ_surj k (d + 1) 5 v
  have hMz : piMkQ k (d + 1 + 1) 5 (matMtilde_OP5 k (d + 1) 5 z) = 0 := by
    rw [← matMtilde_OG_mk, hz]; exact hvker
  have hu_ex := (piMkQ_ker k (d + 1 + 1) 5 _).mp hMz
  choose u hu using hu_ex
  have hu'_ex : ∀ r : Fin 4, ∃ u' : (OP5Complex k d).C 5,
      ∀ s α, mulQ (u'.1 s) α = matMtilde (fun j => (z j).1 s) r α := by
    intro r
    obtain ⟨u', hu'⟩ := cast_op5_C5 (show d + 1 + 1 - 2 = d by omega) (u r)
    refine ⟨u', fun s α => ?_⟩
    rw [show u'.1 s = (u r).1 s from funext (hu' s)]
    exact congrFun (congrFun (congrArg Subtype.val (hu r)) s) α
  choose u' hu' using hu'_ex
  have hz_eq : ∀ r, matM_OP5 k d 5 (fun j => -(u' j)) r = z r := by
    intro r
    apply Subtype.ext; funext s α
    change matM (fun j => (-(u' j)).1 s) r α = (z r).1 s α
    have hdiff : ∀ β, mulQ (fun γ => matM (fun j => (-(u' j)).1 s) r γ - (z r).1 s γ) β = 0 := by
      intro β
      rw [mulQ_sub, ← matM_mulQ]
      have hmul : (fun j => mulQ ((-(u' j)).1 s)) = fun j γ => -(matMtilde (fun i => (z i).1 s) j γ) := by
        funext j γ
        change mulQ (fun δ => -((u' j).1 s δ)) γ = _
        rw [mulQ_neg, hu' j s γ]
      rw [hmul]
      have hneg_m : matM (fun j γ => -(matMtilde (fun i => (z i).1 s) j γ)) r β =
          -(matM (matMtilde (fun i => (z i).1 s)) r β) := by
        fin_cases r <;> simp only [matM, mulP] <;> ring
      rw [hneg_m, matM_matMtilde]
      ring
    have h0 := mulQ_injective
      (isOP5_sub (isOP5_matM (fun j => isOP5_neg ((u' j).2 s)) r) ((z r).2 s)).1 hdiff α
    exact sub_eq_zero.mp h0
  have : Subsingleton ((OG4Complex k d).H 5) := by
    have h := og4_cohom_dim k 5 d
    have hdim0 : dimO 5 d = 0 := by simp [dimO]
    rw [hdim0, mul_zero, hasDim_zero_iff] at h
    exact h
  have huZ : (OG4Complex k d).d 5 (piMkQ k d 5 (fun j => -(u' j))) = 0 := by
    funext r
    have : IsEmpty (Simplex 6) := simplex_isEmpty_of_ge_6 (by omega)
    have : Subsingleton ((OP5Complex k d).C 6) :=
      ⟨fun a b => Subtype.ext (funext fun s => isEmptyElim s)⟩
    have : Subsingleton ((OGComplex k d).C 6) :=
      ⟨fun a b => by
        obtain ⟨a', rfl⟩ := og_mk_surj a
        obtain ⟨b', rfl⟩ := og_mk_surj b
        rw [Subsingleton.elim a' b']⟩
    exact Subsingleton.elim _ _
  have hcb : (⟨piMkQ k d 5 (fun j => -(u' j)), huZ⟩ : (OG4Complex k d).Z 5) ∈
      (OG4Complex k d).B 5 := by
    have hq : Submodule.Quotient.mk (p := (OG4Complex k d).B 5)
        ⟨piMkQ k d 5 (fun j => -(u' j)), huZ⟩ = 0 := Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp hq
  change ∃ c : (OG4Complex k d).C 4, (OG4Complex k d).d 4 c = _ at hcb
  obtain ⟨c, hc⟩ := hcb
  change ∃ b : (QuotComplex k d).C 4, (QuotComplex k d).d 4 b = _
  refine ⟨(SES1 k d).π.f 4 c, ?_⟩
  apply Subtype.ext
  change (OG4Complex k (d + 1)).d 4 ((matM_OG k d).f 4 c) = v
  rw [(matM_OG k d).comm 4 c, hc, matM_OG_mk, show matM_OP5 k d 5 (fun j => -(u' j)) = z from funext hz_eq, hz]

/-! Section 11: Complete Cohomology Dimensions of S(d) and Q(d) -/

lemma sub_H1_vanish (k : Type) [Field k] (d : Int) : Subsingleton ((SubComplex k d).H 1) := by
  let E := SES1 k d
  have : Subsingleton ((OG4Complex k d).H 1) := by
    have h := og4_cohom_dim k 1 d
    have h0 : dimO 1 d = 0 := by simp [dimO]
    rwa [h0, mul_zero, hasDim_zero_iff] at h
  refine ⟨fun x y => ?_⟩
  rw [← sub_eq_zero]
  have hker : x - y ∈ LinearMap.ker (E.ι.onH 1) := by
    simp [LinearMap.mem_ker, Subsingleton.elim (E.ι.onH 1 (x - y)) 0]
  rw [E.exact_A 0] at hker
  obtain ⟨c, hc⟩ := hker
  obtain ⟨b, hb⟩ := ses1_H0_surj k d c
  rw [← hc, ← hb]
  have hmem : E.π.onH 0 b ∈ LinearMap.ker (E.delta 0) := by
    rw [E.exact_C 0]; exact ⟨b, rfl⟩
  exact hmem

lemma quot_H1_vanish (k : Type) [Field k] (d : Int) : Subsingleton ((QuotComplex k d).H 1) := by
  let E := SES2 k d
  have : Subsingleton ((OG4Complex k (d + 1)).H 1) := by
    have h := og4_cohom_dim k 1 (d + 1)
    have h0 : dimO 1 (d + 1) = 0 := by simp [dimO]
    rwa [h0, mul_zero, hasDim_zero_iff] at h
  refine ⟨fun x y => ?_⟩
  rw [← sub_eq_zero]
  have hker : x - y ∈ LinearMap.ker (E.ι.onH 1) := by
    simp [LinearMap.mem_ker, Subsingleton.elim (E.ι.onH 1 (x - y)) 0]
  rw [E.exact_A 0] at hker
  obtain ⟨c, hc⟩ := hker
  obtain ⟨b, hb⟩ := ses2_H0_surj k d c
  rw [← hc, ← hb]
  have hmem : E.π.onH 0 b ∈ LinearMap.ker (E.delta 0) := by
    rw [E.exact_C 0]; exact ⟨b, rfl⟩
  exact hmem

lemma sub_H2_vanish (k : Type) [Field k] (d : Int) : Subsingleton ((SubComplex k d).H 2) := by
  let E := SES1 k d
  have : Subsingleton ((OG4Complex k d).H 2) := by
    have h := og4_cohom_dim k 2 d
    have h0 : dimO 2 d = 0 := by simp [dimO]
    rwa [h0, mul_zero, hasDim_zero_iff] at h
  have := quot_H1_vanish k d
  refine ⟨fun x y => ?_⟩
  rw [← sub_eq_zero]
  have hker : x - y ∈ LinearMap.ker (E.ι.onH 2) := by
    simp [LinearMap.mem_ker, Subsingleton.elim (E.ι.onH 2 (x - y)) 0]
  rw [E.exact_A 1] at hker
  obtain ⟨c, hc⟩ := hker
  rw [← hc, Subsingleton.elim c 0, map_zero]

lemma quot_H2_vanish (k : Type) [Field k] (d : Int) : Subsingleton ((QuotComplex k d).H 2) := by
  let E := SES2 k d
  have : Subsingleton ((OG4Complex k (d + 1)).H 2) := by
    have h := og4_cohom_dim k 2 (d + 1)
    have h0 : dimO 2 (d + 1) = 0 := by simp [dimO]
    rwa [h0, mul_zero, hasDim_zero_iff] at h
  have := sub_H1_vanish k (d + 1 + 1)
  refine ⟨fun x y => ?_⟩
  rw [← sub_eq_zero]
  have hker : x - y ∈ LinearMap.ker (E.ι.onH 2) := by
    simp [LinearMap.mem_ker, Subsingleton.elim (E.ι.onH 2 (x - y)) 0]
  rw [E.exact_A 1] at hker
  obtain ⟨c, hc⟩ := hker
  rw [← hc, Subsingleton.elim c 0, map_zero]

lemma sub_H3_vanish (k : Type) [Field k] (d : Int) : Subsingleton ((SubComplex k d).H 3) := by
  let E := SES1 k d
  have : Subsingleton ((OG4Complex k d).H 3) := by
    have h := og4_cohom_dim k 3 d
    have h0 : dimO 3 d = 0 := by simp [dimO]
    rwa [h0, mul_zero, hasDim_zero_iff] at h
  have := quot_H2_vanish k d
  refine ⟨fun x y => ?_⟩
  rw [← sub_eq_zero]
  have hker : x - y ∈ LinearMap.ker (E.ι.onH 3) := by
    simp [LinearMap.mem_ker, Subsingleton.elim (E.ι.onH 3 (x - y)) 0]
  rw [E.exact_A 2] at hker
  obtain ⟨c, hc⟩ := hker
  rw [← hc, Subsingleton.elim c 0, map_zero]

lemma quot_H3_vanish (k : Type) [Field k] (d : Int) : Subsingleton ((QuotComplex k d).H 3) := by
  let E := SES2 k d
  have : Subsingleton ((OG4Complex k (d + 1)).H 3) := by
    have h := og4_cohom_dim k 3 (d + 1)
    have h0 : dimO 3 (d + 1) = 0 := by simp [dimO]
    rwa [h0, mul_zero, hasDim_zero_iff] at h
  have := sub_H2_vanish k (d + 1 + 1)
  refine ⟨fun x y => ?_⟩
  rw [← sub_eq_zero]
  have hker : x - y ∈ LinearMap.ker (E.ι.onH 3) := by
    simp [LinearMap.mem_ker, Subsingleton.elim (E.ι.onH 3 (x - y)) 0]
  rw [E.exact_A 2] at hker
  obtain ⟨c, hc⟩ := hker
  rw [← hc, Subsingleton.elim c 0, map_zero]

lemma binom_diff_identity (m : Nat) :
    binom (m + 5) 5 - binom (m + 3) 5 = binom (m + 4) 4 + binom (m + 3) 4 := by
  have h1 : binom (m + 5) 5 = binom (m + 4) 4 + binom (m + 4) 5 := rfl
  have h2 : binom (m + 4) 5 = binom (m + 3) 4 + binom (m + 3) 5 := rfl
  omega

lemma sub_quot_H0_dim (k : Type) [Field k] :
    ∀ d : Int, HasDim k ((SubComplex k d).H 0) (dimS 0 d) ∧
               HasDim k ((QuotComplex k d).H 0) (dimE 0 d) := by
  have hnonneg : ∀ n : Nat,
      HasDim k ((SubComplex k (n : Int)).H 0) (dimS 0 (n : Int)) ∧
      HasDim k ((QuotComplex k ((n : Int) - 1)).H 0) (dimE 0 ((n : Int) - 1)) := by
    intro n
    induction n with
    | zero =>
      have hS0 : dimS 0 ((0 : Nat) : Int) = 0 := by simp [dimS]
      have hE0 : dimE 0 (((0 : Nat) : Int) - 1) = 0 := by simp [dimE]
      refine ⟨?_, ?_⟩
      · rw [hS0, hasDim_zero_iff]
        exact sub_H0_vanish k ((0 : Nat) : Int) (by omega)
      · rw [hE0, hasDim_zero_iff]
        exact quot_H0_vanish k (((0 : Nat) : Int) - 1) (by omega)
    | succ n ih =>
      obtain ⟨hSn, hQnm1⟩ := ih
      have hSn1 : HasDim k ((SubComplex k ((n + 1 : Nat) : Int)).H 0) (dimS 0 ((n + 1 : Nat) : Int)) := by
        let E := SES2 k ((n : Int) - 1)
        have h1 := hasDim_of_ses_right (E.ι.onH 0) (E.π.onH 0) E.inj_zero (ses2_H0_surj k ((n : Int) - 1))
          (E.exact_B 0) hQnm1 (by have h := og4_cohom_dim k 0 (n : Int); rwa [show (n : Int) = ((n : Int) - 1) + 1 by omega] at h)
        have hcast : (((n : Int) - 1) + 1 + 1) = ((n + 1 : Nat) : Int) := by omega
        have hcast2 : (((n : Int) - 1) + 1) = (n : Int) := by omega
        rw [hcast, hcast2] at h1
        have hdimEq : 4 * dimO 0 (n : Int) - dimE 0 ((n : Int) - 1) = dimS 0 ((n + 1 : Nat) : Int) := by
          cases n with
          | zero => simp [dimO, dimE, dimS, binom]
          | succ m =>
            have hge1 : (0 : Int) ≤ ((m + 1 : Nat) : Int) := by omega
            have hge2 : (0 : Int) ≤ ((m + 1 : Nat) : Int) - 1 := by omega
            have hge3 : (1 : Int) ≤ ((m + 1 + 1 : Nat) : Int) := by omega
            simp only [dimO, dimE, dimS, hge1, hge2, hge3, and_self, ↓reduceIte]
            have hto1 : (((m + 1 : Nat) : Int) - 1).toNat = m := by omega
            have hto2 : (((m + 1 : Nat) : Int)).toNat = m + 1 := by omega
            have hto3 : (((m + 1 + 1 : Nat) : Int)).toNat = m + 2 := by omega
            rw [hto1, hto2, hto3, binom_diff_identity (m + 1)]
            have h4 : m + 1 + 3 = m + 4 := by omega
            have h5 : m + 2 + 3 = m + 5 := by omega
            have h6 : m + 1 + 4 = m + 5 := by omega
            rw [h4, h5, h6]; omega
        rw [hdimEq] at h1
        exact h1.2
      have hQn : HasDim k ((QuotComplex k (((n + 1 : Nat) : Int) - 1)).H 0) (dimE 0 (((n + 1 : Nat) : Int) - 1)) := by
        have heq : (((n + 1 : Nat) : Int) - 1) = (n : Int) := by omega
        rw [heq]
        let E := SES1 k (n : Int)
        have h1 := hasDim_of_ses_right (E.ι.onH 0) (E.π.onH 0) E.inj_zero (ses1_H0_surj k (n : Int))
          (E.exact_B 0) hSn (og4_cohom_dim k 0 (n : Int))
        have hdimEq : 4 * dimO 0 (n : Int) - dimS 0 (n : Int) = dimE 0 (n : Int) := by
          cases n with
          | zero => simp [dimO, dimE, dimS, binom]
          | succ m =>
            have hge1 : (0 : Int) ≤ ((m + 1 : Nat) : Int) := by omega
            have hge2 : (1 : Int) ≤ ((m + 1 : Nat) : Int) := by omega
            simp only [dimO, dimE, dimS, hge1, hge2, and_self, ↓reduceIte]
            have hto : (((m + 1 : Nat) : Int)).toNat = m + 1 := by omega
            rw [hto, binom_diff_identity (m + 1)]
            omega
        rw [hdimEq] at h1
        exact h1.2
      exact ⟨hSn1, hQn⟩
  intro d
  constructor
  · by_cases hd : 0 ≤ d
    · have h := (hnonneg d.toNat).1
      have hto : (d.toNat : Int) = d := by omega
      rwa [hto] at h
    · have h0 : dimS 0 d = 0 := by simp [dimS]; omega
      rw [h0, hasDim_zero_iff]
      exact sub_H0_vanish k d (by omega)
  · by_cases hd : 0 ≤ d
    · have h := (hnonneg (d.toNat + 1)).2
      have hto : ((d.toNat + 1 : Nat) : Int) - 1 = d := by omega
      rwa [hto] at h
    · have h0 : dimE 0 d = 0 := by simp [dimE]; omega
      rw [h0, hasDim_zero_iff]
      exact quot_H0_vanish k d (by omega)

lemma ses1_H4_inj (k : Type) [Field k] (d : Int) :
    Function.Injective ((SES1 k d).ι.onH 4) := by
  let E := SES1 k d
  rw [← LinearMap.ker_eq_bot, E.exact_A 3]
  have := quot_H3_vanish k d
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨c, rfl⟩
  rw [Subsingleton.elim c 0, map_zero]

lemma ses1_H4_surj (k : Type) [Field k] (d : Int) :
    Function.Surjective ((SES1 k d).π.onH 4) := by
  let E := SES1 k d
  rw [← LinearMap.range_eq_top, ← E.exact_C 4]
  have := sub_H5_vanish k d
  ext x; simp [Subsingleton.elim (E.delta 4 x) 0]

lemma ses2_H4_inj (k : Type) [Field k] (d : Int) :
    Function.Injective ((SES2 k d).ι.onH 4) := by
  let E := SES2 k d
  rw [← LinearMap.ker_eq_bot, E.exact_A 3]
  have := sub_H3_vanish k (d + 1 + 1)
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨c, rfl⟩
  rw [Subsingleton.elim c 0, map_zero]

lemma ses2_H4_surj (k : Type) [Field k] (d : Int) :
    Function.Surjective ((SES2 k d).π.onH 4) := by
  let E := SES2 k d
  rw [← LinearMap.range_eq_top, ← E.exact_C 4]
  have := quot_H5_vanish k d
  ext x; simp [Subsingleton.elim (E.delta 4 x) 0]

lemma sub_quot_H4_dim (k : Type) [Field k] :
    ∀ d : Int, HasDim k ((SubComplex k d).H 4) (dimS 4 d) ∧
               HasDim k ((QuotComplex k d).H 4) (dimE 4 d) := by
  have hge_neg3 : ∀ d : Int, -3 ≤ d →
      Subsingleton ((SubComplex k d).H 4) ∧ Subsingleton ((QuotComplex k (d - 1)).H 4) := by
    intro d hd
    have hO : Subsingleton ((OG4Complex k d).H 4) := by
      have h := og4_cohom_dim k 4 d
      have h0 : dimO 4 d = 0 := by simp [dimO]; omega
      rwa [h0, mul_zero, hasDim_zero_iff] at h
    have := hO
    have hO' : Subsingleton ((OG4Complex k ((d - 1) + 1)).H 4) := by
      rwa [show (d - 1) + 1 = d by omega]
    have := hO'
    exact ⟨⟨fun x y => ses1_H4_inj k d (Subsingleton.elim _ _)⟩,
           ⟨fun x y => ses2_H4_inj k (d - 1) (Subsingleton.elim _ _)⟩⟩
  have hneg : ∀ n : Nat,
      HasDim k ((SubComplex k (-3 - (n : Int))).H 4) (dimS 4 (-3 - (n : Int))) ∧
      HasDim k ((QuotComplex k (-4 - (n : Int))).H 4) (dimE 4 (-4 - (n : Int))) := by
    intro n
    induction n with
    | zero =>
      have ⟨hS, hQ⟩ := hge_neg3 (-3) (by omega)
      refine ⟨?_, ?_⟩
      · simp only [Nat.cast_zero, sub_zero, dimS, show (4 : Nat) ≠ 0 by decide, false_and, ↓reduceIte,
          show ¬ ((-3 : Int) ≤ -4) by omega, and_false, hasDim_zero_iff]
        exact hS
      · simp only [Nat.cast_zero, sub_zero, dimE, show (4 : Nat) ≠ 0 by decide, false_and, ↓reduceIte,
          show ¬ ((-4 : Int) ≤ -5) by omega, and_false, hasDim_zero_iff]
        exact hQ
    | succ n ih =>
      obtain ⟨hSn, hQn⟩ := ih
      have hSn1 : HasDim k ((SubComplex k (-3 - ((n + 1 : Nat) : Int))).H 4)
          (dimS 4 (-3 - ((n + 1 : Nat) : Int))) := by
        have hd : -3 - ((n + 1 : Nat) : Int) = -4 - (n : Int) := by omega
        rw [hd]
        let E := SES1 k (-4 - (n : Int))
        have h1 := hasDim_of_ses_left (E.ι.onH 4) (E.π.onH 4) (ses1_H4_inj k _) (ses1_H4_surj k _)
          (E.exact_B 4) (og4_cohom_dim k 4 (-4 - (n : Int))) hQn
        have hdimEq : 4 * dimO 4 (-4 - (n : Int)) - dimE 4 (-4 - (n : Int)) = dimS 4 (-4 - (n : Int)) := by
          cases n with
          | zero => simp [dimO, dimE, dimS, binom]
          | succ m =>
            have hle1 : -4 - ((m + 1 : Nat) : Int) ≤ -4 := by omega
            have hle2 : -4 - ((m + 1 : Nat) : Int) ≤ -5 := by omega
            simp only [dimO, dimE, dimS, show (4 : Nat) ≠ 0 by decide, false_and, ↓reduceIte,
              hle1, hle2, and_self]
            have hto1 : (-(-4 - ((m + 1 : Nat) : Int)) + 1).toNat = (m + 1) + 5 := by omega
            have hto2 : (-(-4 - ((m + 1 : Nat) : Int)) - 1).toNat = (m + 1) + 3 := by omega
            have hto3 : (-(-4 - ((m + 1 : Nat) : Int))).toNat = (m + 1) + 4 := by omega
            rw [hto1, hto2, hto3, binom_diff_identity (m + 1)]
            have h3 : m + 1 + 3 = m + 4 := by omega
            have h4 : m + 1 + 4 = m + 5 := by omega
            rw [h3, h4]; omega
        rw [hdimEq] at h1
        exact h1.2
      have hQn1 : HasDim k ((QuotComplex k (-4 - ((n + 1 : Nat) : Int))).H 4)
          (dimE 4 (-4 - ((n + 1 : Nat) : Int))) := by
        have hd1 : -4 - ((n + 1 : Nat) : Int) = (-4 - (n : Int)) - 1 := by omega
        have hd2 : ((-4 - (n : Int)) - 1) + 1 = -4 - (n : Int) := by omega
        have hd3 : ((-4 - (n : Int)) - 1) + 1 + 1 = -3 - (n : Int) := by omega
        rw [hd1]
        let E := SES2 k ((-4 - (n : Int)) - 1)
        have hSn' : HasDim k ((SubComplex k (((-4 - (n : Int)) - 1) + 1 + 1)).H 4) (dimS 4 (-3 - (n : Int))) := by
          rwa [hd3]
        have hO' : HasDim k ((OG4Complex k (((-4 - (n : Int)) - 1) + 1)).H 4) (4 * dimO 4 (-4 - (n : Int))) := by
          rw [hd2]; exact og4_cohom_dim k 4 (-4 - (n : Int))
        have h1 := hasDim_of_ses_left (E.ι.onH 4) (E.π.onH 4) (ses2_H4_inj k _) (ses2_H4_surj k _)
          (E.exact_B 4) hO' hSn'
        have hdimEq : 4 * dimO 4 (-4 - (n : Int)) - dimS 4 (-3 - (n : Int)) = dimE 4 ((-4 - (n : Int)) - 1) := by
          cases n with
          | zero => simp [dimO, dimE, dimS, binom]
          | succ m =>
            have hle1 : -4 - ((m + 1 : Nat) : Int) ≤ -4 := by omega
            have hle2 : -3 - ((m + 1 : Nat) : Int) ≤ -4 := by omega
            have hle3 : -4 - ((m + 1 : Nat) : Int) - 1 ≤ -5 := by omega
            simp only [dimO, dimE, dimS, show (4 : Nat) ≠ 0 by decide, false_and, ↓reduceIte,
              hle1, hle2, hle3, and_self]
            have hto1 : (-(-4 - ((m + 1 : Nat) : Int)) + 1).toNat = (m + 1) + 5 := by omega
            have hto2 : (-(-4 - ((m + 1 : Nat) : Int)) - 1).toNat = (m + 1) + 3 := by omega
            have hto3 : (-(-3 - ((m + 1 : Nat) : Int))).toNat = (m + 1) + 3 := by omega
            have hto4 : (-(-4 - ((m + 1 : Nat) : Int) - 1) - 1).toNat = (m + 1) + 4 := by omega
            rw [hto1, hto2, hto3, hto4, binom_diff_identity (m + 1)]
            omega
        rw [hdimEq] at h1
        exact h1.2
      exact ⟨hSn1, hQn1⟩
  intro d
  constructor
  · by_cases hd : -3 ≤ d
    · have h0 : dimS 4 d = 0 := by simp [dimS]; omega
      rw [h0, hasDim_zero_iff]
      exact (hge_neg3 d hd).1
    · have h := (hneg (-3 - d).toNat).1
      have hto : -3 - ((-3 - d).toNat : Int) = d := by omega
      rwa [hto] at h
  · by_cases hd : -4 ≤ d
    · have h0 : dimE 4 d = 0 := by simp [dimE]; omega
      rw [h0, hasDim_zero_iff]
      have h := (hge_neg3 (d + 1) (by omega)).2
      have h1 : d + 1 - 1 = d := by omega
      rwa [h1] at h
    · have h := (hneg (-4 - d).toNat).2
      have hto : -4 - ((-4 - d).toNat : Int) = d := by omega
      rwa [hto] at h

lemma sub_cohom_dim (k : Type) [Field k] (i : Nat) (d : Int) :
    HasDim k ((SubComplex k d).H i) (dimS i d) := by
  match i with
  | 0 => exact (sub_quot_H0_dim k d).1
  | 1 => simp only [dimS, show (1 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 4 by decide, false_and, ↓reduceIte, hasDim_zero_iff]; exact sub_H1_vanish k d
  | 2 => simp only [dimS, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 4 by decide, false_and, ↓reduceIte, hasDim_zero_iff]; exact sub_H2_vanish k d
  | 3 => simp only [dimS, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 4 by decide, false_and, ↓reduceIte, hasDim_zero_iff]; exact sub_H3_vanish k d
  | 4 => exact (sub_quot_H4_dim k d).1
  | 5 => simp only [dimS, show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 4 by decide, false_and, ↓reduceIte, hasDim_zero_iff]; exact sub_H5_vanish k d
  | n + 6 =>
    have h0 : dimS (n + 6) d = 0 := by simp [dimS]
    rw [h0, hasDim_zero_iff]
    have : IsEmpty (Simplex (n + 6)) := simplex_isEmpty_of_ge_6 (by omega)
    have : Subsingleton ((OP5Complex k d).C (n + 6)) :=
      ⟨fun a b => Subtype.ext (funext fun s => isEmptyElim s)⟩
    have : Subsingleton ((OGComplex k d).C (n + 6)) :=
      ⟨fun x y => by
        dsimp only [OGComplex] at x y
        obtain ⟨a, rfl⟩ := og_mk_surj x
        obtain ⟨b, rfl⟩ := og_mk_surj y
        rw [Subsingleton.elim a b]⟩
    have : Subsingleton ((OG4Complex k d).C (n + 6)) := inferInstance
    have : Subsingleton ((SubComplex k d).C (n + 6)) :=
      ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
    have : Subsingleton ((SubComplex k d).Z (n + 6)) :=
      ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
    exact ⟨fun x y => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [Subsingleton.elim a b]⟩

lemma quot_cohom_dim (k : Type) [Field k] (i : Nat) (d : Int) :
    HasDim k ((QuotComplex k d).H i) (dimE i d) := by
  match i with
  | 0 => exact (sub_quot_H0_dim k d).2
  | 1 => simp only [dimE, show (1 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 4 by decide, false_and, ↓reduceIte, hasDim_zero_iff]; exact quot_H1_vanish k d
  | 2 => simp only [dimE, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 4 by decide, false_and, ↓reduceIte, hasDim_zero_iff]; exact quot_H2_vanish k d
  | 3 => simp only [dimE, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 4 by decide, false_and, ↓reduceIte, hasDim_zero_iff]; exact quot_H3_vanish k d
  | 4 => exact (sub_quot_H4_dim k d).2
  | 5 => simp only [dimE, show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 4 by decide, false_and, ↓reduceIte, hasDim_zero_iff]; exact quot_H5_vanish k d
  | n + 6 =>
    have h0 : dimE (n + 6) d = 0 := by simp [dimE]
    rw [h0, hasDim_zero_iff]
    have : IsEmpty (Simplex (n + 6)) := simplex_isEmpty_of_ge_6 (by omega)
    have : Subsingleton ((OP5Complex k (d + 1)).C (n + 6)) :=
      ⟨fun a b => Subtype.ext (funext fun s => isEmptyElim s)⟩
    have : Subsingleton ((OGComplex k (d + 1)).C (n + 6)) :=
      ⟨fun x y => by
        obtain ⟨a, rfl⟩ := og_mk_surj x
        obtain ⟨b, rfl⟩ := og_mk_surj y
        rw [Subsingleton.elim a b]⟩
    have : Subsingleton ((OG4Complex k (d + 1)).C (n + 6)) := inferInstance
    have : Subsingleton ((QuotComplex k d).C (n + 6)) :=
      ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
    have : Subsingleton ((QuotComplex k d).Z (n + 6)) :=
      ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
    exact ⟨fun x y => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [Subsingleton.elim a b]⟩

/-! Section 12: Bridge from Cochain Cohomology to HasCohomDim1 / HasCohomDim4 -/

lemma op5_sum_apply {k : Type} [Field k] {d : Int} {q n : Nat}
    (a : Fin n → k) (e : Fin n → (OP5Complex k d).C q) (s : Simplex q) (α : Exp6) :
    (∑ i : Fin n, a i • e i).1 s α = finSum (fun i => a i * (e i).1 s α) := by
  rw [finSum_eq_sum]
  have h : ∀ (I : Finset (Fin n)), (∑ i ∈ I, a i • e i).1 s α = ∑ i ∈ I, a i * (e i).1 s α := by
    intro I
    induction I using Finset.induction_on with
    | empty => rfl
    | insert i I hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact congrArg (a i * (e i).1 s α + ·) ih
  exact h Finset.univ

lemma mkQ_sum_smul {k : Type} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (p : Submodule k V) {n : Nat} (a : Fin n → k) (v : Fin n → V) :
    (∑ i : Fin n, a i • (Submodule.Quotient.mk (p := p) (v i))) =
      Submodule.Quotient.mk (p := p) (∑ i : Fin n, a i • v i) := by
  simp only [← Submodule.mkQ_apply, ← map_smul, ← map_sum]

lemma og_mkQ_eq_zero_iff {k : Type} [Field k] {d : Int} {q : Nat} (c : (OP5Complex k d).C q) :
    (OGProj k d).f q c = 0 ↔
      ∀ s : Simplex q, IsOGRel k d s (c.1 s) (fun _ => 0) := by
  have hker : (OGProj k d).f q c = 0 ↔ c ∈ LinearMap.range ((mulQMap k d).f q) := by
    change c ∈ LinearMap.ker ((OGSES k d).π.f q) ↔ c ∈ LinearMap.range ((OGSES k d).ι.f q)
    rw [(OGSES k d).exact q]
  rw [hker]
  constructor
  · rintro ⟨h, hh⟩ s
    refine ⟨h.1 s, h.2 s, fun α => ?_⟩
    rw [sub_zero]
    exact (congrFun (congrFun (congrArg Subtype.val hh) s) α).symm
  · intro h
    choose u huOP huEq using h
    refine ⟨⟨u, huOP⟩, ?_⟩
    apply Subtype.ext; funext s α
    have := huEq s α
    rw [sub_zero] at this
    exact this.symm

lemma coe_sum_smul_Z {k : Type} [Field k] {X : Cochain k} {q n : Nat}
    (a : Fin n → k) (z : Fin n → X.Z q) :
    (∑ i : Fin n, a i • z i).1 = ∑ i : Fin n, a i • (z i).1 := by
  have h : ∀ (I : Finset (Fin n)), (∑ i ∈ I, a i • z i).1 = ∑ i ∈ I, a i • (z i).1 := by
    intro I; induction I using Finset.induction_on with
    | empty => rfl
    | insert i I hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact congrArg (a i • (z i).1 + ·) ih
  exact h Finset.univ

lemma coe_sum_smul_sub {k : Type} [Field k] {d : Int} {q n : Nat}
    (a : Fin n → k) (v : Fin n → (SubComplex k d).C q) :
    (∑ i : Fin n, a i • v i).1 = ∑ i : Fin n, a i • (v i).1 := by
  have h : ∀ (I : Finset (Fin n)), (∑ i ∈ I, a i • v i).1 = ∑ i ∈ I, a i • (v i).1 := by
    intro I; induction I using Finset.induction_on with
    | empty => rfl
    | insert i I hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact congrArg (a i • (v i).1 + ·) ih
  exact h Finset.univ

lemma coe_sum_smul_quot {k : Type} [Field k] {d : Int} {q n : Nat}
    (a : Fin n → k) (v : Fin n → (QuotComplex k d).C q) :
    (∑ i : Fin n, a i • v i).1 = ∑ i : Fin n, a i • (v i).1 := by
  have h : ∀ (I : Finset (Fin n)), (∑ i ∈ I, a i • v i).1 = ∑ i ∈ I, a i • (v i).1 := by
    intro I; induction I using Finset.induction_on with
    | empty => rfl
    | insert i I hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact congrArg (a i • (v i).1 + ·) ih
  exact h Finset.univ

lemma hasCohomDim1_of_og {k : Type} [Field k] {d : Int} {q n : Nat}
    (hdim : HasDim k ((OGComplex k d).H q) n) :
    HasCohomDim1 k (IsOGCocycle k d q) (IsOGCoboundary k d q) n := by
  obtain ⟨hfin, hr⟩ := hdim
  let B := Module.finBasisOfFinrankEq k ((OGComplex k d).H q) hr
  have hlifts : ∀ j : Fin n, ∃ c : (OP5Complex k d).C q,
      ∃ hz : (OGComplex k d).d q ((OGProj k d).f q c) = 0,
        Submodule.Quotient.mk (p := (OGComplex k d).B q) ⟨(OGProj k d).f q c, LinearMap.mem_ker.mpr hz⟩ = B j := by
    intro j
    obtain ⟨⟨x, hx⟩, hBx⟩ := Submodule.Quotient.mk_surjective _ (B j)
    obtain ⟨c, rfl⟩ := og_mk_surj x
    exact ⟨c, LinearMap.mem_ker.mp hx, hBx⟩
  choose e heZ heB using hlifts
  refine ⟨fun j => (e j).1, ?_, ?_, ?_⟩
  · intro j
    refine ⟨(e j).2, ?_⟩
    have h1 := heZ j
    rw [(OGProj k d).comm] at h1
    exact (og_mkQ_eq_zero_iff ((OP5Complex k d).d q (e j))).mp h1
  · intro a hB j
    let lin : (OP5Complex k d).C q := ∑ i : Fin n, a i • e i
    have hlin_val : ∀ s α, lin.1 s α = finSum (fun i => a i * (e i).1 s α) :=
      op5_sum_apply a e
    have hlin_mk : (OGProj k d).f q lin = ∑ i : Fin n, a i • (OGProj k d).f q (e i) := by
      simp only [lin, map_sum, map_smul]
    have hlinZ : (OGComplex k d).d q ((OGProj k d).f q lin) = 0 := by
      rw [hlin_mk, map_sum]
      exact Finset.sum_eq_zero (fun i _ => by rw [map_smul, heZ i, smul_zero])
    let linZ : (OGComplex k d).Z q := ⟨(OGProj k d).f q lin, LinearMap.mem_ker.mpr hlinZ⟩
    have hlinB : linZ ∈ (OGComplex k d).B q := by
      cases q with
      | zero =>
        apply (Submodule.mem_bot k).mpr
        apply Subtype.ext
        change (OGProj k d).f 0 lin = 0
        rw [og_mkQ_eq_zero_iff]
        intro s
        have hfn : lin.1 s = (fun α => finSum (fun i => a i * (e i).1 s α)) := funext (hlin_val s)
        rw [hfn]
        exact hB s
      | succ q =>
        obtain ⟨b, hbOP, hbRel⟩ := hB
        let bc : (OP5Complex k d).C q := ⟨b, show b ∈ OP5Sub k d q from hbOP⟩
        change ∃ bQ : (OGComplex k d).C q, (OGComplex k d).d q bQ = (OGProj k d).f (q + 1) lin
        refine ⟨(OGProj k d).f q bc, ?_⟩
        rw [← sub_eq_zero, (OGProj k d).comm, ← map_sub]
        rw [og_mkQ_eq_zero_iff]
        intro s
        have h1 := isOGRel_symm (hbRel s)
        rw [isOGRel_sub_zero] at h1
        have hfn : (((OP5Complex k d).d q bc - lin).1 s) =
            (fun α => cechDiff1 b s α - finSum (fun i => a i * (e i).1 s α)) := by
          funext α
          change cechDiff1 b s α - lin.1 s α = _
          rw [hlin_val]
        rwa [← hfn] at h1
    have hsum0 : (∑ i : Fin n, a i • B i) = 0 := by
      have h1 : (∑ i : Fin n, a i • B i) = Submodule.Quotient.mk (p := (OGComplex k d).B q) linZ := by
        have hmk : ∀ i, B i = Submodule.Quotient.mk (p := (OGComplex k d).B q)
            ⟨(OGProj k d).f q (e i), LinearMap.mem_ker.mpr (heZ i)⟩ := fun i => (heB i).symm
        simp_rw [hmk]
        rw [mkQ_sum_smul]
        congr 1; apply Subtype.ext
        rw [coe_sum_smul_Z]
        exact hlin_mk.symm
      rw [h1, Submodule.Quotient.mk_eq_zero]
      exact hlinB
    exact (Fintype.linearIndependent_iff.mp B.linearIndependent) a hsum0 j
  · intro z ⟨hzOP, hzCoc⟩
    let zc : (OP5Complex k d).C q := ⟨z, hzOP⟩
    have hzZ : (OGComplex k d).d q ((OGProj k d).f q zc) = 0 := by
      rw [(OGProj k d).comm]
      exact (og_mkQ_eq_zero_iff ((OP5Complex k d).d q zc)).mpr hzCoc
    let zZ : (OGComplex k d).Z q := ⟨(OGProj k d).f q zc, LinearMap.mem_ker.mpr hzZ⟩
    let x : (OGComplex k d).H q := Submodule.Quotient.mk (p := (OGComplex k d).B q) zZ
    let a : Fin n → k := fun i => B.repr x i
    refine ⟨a, ?_⟩
    let lin : (OP5Complex k d).C q := ∑ i : Fin n, a i • e i
    have hlin_val : ∀ s α, lin.1 s α = finSum (fun i => a i * (e i).1 s α) :=
      op5_sum_apply a e
    have hlin_mk : (OGProj k d).f q lin = ∑ i : Fin n, a i • (OGProj k d).f q (e i) := by
      simp only [lin, map_sum, map_smul]
    have hlinZ : (OGComplex k d).d q ((OGProj k d).f q lin) = 0 := by
      rw [hlin_mk, map_sum]
      exact Finset.sum_eq_zero (fun i _ => by rw [map_smul, heZ i, smul_zero])
    let linZ : (OGComplex k d).Z q := ⟨(OGProj k d).f q lin, LinearMap.mem_ker.mpr hlinZ⟩
    have heqH : x = Submodule.Quotient.mk (p := (OGComplex k d).B q) linZ := by
      have hrep := (B.sum_repr x).symm
      rw [hrep]
      have hmk : ∀ i, B i = Submodule.Quotient.mk (p := (OGComplex k d).B q)
          ⟨(OGProj k d).f q (e i), LinearMap.mem_ker.mpr (heZ i)⟩ := fun i => (heB i).symm
      simp_rw [hmk]
      rw [mkQ_sum_smul]
      congr 1; apply Subtype.ext
      rw [coe_sum_smul_Z]
      exact hlin_mk.symm
    have hdiffB : zZ - linZ ∈ (OGComplex k d).B q := (Submodule.Quotient.eq _).mp heqH
    cases q with
    | zero =>
      have h0 : (OGProj k d).f 0 (zc - lin) = 0 := by
        rw [map_sub]
        exact congrArg Subtype.val ((Submodule.mem_bot k).mp hdiffB)
      intro s
      have h1 := (og_mkQ_eq_zero_iff (zc - lin)).mp h0 s
      have hfn : (zc - lin).1 s = (fun α => z s α - finSum (fun i => a i * (e i).1 s α)) := by
        funext α
        change z s α - lin.1 s α = _
        rw [hlin_val]
      rwa [hfn] at h1
    | succ q =>
      change ∃ bQ : (OGComplex k d).C q, (OGComplex k d).d q bQ = _ at hdiffB
      obtain ⟨bQ, hbQ⟩ := hdiffB
      obtain ⟨b, rfl⟩ := og_mk_surj bQ
      refine ⟨b.1, b.2, fun s => ?_⟩
      have h0 : (OGProj k d).f (q + 1) ((zc - lin) - (OP5Complex k d).d q b) = 0 := by
        rw [map_sub, map_sub, ← (OGProj k d).comm]
        have h1 : (OGComplex k d).d q ((OGProj k d).f q b) =
            (OGProj k d).f (q + 1) zc - (OGProj k d).f (q + 1) lin := hbQ
        rw [h1, sub_self]
      have hrel := (og_mkQ_eq_zero_iff _).mp h0 s
      rw [isOGRel_sub_zero]
      have hfn : (((zc - lin) - (OP5Complex k d).d q b).1 s) =
          (fun α => (z s α - finSum (fun i => a i * (e i).1 s α)) - cechDiff1 b.1 s α) := by
        funext α
        change (z s α - lin.1 s α) - cechDiff1 b.1 s α = _
        rw [hlin_val]
      rwa [hfn] at hrel

lemma hasCohomDim4_of_sub {k : Type} [Field k] {d : Int} {q n : Nat}
    (hdim : HasDim k ((SubComplex k d).H q) n) :
    HasCohomDim4 k (IsSubCocycle k d q) (IsSubCoboundary k d q) n := by
  obtain ⟨hfin, hr⟩ := hdim
  let B := Module.finBasisOfFinrankEq k ((SubComplex k d).H q) hr
  have hlifts : ∀ j : Fin n, ∃ c : Fin 4 → (OP5Complex k d).C q,
      ∃ hker : (matM_OG k d).f q (piMkQ k d q c) = 0,
      ∃ hz : (SubComplex k d).d q ⟨piMkQ k d q c, LinearMap.mem_ker.mpr hker⟩ = 0,
        Submodule.Quotient.mk (p := (SubComplex k d).B q)
          ⟨⟨piMkQ k d q c, LinearMap.mem_ker.mpr hker⟩, LinearMap.mem_ker.mpr hz⟩ = B j := by
    intro j
    obtain ⟨⟨⟨x, hker⟩, hx⟩, hBx⟩ := Submodule.Quotient.mk_surjective _ (B j)
    obtain ⟨c, rfl⟩ := piMkQ_surj k d q x
    exact ⟨c, LinearMap.mem_ker.mp hker, LinearMap.mem_ker.mp hx, hBx⟩
  choose e heKer heZ heB using hlifts
  refine ⟨fun j s r => (e j r).1 s, ?_, ?_, ?_⟩
  · intro j
    refine ⟨fun s => ⟨fun r => (e j r).2 s, fun r => ?_⟩, fun s r => ?_⟩
    · have h1 := heKer j
      rw [matM_OG_mk] at h1
      exact (og_mkQ_eq_zero_iff _).mp (congrFun h1 r) s
    · have h1 : (OG4Complex k d).d q (piMkQ k d q (e j)) = 0 := congrArg Subtype.val (heZ j)
      have h2 := congrFun h1 r
      change (OGComplex k d).d q ((OGProj k d).f q (e j r)) = 0 at h2
      rw [(OGProj k d).comm] at h2
      exact (og_mkQ_eq_zero_iff ((OP5Complex k d).d q (e j r))).mp h2 s
  · intro a hB j
    let lin : Fin 4 → (OP5Complex k d).C q := fun r => ∑ i : Fin n, a i • e i r
    have hlin_val : ∀ s r α, (lin r).1 s α = finSum (fun i => a i * (e i r).1 s α) :=
      fun s r α => op5_sum_apply a (fun i => e i r) s α
    have hlin_mk : piMkQ k d q lin = ∑ i : Fin n, a i • piMkQ k d q (e i) := by
      funext r; simp [piMkQ, lin, map_sum, map_smul, Finset.sum_apply]
    have hlinKer : (matM_OG k d).f q (piMkQ k d q lin) = 0 := by
      rw [hlin_mk, map_sum]
      exact Finset.sum_eq_zero (fun i _ => by rw [map_smul, heKer i, smul_zero])
    have hlinZ : (SubComplex k d).d q ⟨piMkQ k d q lin, LinearMap.mem_ker.mpr hlinKer⟩ = 0 := by
      apply Subtype.ext
      change (OG4Complex k d).d q (piMkQ k d q lin) = 0
      rw [hlin_mk, map_sum]
      exact Finset.sum_eq_zero (fun i _ => by
        have hi0 : (OG4Complex k d).d q (piMkQ k d q (e i)) = 0 := congrArg Subtype.val (heZ i)
        rw [map_smul, hi0, smul_zero])
    let linZ : (SubComplex k d).Z q :=
      ⟨⟨piMkQ k d q lin, LinearMap.mem_ker.mpr hlinKer⟩, LinearMap.mem_ker.mpr hlinZ⟩
    have hlinB : linZ ∈ (SubComplex k d).B q := by
      cases q with
      | zero =>
        apply (Submodule.mem_bot k).mpr
        apply Subtype.ext; apply Subtype.ext; funext r
        change (OGProj k d).f 0 (lin r) = 0
        rw [og_mkQ_eq_zero_iff]
        intro s
        have hfn : (lin r).1 s = (fun α => finSum (fun i => a i * (e i r).1 s α)) := funext (hlin_val s r)
        rw [hfn]
        exact hB s r
      | succ q =>
        obtain ⟨b, hbSec, hbRel⟩ := hB
        let bc : Fin 4 → (OP5Complex k d).C q := fun r => ⟨fun s => b s r, fun s => (hbSec s).1 r⟩
        have hbKer : (matM_OG k d).f q (piMkQ k d q bc) = 0 := by
          rw [matM_OG_mk]; funext r
          exact (og_mkQ_eq_zero_iff _).mpr (fun s => (hbSec s).2 r)
        change ∃ bS : (SubComplex k d).C q, (SubComplex k d).d q bS = ⟨piMkQ k d (q + 1) lin, LinearMap.mem_ker.mpr hlinKer⟩
        refine ⟨⟨piMkQ k d q bc, LinearMap.mem_ker.mpr hbKer⟩, ?_⟩
        apply Subtype.ext; funext r
        rw [← sub_eq_zero]
        change (OGComplex k d).d q ((OGProj k d).f q (bc r)) - (OGProj k d).f (q + 1) (lin r) = 0
        rw [(OGProj k d).comm, ← map_sub, og_mkQ_eq_zero_iff]
        intro s
        have h1 := isOGRel_symm (hbRel s r)
        rw [isOGRel_sub_zero] at h1
        have hfn : (((OP5Complex k d).d q (bc r) - lin r).1 s) =
            (fun α => cechDiff4 b s r α - finSum (fun i => a i * (e i r).1 s α)) := by
          funext α
          change altSum (fun j => b (s.face j) r α) - (lin r).1 s α = _
          rw [hlin_val]
          rfl
        rwa [← hfn] at h1
    have hsum0 : (∑ i : Fin n, a i • B i) = 0 := by
      have h1 : (∑ i : Fin n, a i • B i) = Submodule.Quotient.mk (p := (SubComplex k d).B q) linZ := by
        have hmk : ∀ i, B i = Submodule.Quotient.mk (p := (SubComplex k d).B q)
            ⟨⟨piMkQ k d q (e i), LinearMap.mem_ker.mpr (heKer i)⟩, LinearMap.mem_ker.mpr (heZ i)⟩ :=
          fun i => (heB i).symm
        simp_rw [hmk]
        rw [mkQ_sum_smul]
        congr 1; apply Subtype.ext
        rw [coe_sum_smul_Z]
        apply Subtype.ext
        rw [coe_sum_smul_sub]
        exact hlin_mk.symm
      rw [h1, Submodule.Quotient.mk_eq_zero]
      exact hlinB
    exact (Fintype.linearIndependent_iff.mp B.linearIndependent) a hsum0 j
  · intro z ⟨hzSec, hzCoc⟩
    let zc : Fin 4 → (OP5Complex k d).C q := fun r => ⟨fun s => z s r, fun s => (hzSec s).1 r⟩
    have hzKer : (matM_OG k d).f q (piMkQ k d q zc) = 0 := by
      rw [matM_OG_mk]; funext r
      exact (og_mkQ_eq_zero_iff _).mpr (fun s => (hzSec s).2 r)
    have hzZ : (SubComplex k d).d q ⟨piMkQ k d q zc, LinearMap.mem_ker.mpr hzKer⟩ = 0 := by
      apply Subtype.ext; funext r
      change (OGComplex k d).d q ((OGProj k d).f q (zc r)) = 0
      rw [(OGProj k d).comm]
      exact (og_mkQ_eq_zero_iff ((OP5Complex k d).d q (zc r))).mpr (fun s => hzCoc s r)
    let zZ : (SubComplex k d).Z q :=
      ⟨⟨piMkQ k d q zc, LinearMap.mem_ker.mpr hzKer⟩, LinearMap.mem_ker.mpr hzZ⟩
    let x : (SubComplex k d).H q := Submodule.Quotient.mk (p := (SubComplex k d).B q) zZ
    let a : Fin n → k := fun i => B.repr x i
    refine ⟨a, ?_⟩
    let lin : Fin 4 → (OP5Complex k d).C q := fun r => ∑ i : Fin n, a i • e i r
    have hlin_val : ∀ s r α, (lin r).1 s α = finSum (fun i => a i * (e i r).1 s α) :=
      fun s r α => op5_sum_apply a (fun i => e i r) s α
    have hlin_mk : piMkQ k d q lin = ∑ i : Fin n, a i • piMkQ k d q (e i) := by
      funext r; simp [piMkQ, lin, map_sum, map_smul, Finset.sum_apply]
    have hlinKer : (matM_OG k d).f q (piMkQ k d q lin) = 0 := by
      rw [hlin_mk, map_sum]
      exact Finset.sum_eq_zero (fun i _ => by rw [map_smul, heKer i, smul_zero])
    have hlinZ : (SubComplex k d).d q ⟨piMkQ k d q lin, LinearMap.mem_ker.mpr hlinKer⟩ = 0 := by
      apply Subtype.ext; change (OG4Complex k d).d q (piMkQ k d q lin) = 0
      rw [hlin_mk, map_sum]
      exact Finset.sum_eq_zero (fun i _ => by
        have hi0 : (OG4Complex k d).d q (piMkQ k d q (e i)) = 0 := congrArg Subtype.val (heZ i)
        rw [map_smul, hi0, smul_zero])
    let linZ : (SubComplex k d).Z q :=
      ⟨⟨piMkQ k d q lin, LinearMap.mem_ker.mpr hlinKer⟩, LinearMap.mem_ker.mpr hlinZ⟩
    have heqH : x = Submodule.Quotient.mk (p := (SubComplex k d).B q) linZ := by
      have hrep := (B.sum_repr x).symm
      rw [hrep]
      have hmk : ∀ i, B i = Submodule.Quotient.mk (p := (SubComplex k d).B q)
          ⟨⟨piMkQ k d q (e i), LinearMap.mem_ker.mpr (heKer i)⟩, LinearMap.mem_ker.mpr (heZ i)⟩ :=
        fun i => (heB i).symm
      simp_rw [hmk]
      rw [mkQ_sum_smul]
      congr 1; apply Subtype.ext
      rw [coe_sum_smul_Z]
      apply Subtype.ext
      rw [coe_sum_smul_sub]
      exact hlin_mk.symm
    have hdiffB : zZ - linZ ∈ (SubComplex k d).B q := (Submodule.Quotient.eq _).mp heqH
    cases q with
    | zero =>
      have h0 : piMkQ k d 0 (zc - lin) = 0 := by
        rw [map_sub]
        exact congrArg (fun u => u.1.1) ((Submodule.mem_bot k).mp hdiffB)
      intro s r
      have h1 := (og_mkQ_eq_zero_iff (zc r - lin r)).mp (congrFun h0 r) s
      have hfn : (zc r - lin r).1 s = (fun α => z s r α - finSum (fun j => a j * (e j r).1 s α)) := by
        funext α
        change z s r α - (lin r).1 s α = _
        rw [hlin_val]
      rwa [hfn] at h1
    | succ q =>
      change ∃ bS : (SubComplex k d).C q, (SubComplex k d).d q bS = _ at hdiffB
      obtain ⟨⟨bQ, hbQker⟩, hbQ⟩ := hdiffB
      obtain ⟨b, rfl⟩ := piMkQ_surj k d q bQ
      refine ⟨fun s r => (b r).1 s, fun s => ⟨fun r => (b r).2 s, fun r => ?_⟩, fun s r => ?_⟩
      · rw [LinearMap.mem_ker, matM_OG_mk] at hbQker
        exact (og_mkQ_eq_zero_iff _).mp (congrFun hbQker r) s
      · have h0 : (OGProj k d).f (q + 1) ((zc r - lin r) - (OP5Complex k d).d q (b r)) = 0 := by
          rw [map_sub, map_sub, ← (OGProj k d).comm]
          have h1 : (OGComplex k d).d q ((OGProj k d).f q (b r)) =
              (OGProj k d).f (q + 1) (zc r) - (OGProj k d).f (q + 1) (lin r) :=
            congrFun (congrArg Subtype.val hbQ) r
          rw [h1, sub_self]
        have hrel := (og_mkQ_eq_zero_iff _).mp h0 s
        rw [isOGRel_sub_zero]
        have hfn : (((zc r - lin r) - (OP5Complex k d).d q (b r)).1 s) =
            (fun α => (z s r α - finSum (fun j => a j * (e j r).1 s α)) -
              cechDiff4 (fun s r => (b r).1 s) s r α) := by
          funext α
          change (z s r α - (lin r).1 s α) - altSum (fun j => (b r).1 (s.face j) α) = _
          rw [hlin_val]
          rfl
        rwa [hfn] at hrel

lemma hasCohomDim4_of_quot {k : Type} [Field k] {d : Int} {q n : Nat}
    (hdim : HasDim k ((QuotComplex k d).H q) n) :
    HasCohomDim4 k (IsQuotCocycle k d q) (IsQuotCoboundary k d q) n := by
  obtain ⟨hfin, hr⟩ := hdim
  let B := Module.finBasisOfFinrankEq k ((QuotComplex k d).H q) hr
  have hlifts : ∀ j : Fin n, ∃ c : Fin 4 → (OP5Complex k (d + 1)).C q,
      ∃ hker : (matMtilde_OG k (d + 1)).f q (piMkQ k (d + 1) q c) = 0,
      ∃ hz : (QuotComplex k d).d q ⟨piMkQ k (d + 1) q c, LinearMap.mem_ker.mpr hker⟩ = 0,
        Submodule.Quotient.mk (p := (QuotComplex k d).B q)
          ⟨⟨piMkQ k (d + 1) q c, LinearMap.mem_ker.mpr hker⟩, LinearMap.mem_ker.mpr hz⟩ = B j := by
    intro j
    obtain ⟨⟨⟨x, hker⟩, hx⟩, hBx⟩ := Submodule.Quotient.mk_surjective _ (B j)
    obtain ⟨c, rfl⟩ := piMkQ_surj k (d + 1) q x
    exact ⟨c, LinearMap.mem_ker.mp hker, LinearMap.mem_ker.mp hx, hBx⟩
  choose e heKer heZ heB using hlifts
  refine ⟨fun j s r => (e j r).1 s, ?_, ?_, ?_⟩
  · intro j
    refine ⟨fun s => ⟨fun r => (e j r).2 s, fun r => ?_⟩, fun s r => ?_⟩
    · have h1 := heKer j
      rw [matMtilde_OG_mk] at h1
      have hd : d + 1 + 1 = d + 2 := by omega
      have h2 : IsOGRel k (d + 1 + 1) s (matMtilde (fun i => (e j i).1 s) r) (fun _ => 0) :=
        (og_mkQ_eq_zero_iff _).mp (congrFun h1 r) s
      rwa [hd] at h2
    · have h1 : (OG4Complex k (d + 1)).d q (piMkQ k (d + 1) q (e j)) = 0 := congrArg Subtype.val (heZ j)
      have h2 := congrFun h1 r
      change (OGComplex k (d + 1)).d q ((OGProj k (d + 1)).f q (e j r)) = 0 at h2
      rw [(OGProj k (d + 1)).comm] at h2
      exact (og_mkQ_eq_zero_iff ((OP5Complex k (d + 1)).d q (e j r))).mp h2 s
  · intro a hB j
    let lin : Fin 4 → (OP5Complex k (d + 1)).C q := fun r => ∑ i : Fin n, a i • e i r
    have hlin_val : ∀ s r α, (lin r).1 s α = finSum (fun i => a i * (e i r).1 s α) :=
      fun s r α => op5_sum_apply a (fun i => e i r) s α
    have hlin_mk : piMkQ k (d + 1) q lin = ∑ i : Fin n, a i • piMkQ k (d + 1) q (e i) := by
      funext r; simp [piMkQ, lin, map_sum, map_smul, Finset.sum_apply]
    have hlinKer : (matMtilde_OG k (d + 1)).f q (piMkQ k (d + 1) q lin) = 0 := by
      rw [hlin_mk, map_sum]
      exact Finset.sum_eq_zero (fun i _ => by rw [map_smul, heKer i, smul_zero])
    have hlinZ : (QuotComplex k d).d q ⟨piMkQ k (d + 1) q lin, LinearMap.mem_ker.mpr hlinKer⟩ = 0 := by
      apply Subtype.ext; change (OG4Complex k (d + 1)).d q (piMkQ k (d + 1) q lin) = 0
      rw [hlin_mk, map_sum]
      exact Finset.sum_eq_zero (fun i _ => by
        have hi0 : (OG4Complex k (d + 1)).d q (piMkQ k (d + 1) q (e i)) = 0 := congrArg Subtype.val (heZ i)
        rw [map_smul, hi0, smul_zero])
    let linZ : (QuotComplex k d).Z q :=
      ⟨⟨piMkQ k (d + 1) q lin, LinearMap.mem_ker.mpr hlinKer⟩, LinearMap.mem_ker.mpr hlinZ⟩
    have hlinB : linZ ∈ (QuotComplex k d).B q := by
      cases q with
      | zero =>
        apply (Submodule.mem_bot k).mpr
        apply Subtype.ext; apply Subtype.ext; funext r
        change (OGProj k (d + 1)).f 0 (lin r) = 0
        rw [og_mkQ_eq_zero_iff]
        intro s
        have hfn : (lin r).1 s = (fun α => finSum (fun i => a i * (e i r).1 s α)) := funext (hlin_val s r)
        rw [hfn]
        exact hB s r
      | succ q =>
        obtain ⟨b, hbSec, hbRel⟩ := hB
        let bc : Fin 4 → (OP5Complex k (d + 1)).C q := fun r => ⟨fun s => b s r, fun s => (hbSec s).1 r⟩
        have hbKer : (matMtilde_OG k (d + 1)).f q (piMkQ k (d + 1) q bc) = 0 := by
          rw [matMtilde_OG_mk]; funext r
          have hd : d + 1 + 1 = d + 2 := by omega
          refine (og_mkQ_eq_zero_iff _).mpr (fun s => ?_)
          change IsOGRel k (d + 1 + 1) s (matMtilde (fun j => b s j) r) (fun _ => 0)
          rw [hd]
          exact (hbSec s).2 r
        change ∃ bQ : (QuotComplex k d).C q, (QuotComplex k d).d q bQ = ⟨piMkQ k (d + 1) (q + 1) lin, LinearMap.mem_ker.mpr hlinKer⟩
        refine ⟨⟨piMkQ k (d + 1) q bc, LinearMap.mem_ker.mpr hbKer⟩, ?_⟩
        apply Subtype.ext; funext r
        rw [← sub_eq_zero]
        change (OGComplex k (d + 1)).d q ((OGProj k (d + 1)).f q (bc r)) - (OGProj k (d + 1)).f (q + 1) (lin r) = 0
        rw [(OGProj k (d + 1)).comm, ← map_sub, og_mkQ_eq_zero_iff]
        intro s
        have h1 := isOGRel_symm (hbRel s r)
        rw [isOGRel_sub_zero] at h1
        have hfn : (((OP5Complex k (d + 1)).d q (bc r) - lin r).1 s) =
            (fun α => cechDiff4 b s r α - finSum (fun i => a i * (e i r).1 s α)) := by
          funext α
          change altSum (fun j => b (s.face j) r α) - (lin r).1 s α = _
          rw [hlin_val]
          rfl
        rwa [← hfn] at h1
    have hsum0 : (∑ i : Fin n, a i • B i) = 0 := by
      have h1 : (∑ i : Fin n, a i • B i) = Submodule.Quotient.mk (p := (QuotComplex k d).B q) linZ := by
        have hmk : ∀ i, B i = Submodule.Quotient.mk (p := (QuotComplex k d).B q)
            ⟨⟨piMkQ k (d + 1) q (e i), LinearMap.mem_ker.mpr (heKer i)⟩, LinearMap.mem_ker.mpr (heZ i)⟩ :=
          fun i => (heB i).symm
        simp_rw [hmk]
        rw [mkQ_sum_smul]
        congr 1; apply Subtype.ext
        rw [coe_sum_smul_Z]
        apply Subtype.ext
        rw [coe_sum_smul_quot]
        exact hlin_mk.symm
      rw [h1, Submodule.Quotient.mk_eq_zero]
      exact hlinB
    exact (Fintype.linearIndependent_iff.mp B.linearIndependent) a hsum0 j
  · intro z ⟨hzSec, hzCoc⟩
    let zc : Fin 4 → (OP5Complex k (d + 1)).C q := fun r => ⟨fun s => z s r, fun s => (hzSec s).1 r⟩
    have hzKer : (matMtilde_OG k (d + 1)).f q (piMkQ k (d + 1) q zc) = 0 := by
      rw [matMtilde_OG_mk]; funext r
      have hd : d + 1 + 1 = d + 2 := by omega
      refine (og_mkQ_eq_zero_iff _).mpr (fun s => ?_)
      change IsOGRel k (d + 1 + 1) s (matMtilde (fun j => z s j) r) (fun _ => 0)
      rw [hd]
      exact (hzSec s).2 r
    have hzZ : (QuotComplex k d).d q ⟨piMkQ k (d + 1) q zc, LinearMap.mem_ker.mpr hzKer⟩ = 0 := by
      apply Subtype.ext; funext r
      change (OGComplex k (d + 1)).d q ((OGProj k (d + 1)).f q (zc r)) = 0
      rw [(OGProj k (d + 1)).comm]
      exact (og_mkQ_eq_zero_iff ((OP5Complex k (d + 1)).d q (zc r))).mpr (fun s => hzCoc s r)
    let zZ : (QuotComplex k d).Z q :=
      ⟨⟨piMkQ k (d + 1) q zc, LinearMap.mem_ker.mpr hzKer⟩, LinearMap.mem_ker.mpr hzZ⟩
    let x : (QuotComplex k d).H q := Submodule.Quotient.mk (p := (QuotComplex k d).B q) zZ
    let a : Fin n → k := fun i => B.repr x i
    refine ⟨a, ?_⟩
    let lin : Fin 4 → (OP5Complex k (d + 1)).C q := fun r => ∑ i : Fin n, a i • e i r
    have hlin_val : ∀ s r α, (lin r).1 s α = finSum (fun i => a i * (e i r).1 s α) :=
      fun s r α => op5_sum_apply a (fun i => e i r) s α
    have hlin_mk : piMkQ k (d + 1) q lin = ∑ i : Fin n, a i • piMkQ k (d + 1) q (e i) := by
      funext r; simp [piMkQ, lin, map_sum, map_smul, Finset.sum_apply]
    have hlinKer : (matMtilde_OG k (d + 1)).f q (piMkQ k (d + 1) q lin) = 0 := by
      rw [hlin_mk, map_sum]
      exact Finset.sum_eq_zero (fun i _ => by rw [map_smul, heKer i, smul_zero])
    have hlinZ : (QuotComplex k d).d q ⟨piMkQ k (d + 1) q lin, LinearMap.mem_ker.mpr hlinKer⟩ = 0 := by
      apply Subtype.ext; change (OG4Complex k (d + 1)).d q (piMkQ k (d + 1) q lin) = 0
      rw [hlin_mk, map_sum]
      exact Finset.sum_eq_zero (fun i _ => by
        have hi0 : (OG4Complex k (d + 1)).d q (piMkQ k (d + 1) q (e i)) = 0 := congrArg Subtype.val (heZ i)
        rw [map_smul, hi0, smul_zero])
    let linZ : (QuotComplex k d).Z q :=
      ⟨⟨piMkQ k (d + 1) q lin, LinearMap.mem_ker.mpr hlinKer⟩, LinearMap.mem_ker.mpr hlinZ⟩
    have heqH : x = Submodule.Quotient.mk (p := (QuotComplex k d).B q) linZ := by
      have hrep := (B.sum_repr x).symm
      rw [hrep]
      have hmk : ∀ i, B i = Submodule.Quotient.mk (p := (QuotComplex k d).B q)
          ⟨⟨piMkQ k (d + 1) q (e i), LinearMap.mem_ker.mpr (heKer i)⟩, LinearMap.mem_ker.mpr (heZ i)⟩ :=
        fun i => (heB i).symm
      simp_rw [hmk]
      rw [mkQ_sum_smul]
      congr 1; apply Subtype.ext
      rw [coe_sum_smul_Z]
      apply Subtype.ext
      rw [coe_sum_smul_quot]
      exact hlin_mk.symm
    have hdiffB : zZ - linZ ∈ (QuotComplex k d).B q := (Submodule.Quotient.eq _).mp heqH
    cases q with
    | zero =>
      have h0 : piMkQ k (d + 1) 0 (zc - lin) = 0 := by
        rw [map_sub]
        exact congrArg (fun u => u.1.1) ((Submodule.mem_bot k).mp hdiffB)
      intro s r
      have h1 := (og_mkQ_eq_zero_iff (zc r - lin r)).mp (congrFun h0 r) s
      have hfn : (zc r - lin r).1 s = (fun α => z s r α - finSum (fun j => a j * (e j r).1 s α)) := by
        funext α
        change z s r α - (lin r).1 s α = _
        rw [hlin_val]
      rwa [hfn] at h1
    | succ q =>
      change ∃ bQ : (QuotComplex k d).C q, (QuotComplex k d).d q bQ = _ at hdiffB
      obtain ⟨⟨bQ, hbQker⟩, hbQ⟩ := hdiffB
      obtain ⟨b, rfl⟩ := piMkQ_surj k (d + 1) q bQ
      refine ⟨fun s r => (b r).1 s, fun s => ⟨fun r => (b r).2 s, fun r => ?_⟩, fun s r => ?_⟩
      · rw [LinearMap.mem_ker, matMtilde_OG_mk] at hbQker
        have hd : d + 1 + 1 = d + 2 := by omega
        have h2 : IsOGRel k (d + 1 + 1) s (matMtilde (fun j => (b j).1 s) r) (fun _ => 0) :=
          (og_mkQ_eq_zero_iff _).mp (congrFun hbQker r) s
        rwa [hd] at h2
      · have h0 : (OGProj k (d + 1)).f (q + 1) ((zc r - lin r) - (OP5Complex k (d + 1)).d q (b r)) = 0 := by
          rw [map_sub, map_sub, ← (OGProj k (d + 1)).comm]
          have h1 : (OGComplex k (d + 1)).d q ((OGProj k (d + 1)).f q (b r)) =
              (OGProj k (d + 1)).f (q + 1) (zc r) - (OGProj k (d + 1)).f (q + 1) (lin r) :=
            congrFun (congrArg Subtype.val hbQ) r
          rw [h1, sub_self]
        have hrel := (og_mkQ_eq_zero_iff _).mp h0 s
        rw [isOGRel_sub_zero]
        have hfn : (((zc r - lin r) - (OP5Complex k (d + 1)).d q (b r)).1 s) =
            (fun α => (z s r α - finSum (fun j => a j * (e j r).1 s α)) -
              cechDiff4 (fun s r => (b r).1 s) s r α) := by
          funext α
          change (z s r α - (lin r).1 s α) - altSum (fun j => (b r).1 (s.face j) α) = _
          rw [hlin_val]
          rfl
        rwa [hfn] at hrel

end OMA.P_mo_381668

theorem OMA.solution : type_of% @OMA.S_mo_381668.main := by
  intro k _ _ i d
  exact ⟨OMA.P_mo_381668.hasCohomDim1_of_og (OMA.P_mo_381668.og_cohom_dim k i d),
         OMA.P_mo_381668.hasCohomDim4_of_sub (OMA.P_mo_381668.sub_cohom_dim k i d),
         OMA.P_mo_381668.hasCohomDim4_of_quot (OMA.P_mo_381668.quot_cohom_dim k i d)⟩
