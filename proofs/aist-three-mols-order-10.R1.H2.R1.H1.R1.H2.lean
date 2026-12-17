import OMAReductions.R_aist_three_mols_order_10_R1_H2_R1_H1_R1
import Mathlib

/-!
# Design-to-coloring bridge for `OA(100, 5, 10, 2)`

Columns `0` and `1` of the array index the cells `(row, column)`.
Columns `2`, `3`, `4` then give three pairwise orthogonal Latin squares `A`, `B`, `T`.
The third square `T` is a proper `10`-colouring of the conflict graph of `(A, B)`.
The cells with `T`-symbol `8` or `9` form the remainder `D` (two cells in each row).
-/

namespace OMA.P_aist_three_mols_order_10_R1_H2_R1_H1_R1_H2

open OMA.S_aist_three_mols_order_10 SimpleGraph

section

variable (C : Fin 100 → Fin 5 → Fin 10)
  (h : ∀ i j : Fin 5, i ≠ j → Function.Bijective (fun u : Fin 100 => (C u i, C u j)))

/-- The codeword whose first two coordinates are the cell `p`. -/
noncomputable def cell (p : Fin 10 × Fin 10) : Fin 100 :=
  Classical.choose ((h 0 1 (by decide)).2 p)

lemma cell_spec (p : Fin 10 × Fin 10) : (C (cell C h p) 0, C (cell C h p) 1) = p :=
  Classical.choose_spec ((h 0 1 (by decide)).2 p)

lemma cell_inj : Function.Injective (cell C h) := fun p q hpq =>
  (cell_spec C h p).symm.trans
    ((congrArg (fun u : Fin 100 => (C u 0, C u 1)) hpq).trans (cell_spec C h q))

/-- Coordinate `k` of the codeword of the cell `p`. -/
noncomputable def L (k : Fin 5) (p : Fin 10 × Fin 10) : Fin 10 := C (cell C h p) k

lemma L_zero (p : Fin 10 × Fin 10) : L C h 0 p = p.1 := congrArg Prod.fst (cell_spec C h p)

lemma L_one (p : Fin 10 × Fin 10) : L C h 1 p = p.2 := congrArg Prod.snd (cell_spec C h p)

lemma L_inj {i j : Fin 5} (hij : i ≠ j) {p q : Fin 10 × Fin 10}
    (h1 : L C h i p = L C h i q) (h2 : L C h j p = L C h j q) : p = q := by
  apply cell_inj C h
  apply (h i j hij).1
  exact Prod.ext h1 h2

lemma row_bij {k : Fin 5} (hk : (0 : Fin 5) ≠ k) (r : Fin 10) :
    Function.Bijective (fun c : Fin 10 => L C h k (r, c)) := by
  apply Finite.injective_iff_bijective.mp
  intro c c' hc
  have hp : ((r, c) : Fin 10 × Fin 10) = (r, c') :=
    L_inj C h hk ((L_zero C h (r, c)).trans (L_zero C h (r, c')).symm) hc
  exact congrArg Prod.snd hp

lemma col_bij {k : Fin 5} (hk : (1 : Fin 5) ≠ k) (c : Fin 10) :
    Function.Bijective (fun r : Fin 10 => L C h k (r, c)) := by
  apply Finite.injective_iff_bijective.mp
  intro r r' hr
  have hp : ((r, c) : Fin 10 × Fin 10) = (r', c) :=
    L_inj C h hk ((L_one C h (r, c)).trans (L_one C h (r', c)).symm) hr
  exact congrArg Prod.fst hp

/-- The first Latin square. -/
noncomputable def A : Fin 10 → Fin 10 → Fin 10 := fun r c => L C h 2 (r, c)

/-- The second Latin square. -/
noncomputable def B : Fin 10 → Fin 10 → Fin 10 := fun r c => L C h 3 (r, c)

lemma latin_A : IsLatin (A C h) :=
  And.intro (fun r => row_bij C h (k := 2) (by decide) r)
    (fun c => col_bij C h (k := 2) (by decide) c)

lemma latin_B : IsLatin (B C h) :=
  And.intro (fun r => row_bij C h (k := 3) (by decide) r)
    (fun c => col_bij C h (k := 3) (by decide) c)

lemma orth_AB : Orthogonal (A C h) (B C h) := by
  unfold Orthogonal
  apply Finite.injective_iff_bijective.mp
  intro p q hpq
  have h1 : L C h 2 p = L C h 2 q := congrArg Prod.fst hpq
  have h2 : L C h 3 p = L C h 3 q := congrArg Prod.snd hpq
  exact L_inj C h (i := 2) (j := 3) (by decide) h1 h2

/-- The conflict graph of the pair `(A, B)`. -/
noncomputable def G : SimpleGraph (Fin 10 × Fin 10) :=
  SimpleGraph.fromRel fun x y : Fin 10 × Fin 10 =>
    x.1 = y.1 ∨ x.2 = y.2 ∨ A C h x.1 x.2 = A C h y.1 y.2 ∨ B C h x.1 x.2 = B C h y.1 y.2

lemma G_adj (x y : Fin 10 × Fin 10) :
    (G C h).Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2 ∨
      A C h x.1 x.2 = A C h y.1 y.2 ∨ B C h x.1 x.2 = B C h y.1 y.2) := by
  unfold G
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h1 | h1⟩
    · exact ⟨hne, h1⟩
    · exact ⟨hne, h1.imp Eq.symm (Or.imp Eq.symm (Or.imp Eq.symm Eq.symm))⟩
  · rintro ⟨hne, h1⟩
    exact ⟨hne, Or.inl h1⟩

lemma T_ne {x y : Fin 10 × Fin 10} (hadj : (G C h).Adj x y) : L C h 4 x ≠ L C h 4 y := by
  intro heq
  obtain ⟨hne, h1 | h1 | h1 | h1⟩ := (G_adj C h x y).mp hadj
  · exact hne (L_inj C h (i := 0) (j := 4) (by decide)
      ((L_zero C h x).trans (h1.trans (L_zero C h y).symm)) heq)
  · exact hne (L_inj C h (i := 1) (j := 4) (by decide)
      ((L_one C h x).trans (h1.trans (L_one C h y).symm)) heq)
  · have h2 : L C h 2 x = L C h 2 y := h1
    exact hne (L_inj C h (i := 2) (j := 4) (by decide) h2 heq)
  · have h3 : L C h 3 x = L C h 3 y := h1
    exact hne (L_inj C h (i := 3) (j := 4) (by decide) h3 heq)

/-- The remainder: the cells whose third symbol is `8` or `9`. -/
def D : Set (Fin 10 × Fin 10) := {p | 8 ≤ (L C h 4 p).val}

lemma D_row (r : Fin 10) :
    ∃ a b : Fin 10, a ≠ b ∧ ∀ c, (r, c) ∈ D C h ↔ c = a ∨ c = b := by
  have hb := row_bij C h (k := 4) (by decide) r
  obtain ⟨a, ha⟩ := hb.2 8
  obtain ⟨b, hb9⟩ := hb.2 9
  have ha' : L C h 4 (r, a) = 8 := ha
  have hb' : L C h 4 (r, b) = 9 := hb9
  refine ⟨a, b, ?_, ?_⟩
  · intro hab
    rw [hab, hb'] at ha'
    exact absurd ha' (by decide)
  · intro c
    show 8 ≤ (L C h 4 (r, c)).val ↔ c = a ∨ c = b
    constructor
    · intro hc
      have hlt : (L C h 4 (r, c)).val < 10 := (L C h 4 (r, c)).isLt
      rcases Nat.lt_or_ge (L C h 4 (r, c)).val 9 with h9 | h9
      · left
        have h8 : L C h 4 (r, c) = 8 := by
          apply Fin.ext
          show (L C h 4 (r, c)).val = 8
          omega
        exact hb.1 (h8.trans ha'.symm)
      · right
        have h9' : L C h 4 (r, c) = 9 := by
          apply Fin.ext
          show (L C h 4 (r, c)).val = 9
          omega
        exact hb.1 (h9'.trans hb'.symm)
    · intro hc
      rcases hc with hc | hc
      · rw [hc, ha']
        decide
      · rw [hc, hb']
        decide

/-- The third square as a `10`-colouring of the conflict graph. -/
noncomputable def F : (G C h).Coloring (Fin 10) :=
  SimpleGraph.Coloring.mk (fun p => L C h 4 p) (fun hadj => T_ne C h hadj)

/-- The third square as an `8`-colouring away from the remainder. -/
noncomputable def f : ((G C h).induce (D C h)ᶜ).Coloring (Fin 8) :=
  SimpleGraph.Coloring.mk
    (fun v => ⟨(L C h 4 v.1).val,
      Nat.lt_of_not_le (show ¬ 8 ≤ (L C h 4 v.1).val from v.2)⟩)
    (fun {v w} hadj heq =>
      T_ne C h (show (G C h).Adj v.1 w.1 from hadj)
        (Fin.ext (by
          have h8 := congrArg Fin.val heq
          exact h8)))

lemma F_eq (v : ((D C h)ᶜ : Set (Fin 10 × Fin 10))) :
    F C h v.1 = Fin.castAdd 2 (f C h v) :=
  Fin.ext rfl

lemma F_ge (v : D C h) : 8 ≤ (F C h v.1).val := v.2

end

end OMA.P_aist_three_mols_order_10_R1_H2_R1_H1_R1_H2

open OMA.P_aist_three_mols_order_10_R1_H2_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_aist_three_mols_order_10_R1_H2_R1_H1_R1.H2 := by
  intro C h
  exact ⟨A C h, B C h, G C h, D C h, latin_A C h, latin_B C h, orth_AB C h, G_adj C h,
    D_row C h, f C h, F C h, F_eq C h, F_ge C h⟩
