import OMAStatements.S_mo_331595
import Mathlib

open OMA.S_mo_331595

namespace OMA.P_mo_331595

theorem quad_support {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (S : Finset (Fin (2 * m))) (h : S.card ≠ 2) : quadForm A S = 0 := by
  unfold quadForm
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  apply if_neg
  rintro ⟨hij, rfl⟩
  exact h (Finset.card_pair (ne_of_lt hij))

theorem pow_support {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (k : ℕ) (U : Finset (Fin (2 * m))) (h : U.card ≠ 2 * k) :
    grassmannPow (quadForm A) k U = 0 := by
  induction k generalizing U with
  | zero =>
    have hn : U ≠ ∅ := by rintro rfl; exact h (by simp)
    simp [grassmannPow, grassmannOne, hn]
  | succ k ih =>
    simp only [grassmannPow, wedge]
    apply Finset.sum_eq_zero
    intro S _
    apply Finset.sum_eq_zero
    intro T _
    split_ifs with hd
    · by_cases hs : S.card = 2
      · have ht : T.card ≠ 2 * k := by
          intro ht
          apply h
          rw [← hd.2, Finset.card_union_of_disjoint hd.1, hs, ht]
          omega
        rw [ih T ht, mul_zero]
      · rw [quad_support A S hs, mul_zero, zero_mul]
    · rfl

theorem top_exp {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    berezin (grassmannExp (quadForm A)) =
      (1 / (Nat.factorial m : ℝ)) * berezin (grassmannPow (quadForm A) m) := by
  unfold berezin grassmannExp
  refine Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega)) ?_
  intro k _ hk
  rw [pow_support A k _ (by simp; omega), mul_zero]

theorem wedge_one {n : ℕ} (f : Grassmann n) (U : Finset (Fin n)) :
    wedge f (grassmannOne n) U = f U := by
  unfold wedge
  calc
    _ = ∑ S : Finset (Fin n), if S = U then f S else 0 := by
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _) (by
        intro T _ hT
        simp [grassmannOne, hT])]
      simp [signST, grassmannOne]
    _ = f U := by simp

theorem quad_pow_one {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (U : Finset (Fin (2 * m))) : grassmannPow (quadForm A) 1 U = quadForm A U :=
  wedge_one _ _

theorem skew_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : A.transpose = -A)
    (i j : Fin n) : A j i = -A i j :=
  congrFun (congrFun h i) j

theorem skew_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : A.transpose = -A)
    (i : Fin n) : A i i = 0 := by linarith [skew_entry A h i i]

theorem quad_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    quadForm (m := 1) A Finset.univ = A 0 1 := by
  simp only [quadForm, Fin.sum_univ_succ, Fin.sum_univ_zero, Finset.sum_empty]
  change 0 + (A 0 1 + 0) + (0 + (0 + 0) + 0) = _
  ring

theorem pairs4 :
    (Finset.univ.filter (fun S : Finset (Fin 4) => S.card = 2)) =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem wedge_four (A : Matrix (Fin 4) (Fin 4) ℝ) :
    wedge (quadForm (m := 2) A) (quadForm (m := 2) A) Finset.univ =
      2 * (A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2) := by
  let B := Finset.univ.filter (fun S : Finset (Fin 4) => S.card = 2)
  let q := quadForm (m := 2) A
  let f := fun S T : Finset (Fin 4) =>
    if Disjoint S T ∧ S ∪ T = Finset.univ then signST S T * q S * q T else 0
  have hz (S : Finset (Fin 4)) (h : S ∉ B) : q S = 0 :=
    quad_support (m := 2) A S (by simpa [B] using h)
  have hb : B ⊆ (Finset.univ : Finset (Finset (Fin 4))) := Finset.subset_univ _
  calc
    _ = ∑ S ∈ B, ∑ T ∈ B, f S T := by
      change (∑ S, ∑ T, f S T) = _
      symm
      calc
        _ = ∑ S ∈ B, ∑ T, f S T := by
          apply Finset.sum_congr rfl
          intro S _
          apply Finset.sum_subset hb
          intro T _ ht
          simp [f, hz T ht]
        _ = _ := by
          apply Finset.sum_subset hb
          intro S _ hs
          apply Finset.sum_eq_zero
          intro T _
          simp [f, hz S hs]
    _ = _ := by
      simp (disch := decide) only [B, pairs4, Finset.sum_insert, Finset.sum_singleton,
        f, if_pos, if_neg, zero_add, add_zero]
      simp (disch := decide) only [q, quadForm, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Finset.sum_empty, if_pos, if_neg, zero_add, add_zero]
      change ((-1 : ℝ) ^ 0 * A 0 1 * A 2 3 + ((-1 : ℝ) ^ 1 * A 0 2 * A 1 3 +
        ((-1 : ℝ) ^ 2 * A 0 3 * A 1 2 + ((-1 : ℝ) ^ 2 * A 1 2 * A 0 3 +
        ((-1 : ℝ) ^ 3 * A 1 3 * A 0 2 + (-1 : ℝ) ^ 4 * A 2 3 * A 0 1))))) = _
      ring

theorem det_four (A : Matrix (Fin 4) (Fin 4) ℝ) (h : A.transpose = -A) :
    (A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2) ^ 2 = A.det := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Finset.sum_empty, Matrix.det_fin_three,
    Matrix.submatrix_apply]
  change _ = (-1 : ℝ)^0 * A 0 0 *
      (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3
        + A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1)
    + ((-1 : ℝ)^1 * A 0 1 *
      (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3
        + A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0)
    + ((-1 : ℝ)^2 * A 0 2 *
      (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3
        + A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0)
    + ((-1 : ℝ)^3 * A 0 3 *
      (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2
        + A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) + 0)))
  simp only [skew_diag A h, skew_entry A h 0 1, skew_entry A h 0 2, skew_entry A h 0 3,
    skew_entry A h 1 2, skew_entry A h 1 3, skew_entry A h 2 3]
  ring

end OMA.P_mo_331595

open OMA.P_mo_331595

theorem OMA.solution : type_of% @OMA.S_mo_331595.main := by
  refine ⟨?_, fun _ => top_exp, ?_, ?_, ?_⟩
  · intro m A
    funext U
    exact pow_support A _ U (by
      have h := Finset.card_le_card (Finset.subset_univ U)
      simp at h
      omega)
  · intro n i f
    simp [berezin, oddDeriv]
  · intro A h
    have he : berezin (grassmannExp (quadForm (m := 1) A)) = A 0 1 := by
      rw [top_exp]
      simp [berezin, quad_pow_one]
      exact quad_two A
    refine ⟨he, ?_⟩
    rw [he, Matrix.det_fin_two, skew_diag A h, skew_entry A h 0 1]
    ring
  · intro A h
    have he : berezin (grassmannExp (quadForm (m := 2) A)) =
        A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 := by
      rw [top_exp]
      change _ * wedge (quadForm (m := 2) A) (grassmannPow (quadForm (m := 2) A) 1)
        Finset.univ = _
      rw [show grassmannPow (quadForm (m := 2) A) 1 = quadForm (m := 2) A from
        funext (quad_pow_one A), wedge_four]
      norm_num [Nat.factorial] <;> ring
    exact ⟨he, he ▸ det_four A h⟩
