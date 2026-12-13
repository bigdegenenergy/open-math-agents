import OMAStatements.S_mo_296890
import Mathlib.Tactic

open OMA.S_mo_296890
namespace OMA.P_mo_296890

lemma det4 {F : Type*} [CommRing F] (A : Matrix (Fin 4) (Fin 4) F) :
    A.det =
        A 0 0 *
        (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2
         - A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1
         + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1)
      - A 0 1 *
        (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2
         - A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0
         + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0)
      + A 0 2 *
        (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1
         - A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0
         + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0)
      - A 0 3 *
        (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1
         - A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0
         + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  change
      (-1 : F) ^ 0 * A 0 0 *
      (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2
       - A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1
       + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1)
    + (-1 : F) ^ 1 * A 0 1 *
      (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2
       - A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0
       + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0)
    + (-1 : F) ^ 2 * A 0 2 *
      (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1
       - A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0
       + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0)
    + (-1 : F) ^ 3 * A 0 3 *
      (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1
       - A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0
       + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) = _
  ring

end OMA.P_mo_296890

open OMA.P_mo_296890

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_296890.main := by
  intro F _ _ _
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro Ω h
    dsimp only
    have skew (i j : Fin 4) : Ω i j = -Ω j i :=
      congrArg (fun M : Matrix (Fin 4) (Fin 4) F => M j i) h
    have diag (i : Fin 4) : Ω i i = 0 := by
      linarith [skew i i]
    have h10 := skew 1 0
    have h20 := skew 2 0
    have h21 := skew 2 1
    have h30 := skew 3 0
    have h31 := skew 3 1
    have h32 := skew 3 2
    constructor
    · rw [det4]
      simp only [diag, h10, h20, h21, h30, h31, h32]
      ring
    · intro Q
      rw [det4]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      simp only [diag, h10, h20, h21, h30, h31, h32]
      ring
  · intro a b r s ha hb
    dsimp only
    refine ⟨by ring, ?_⟩
    intro hr
    subst r
    have hg : a + b + 2 * 0 + s ^ 2 / 6 - 4 * (0 + s ^ 2 / 4) + s ^ 2 =
        a + b + s ^ 2 / 6 := by ring
    rw [hg]
    have hs : 0 ≤ s ^ 2 := sq_nonneg s
    have hz (h : s ^ 2 = 0) : s = 0 := by
      exact sq_eq_zero_iff.mp h
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · constructor
      · intro h
        exact ⟨by linarith, by linarith, hz (by linarith)⟩
      · rintro ⟨rfl, rfl, rfl⟩
        norm_num
    · rw [abs_le]
      constructor <;> linarith
    · by_cases hab : 0 ≤ a - b
      · rw [abs_of_nonneg hab]
        constructor
        · intro h
          exact ⟨hz (by linarith), Or.inr (by linarith)⟩
        · rintro ⟨rfl, h | h⟩ <;> linarith
      · have hab' : a - b ≤ 0 := by linarith
        rw [abs_of_nonpos hab']
        constructor
        · intro h
          exact ⟨hz (by linarith), Or.inl (by linarith)⟩
        · rintro ⟨rfl, h | h⟩ <;> linarith
  · refine ⟨0, 0, 1 / 12, 1, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · intro c hc
    refine ⟨c + 2, 0, 1, 0, by linarith, le_rfl, zero_lt_one, by ring⟩
  · intro n k
    dsimp only
    have inner (i : Fin n) :
        (∑ j, (k i - k j) ^ 2) =
          (n : F) * (k i) ^ 2 - 2 * k i * (∑ j, k j) + ∑ j, (k j) ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have iden :
        2 * (((n : F) - 1) * (∑ j, k j) ^ 2 -
          2 * (n : F) * (((∑ j, k j) ^ 2 - ∑ j, (k j) ^ 2) / 2)) =
          ∑ i, ∑ j, (k i - k j) ^ 2 := by
      simp only [inner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    have nonneg : 0 ≤ ∑ i, ∑ j, (k i - k j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    refine ⟨iden, by linarith, ?_⟩
    constructor
    · intro h
      have zero : (∑ i, ∑ j, (k i - k j) ^ 2) = 0 := by
        linarith
      intro i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (k i - k j))).mp
        zero i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sq_nonneg (k i - k j))).mp hi j (Finset.mem_univ j)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
    · intro h
      have zero : (∑ i, ∑ j, (k i - k j) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        rw [h i j, sub_self, zero_pow two_ne_zero]
      linarith
  · intros
    ring
  · refine ⟨4, 2, 2, ?_, ?_⟩ <;> norm_num
