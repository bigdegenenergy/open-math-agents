import OMAStatements.S_mo_111708
import Mathlib

open OMA.S_mo_111708

namespace OMA.P_mo_111708

theorem kernel7 {R : Type} [CommRing R] (x : Fin 7 → R)
    (h : ∀ i, gradE7 x i = 0) (i : Fin 7) : 2 * x i = 0 := by
  have g0 := h (0 : Fin 7)
  have g1 := h (1 : Fin 7)
  have g2 := h (2 : Fin 7)
  have g3 := h (3 : Fin 7)
  have g4 := h (4 : Fin 7)
  have g5 := h (5 : Fin 7)
  have g6 := h (6 : Fin 7)
  simp only [gradE7] at g0 g1 g2 g3 g4 g5 g6
  fin_cases i
  · change 2 * x 0 = 0
    linear_combination 4 * g0 + 6 * g1 + 8 * g2 + 6 * g3 + 4 * g4 + 2 * g5 + 4 * g6
  · change 2 * x 1 = 0
    linear_combination 6 * g0 + 12 * g1 + 16 * g2 + 12 * g3 + 8 * g4 + 4 * g5 + 8 * g6
  · change 2 * x 2 = 0
    linear_combination 8 * g0 + 16 * g1 + 24 * g2 + 18 * g3 + 12 * g4 + 6 * g5 + 12 * g6
  · change 2 * x 3 = 0
    linear_combination 6 * g0 + 12 * g1 + 18 * g2 + 15 * g3 + 10 * g4 + 5 * g5 + 9 * g6
  · change 2 * x 4 = 0
    linear_combination 4 * g0 + 8 * g1 + 12 * g2 + 10 * g3 + 8 * g4 + 4 * g5 + 6 * g6
  · change 2 * x 5 = 0
    linear_combination 2 * g0 + 4 * g1 + 6 * g2 + 5 * g3 + 4 * g4 + 3 * g5 + 3 * g6
  · change 2 * x 6 = 0
    linear_combination 4 * g0 + 8 * g1 + 12 * g2 + 9 * g3 + 6 * g4 + 3 * g5 + 7 * g6

theorem kernel8 {R : Type} [CommRing R] (x : Fin 8 → R)
    (h : ∀ i, gradE8 x i = 0) (i : Fin 8) : x i = 0 := by
  have g0 := h (0 : Fin 8)
  have g1 := h (1 : Fin 8)
  have g2 := h (2 : Fin 8)
  have g3 := h (3 : Fin 8)
  have g4 := h (4 : Fin 8)
  have g5 := h (5 : Fin 8)
  have g6 := h (6 : Fin 8)
  have g7 := h (7 : Fin 8)
  simp only [gradE8] at g0 g1 g2 g3 g4 g5 g6 g7
  fin_cases i
  · change x 0 = 0
    linear_combination 4 * g0 + 7 * g1 + 10 * g2 + 8 * g3 + 6 * g4 + 4 * g5 + 2 * g6 + 5 * g7
  · change x 1 = 0
    linear_combination 7 * g0 + 14 * g1 + 20 * g2 + 16 * g3 + 12 * g4 + 8 * g5 + 4 * g6 + 10 * g7
  · change x 2 = 0
    linear_combination 10 * g0 + 20 * g1 + 30 * g2 + 24 * g3 + 18 * g4 + 12 * g5 + 6 * g6 + 15 * g7
  · change x 3 = 0
    linear_combination 8 * g0 + 16 * g1 + 24 * g2 + 20 * g3 + 15 * g4 + 10 * g5 + 5 * g6 + 12 * g7
  · change x 4 = 0
    linear_combination 6 * g0 + 12 * g1 + 18 * g2 + 15 * g3 + 12 * g4 + 8 * g5 + 4 * g6 + 9 * g7
  · change x 5 = 0
    linear_combination 4 * g0 + 8 * g1 + 12 * g2 + 10 * g3 + 8 * g4 + 6 * g5 + 3 * g6 + 6 * g7
  · change x 6 = 0
    linear_combination 2 * g0 + 4 * g1 + 6 * g2 + 5 * g3 + 4 * g4 + 3 * g5 + 2 * g6 + 3 * g7
  · change x 7 = 0
    linear_combination 5 * g0 + 10 * g1 + 15 * g2 + 12 * g3 + 9 * g4 + 6 * g5 + 3 * g6 + 8 * g7

theorem charTwo {R : Type} [CommRing R] (h2 : (2 : R) = 0) (x : Fin 7 → R) :
    ((∀ i, gradE7 x i = 0) ↔
      x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 4 = 0 ∧ x 3 = x 5 ∧ x 6 = x 5) ∧
    ((∀ i, gradE7 x i = 0) → qE7 x = x 5 * x 5) := by
  have forward (h : ∀ i, gradE7 x i = 0) :
      x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 4 = 0 ∧ x 3 = x 5 ∧ x 6 = x 5 := by
    have g0 := h (0 : Fin 7)
    have g1 := h (1 : Fin 7)
    have g2 := h (2 : Fin 7)
    have g4 := h (4 : Fin 7)
    have g5 := h (5 : Fin 7)
    have g6 := h (6 : Fin 7)
    simp only [gradE7, h2, zero_mul, sub_zero, zero_sub] at g0 g1 g2 g4 g5 g6
    have h3 : x 3 = x 5 := by linear_combination -g4 - x 5 * h2
    exact ⟨by linear_combination -g1 + g6, by linear_combination -g0,
      by linear_combination -g6, by linear_combination -g5, h3,
      by linear_combination -g2 + g0 - h3 - x 5 * h2⟩
  refine ⟨⟨forward, ?_⟩, ?_⟩
  · rintro ⟨h0, h1, h2x, h4, h3, h6⟩ i
    fin_cases i <;> simp only [gradE7, h2, h0, h1, h2x, h4, h3, h6, zero_mul,
      sub_zero, zero_sub, neg_zero, zero_add, add_zero]
    all_goals ring_nf
    all_goals simp only [h2, mul_zero, neg_zero]
  · intro h
    obtain ⟨h0, h1, h2x, h4, h3, h6⟩ := forward h
    simp only [qE7, h0, h1, h2x, h4, h3, h6, zero_mul, mul_zero, zero_add, add_zero, sub_zero]
    linear_combination (x 5 * x 5) * h2

set_option maxHeartbeats 800000 in
theorem definite7 (x : Fin 7 → Int) (h : qE7 x = 0) (i : Fin 7) : x i = 0 := by
  have hs : 6 * (2 * x 0 - x 1) ^ 2 + 2 * (3 * x 1 - 2 * x 2) ^ 2 + 6 * (2 * x 5 - 1 * x 4) ^ 2
      + 2 * (3 * x 4 - 2 * x 3) ^ 2 + 1 * (4 * x 3 - 3 * x 2) ^ 2 + 6 * (2 * x 6 - x 2) ^ 2 + 1 * (x 2) ^ 2 = 0 := by
    unfold qE7 at h
    linear_combination 24 * h
  have hz : (2 * x 0 - x 1) ^ 2 = 0 ∧ (3 * x 1 - 2 * x 2) ^ 2 = 0 ∧ (2 * x 5 - 1 * x 4) ^ 2 = 0 ∧
      (3 * x 4 - 2 * x 3) ^ 2 = 0 ∧ (4 * x 3 - 3 * x 2) ^ 2 = 0 ∧ (2 * x 6 - x 2) ^ 2 = 0 ∧ (x 2) ^ 2 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      nlinarith only [hs, sq_nonneg (2 * x 0 - x 1), sq_nonneg (3 * x 1 - 2 * x 2), sq_nonneg (2 * x 5 - 1 * x 4),
        sq_nonneg (3 * x 4 - 2 * x 3), sq_nonneg (4 * x 3 - 3 * x 2), sq_nonneg (2 * x 6 - x 2), sq_nonneg (x 2)]
  simp only [sq_eq_zero_iff] at hz
  rcases hz with ⟨e0, e1, e2, e3, e4, e5, e6⟩
  fin_cases i
  · change x 0 = 0; omega
  · change x 1 = 0; omega
  · change x 2 = 0; omega
  · change x 3 = 0; omega
  · change x 4 = 0; omega
  · change x 5 = 0; omega
  · change x 6 = 0; omega

theorem point7 {R : Type} [CommRing R] (t : R) (h : t * t + 1 = 0) :
    ∃ x : Fin 7 → R, x 0 = 1 ∧ qE7 x = 0 := by
  refine ⟨(fun j => if j.val = 0 then 1 else if j.val = 3 then t else 0), rfl, ?_⟩
  unfold qE7
  norm_num
  linear_combination h

set_option maxHeartbeats 800000 in
theorem definite8 (x : Fin 8 → Int) (h : qE8 x = 0) (i : Fin 8) : x i = 0 := by
  have hs : 30 * (2 * x 0 - x 1) ^ 2 + 10 * (3 * x 1 - 2 * x 2) ^ 2 + 30 * (2 * x 6 - 1 * x 5) ^ 2
      + 10 * (3 * x 5 - 2 * x 4) ^ 2 + 5 * (4 * x 4 - 3 * x 3) ^ 2 + 3 * (5 * x 3 - 4 * x 2) ^ 2 + 30 * (2 * x 7 - x 2) ^ 2 + 2 * (x 2) ^ 2 = 0 := by
    unfold qE8 at h
    linear_combination 120 * h
  have hz : (2 * x 0 - x 1) ^ 2 = 0 ∧ (3 * x 1 - 2 * x 2) ^ 2 = 0 ∧ (2 * x 6 - 1 * x 5) ^ 2 = 0 ∧
      (3 * x 5 - 2 * x 4) ^ 2 = 0 ∧ (4 * x 4 - 3 * x 3) ^ 2 = 0 ∧ (5 * x 3 - 4 * x 2) ^ 2 = 0 ∧ (2 * x 7 - x 2) ^ 2 = 0 ∧ (x 2) ^ 2 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      nlinarith only [hs, sq_nonneg (2 * x 0 - x 1), sq_nonneg (3 * x 1 - 2 * x 2), sq_nonneg (2 * x 6 - 1 * x 5),
        sq_nonneg (3 * x 5 - 2 * x 4), sq_nonneg (4 * x 4 - 3 * x 3), sq_nonneg (5 * x 3 - 4 * x 2), sq_nonneg (2 * x 7 - x 2), sq_nonneg (x 2)]
  simp only [sq_eq_zero_iff] at hz
  rcases hz with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
  fin_cases i
  · change x 0 = 0; omega
  · change x 1 = 0; omega
  · change x 2 = 0; omega
  · change x 3 = 0; omega
  · change x 4 = 0; omega
  · change x 5 = 0; omega
  · change x 6 = 0; omega
  · change x 7 = 0; omega

theorem point8 {R : Type} [CommRing R] (t : R) (h : t * t + 1 = 0) :
    ∃ x : Fin 8 → R, x 0 = 1 ∧ qE8 x = 0 := by
  refine ⟨(fun j => if j.val = 0 then 1 else if j.val = 3 then t else 0), rfl, ?_⟩
  unfold qE8
  norm_num
  linear_combination h

theorem binary (a b c : Int) (h : 4 * a * c - b * b = 1 ∨ 4 * a * c - b * b = -1) :
    4 * a * c - b * b = -1 ∧ ∃ x y : Int, (x ≠ 0 ∨ y ≠ 0) ∧ qBin a b c x y = 0 := by
  have hd : 4 * a * c - b * b = -1 := by
    rcases h with h | h
    · exfalso
      have hf : (4 * a * c) % 4 = 0 := by
        rw [show 4 * a * c = (a * c) * 4 by ring]
        simp
      have hb : (b * b) % 4 = 3 := by
        rw [show b * b = 4 * a * c - 1 by omega, Int.sub_emod, hf]
        decide
      rw [Int.mul_emod] at hb
      have hr : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases hr with hr | hr | hr | hr <;> rw [hr] at hb <;> norm_num at hb
    · exact h
  refine ⟨hd, ?_⟩
  by_cases ha : a = 0
  · exact ⟨1, 0, Or.inl (by decide), by simp [qBin, ha]⟩
  · refine ⟨1 - b, 2 * a, Or.inr (by omega), ?_⟩
    unfold qBin
    linear_combination a * hd

end OMA.P_mo_111708

open OMA.P_mo_111708

theorem OMA.solution : type_of% @OMA.S_mo_111708.main := by
  refine ⟨⟨?_, @charTwo, definite7, ⟨?_, @point7⟩, ?_⟩,
    ⟨@kernel8, definite8, ⟨?_, @point8⟩⟩, binary⟩
  · intro R _ _ x hq hg i
    by_cases h2 : (2 : R) = 0
    · have hz : x 5 = 0 := by
        have he := (charTwo h2 x).2 hg
        rw [hq] at he
        exact (eq_zero_or_eq_zero_of_mul_eq_zero he.symm).elim id id
      obtain ⟨h0, h1, h2x, h4, h3, h6⟩ := (charTwo h2 x).1.mp hg
      fin_cases i <;> first | assumption | exact h3.trans hz | exact h6.trans hz
    · exact (eq_zero_or_eq_zero_of_mul_eq_zero (kernel7 x hg i)).resolve_left h2
  · intro R _ h2
    exact point7 1 (by simpa only [one_mul, one_add_one_eq_two] using h2)
  · intro k
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y, hx, ⟨i, hi⟩, _⟩
      exact hi (definite7 x hx i)
    · intro R _ t ht
      obtain ⟨x, hx, hq⟩ := point7 t ht
      exact ⟨x, (fun _ => 1), hx, rfl, hq⟩
  · intro R _ h2
    exact point8 1 (by simpa only [one_mul, one_add_one_eq_two] using h2)
