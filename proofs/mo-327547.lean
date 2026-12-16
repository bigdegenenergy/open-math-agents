import OMAStatements.S_mo_327547
import Mathlib

open OMA.S_mo_327547

namespace OMA.P_mo_327547

theorem binom_succ_gt : ∀ n : Nat, binom n (n + 1) = 0
  | 0 => rfl
  | n + 1 => by
    show binom n (n + 1) + binom n (n + 1 + 1) = 0
    rw [binom_succ_gt n]
    have : ∀ m k : Nat, m < k → binom m k = 0 := by
      intro m
      induction m with
      | zero => intro k hk; cases k with
        | zero => omega
        | succ k => rfl
      | succ m ih => intro k hk; cases k with
        | zero => omega
        | succ k =>
          show binom m k + binom m (k + 1) = 0
          rw [ih k (by omega), ih (k + 1) (by omega)]
    rw [this n (n + 1 + 1) (by omega)]

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    show binom n n + binom n (n + 1) = 1
    rw [binom_self n, binom_succ_gt n]

end OMA.P_mo_327547

theorem OMA.solution : type_of% @OMA.S_mo_327547.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B
    refine ⟨?_, ?_, ?_⟩
    · simp only [weierDelta, weierC4, weierC6]; ring
    · simp only [weierC4, weierC6]; constructor
      · rintro ⟨h1, h2⟩; omega
      · rintro ⟨h1, h2⟩; subst h1; subst h2; simp
    · simp only [weierC4, weierDelta]; constructor
      · rintro ⟨h1, h2⟩
        have hA : A = 0 := by omega
        subst hA
        have hB : B ^ 2 = 0 := by nlinarith
        exact ⟨rfl, pow_eq_zero_iff (by norm_num) |>.mp hB⟩
      · rintro ⟨h1, h2⟩; subst h1; subst h2; simp
  · intro m x
    induction m with
    | zero => simp [gaSeries, gmSeries]
    | succ m ih =>
      obtain ⟨h1, h2⟩ := ih
      constructor
      · simp only [gaSeries, h1]; push_cast; ring
      · have : 1 + gmSeries (m + 1) x = (1 + gmSeries m x) * (1 + x) := by
          simp only [gmSeries]; ring
        rw [this, h2]; ring
  · intro p hp
    constructor
    · refine ⟨1, le_refl _, ?_⟩
      simp only [pow_one, gmPSeriesCoeff]
      rw [if_neg (by omega), OMA.P_mo_327547.binom_self]
      intro h
      have := Int.le_of_dvd (by norm_num) h
      omega
    · rintro ⟨k, hk, h⟩
      apply h
      have hne : p ^ k ≠ 1 := by
        intro h1
        have h2 : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
        rw [pow_one] at h2
        omega
      unfold gaPSeriesCoeff
      rw [if_neg hne]
      exact dvd_zero _
