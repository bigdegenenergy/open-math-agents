import OMAStatements.S_mo_380841
import Mathlib

open OMA.S_mo_380841

open Polynomial

namespace OMA.P_mo_380841

lemma binom_eq : ∀ n k, binom n k = Nat.choose n k
  | _, 0 => by simp [binom]
  | 0, _ + 1 => by simp [binom]
  | n + 1, k + 1 => by simp [binom, binom_eq n k, binom_eq n (k+1), Nat.choose_succ_succ]

lemma intSum_eq (g : ℕ → ℤ) : ∀ n, intSum g n = ∑ i ∈ Finset.range n, g i
  | 0 => by simp [intSum]
  | n + 1 => by rw [intSum, intSum_eq g n, Finset.sum_range_succ]

lemma intPow_eq (t : ℤ) : ∀ n, intPow t n = t ^ n
  | 0 => by simp [intPow]
  | n + 1 => by rw [intPow, intPow_eq t n, pow_succ]

lemma altOne_eq (k : ℕ) : altOne k = (-1) ^ k := by
  unfold altOne
  split_ifs with h
  · exact (Even.neg_one_pow (Nat.even_iff.mpr h)).symm
  · exact (Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))).symm

noncomputable def Pf (d : ℕ) (f : ℕ → ℤ) : ℤ[X] :=
  ∑ i ∈ Finset.range (d + 1), C (f i) * (X + C (-1)) ^ (d - i)

lemma hS (d : ℕ) (f : ℕ → ℤ) (k : ℕ) :
    simplicialH d f k =
      ∑ i ∈ Finset.range (k + 1), (-1) ^ (k - i) * ((Nat.choose (d - i) (d - k) : ℕ) : ℤ) * f i := by
  simp only [simplicialH, intSum_eq, altOne_eq, binom_eq]

lemma coeffP (d : ℕ) (f : ℕ → ℤ) (k : ℕ) (hk : k ≤ d) :
    (Pf d f).coeff (d - k) =
      ∑ i ∈ Finset.range (k + 1), (-1) ^ (k - i) * ((Nat.choose (d - i) (d - k) : ℕ) : ℤ) * f i := by
  unfold Pf
  rw [Polynomial.finset_sum_coeff,
    ← Finset.sum_subset (s₁ := Finset.range (k + 1)) (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega)]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, show d - i - (d - k) = k - i by omega]
    ring
  · intro i hi hni
    simp only [Finset.mem_range] at hi hni
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma natDeg (d : ℕ) (f : ℕ → ℤ) : (Pf d f).natDegree < d + 1 := by
  apply Nat.lt_succ_of_le
  unfold Pf
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine Polynomial.natDegree_pow_le.trans ?_
  rw [Polynomial.natDegree_X_add_C]
  omega

lemma P2 (d : ℕ) (f : ℕ → ℤ) (t : ℤ) : simplicialHPoly d f t = simplicialFPoly d f t := by
  have h1 : simplicialHPoly d f t =
      ∑ k ∈ Finset.range (d + 1), (fun m => (Pf d f).coeff m * t ^ m) (d + 1 - 1 - k) := by
    unfold simplicialHPoly
    rw [intSum_eq]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [Nat.add_sub_cancel]
    rw [coeffP d f k (by omega), intPow_eq, hS]
  rw [h1, Finset.sum_range_reflect (fun m => (Pf d f).coeff m * t ^ m) (d + 1), ← Polynomial.eval_eq_sum_range' (natDeg d f)]
  unfold Pf simplicialFPoly
  rw [intSum_eq, Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, intPow_eq]
  ring

lemma P3poly (d : ℕ) :
    Pf d (fun i => (((d + 1).choose i : ℕ) : ℤ)) = ∑ j ∈ Finset.range (d + 1), (X : ℤ[X]) ^ j := by
  have hQ : (X + C (-1) : ℤ[X]) = X - 1 := by rw [map_neg, map_one, sub_eq_add_neg]
  have hne : (X + C (-1) : ℤ[X]) ≠ 0 := Polynomial.X_add_C_ne_zero (-1)
  apply mul_left_cancel₀ hne
  have e1 : (X + C (-1) : ℤ[X]) * ∑ j ∈ Finset.range (d + 1), (X : ℤ[X]) ^ j = X ^ (d + 1) - 1 := by
    rw [mul_comm, hQ, geom_sum_mul]
  have e2 : (X + C (-1) : ℤ[X]) * Pf d (fun i => (((d + 1).choose i : ℕ) : ℤ)) = X ^ (d + 1) - 1 := by
    have h := add_pow (1 : ℤ[X]) (X + C (-1)) (d + 1)
    rw [Finset.sum_range_succ] at h
    simp only [one_pow, one_mul, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
      mul_one] at h
    have hX : (1 : ℤ[X]) + (X + C (-1)) = X := by rw [hQ]; ring
    rw [hX] at h
    rw [h, add_sub_cancel_right]
    unfold Pf
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have : d + 1 - i = d - i + 1 := by omega
    rw [this, map_natCast]
    ring
  rw [e1, e2]

lemma P3 (d k : ℕ) (hk : k ≤ d) : simplicialH d (fun i => (binom (d + 1) i : Int)) k = 1 := by
  simp only [binom_eq]
  rw [hS, ← coeffP d _ k hk, P3poly, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.sum_ite_eq]
  rw [if_pos (Finset.mem_range.mpr (by omega))]

lemma P1e (k b : ℕ) : IsHodgeTate (diagHodgeProfile k b) ∧ (diagHodgeProfile k b).h k k = b := by
  constructor
  · intro p q hpq
    show (if p = k ∧ q = k then b else 0) = 0
    rw [if_neg (by omega)]
  · show (if k = k ∧ k = k then b else 0) = b
    simp

end OMA.P_mo_380841

open OMA.P_mo_380841 in
theorem OMA.solution : type_of% @OMA.S_mo_380841.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, P1e⟩, P2, P3, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k H hT p q
    by_cases hpq : p = q
    · subst hpq
      exact H.pure_weight _ _ (by omega)
    · exact hT p q hpq
  · intro n H1 H2 h1 h2 p q hpq
    show H1.h p q + H2.h p q = 0
    rw [h1 p q hpq, h2 p q hpq]
  · intro n H hT p q hpq
    cases p with
    | zero => rfl
    | succ p' =>
      cases q with
      | zero => rfl
      | succ q' =>
        show H.h p' q' = 0
        exact hT _ _ (by omega)
  · intro n A B Cs hsum hT p q hpq
    have := hsum p q
    rw [hT p q hpq] at this
    omega
  · intro k hk
    interval_cases k <;> rfl
  · intro t
    simp only [intSum_eq, intPow_eq, Finset.sum_range_succ, Finset.sum_range_zero, pyramidIH]
    norm_num
    ring
  · intro k hk
    interval_cases k <;> decide
  · intro t
    rw [P2]
    simp only [simplicialFPoly, intSum_eq, intPow_eq, Finset.sum_range_succ, Finset.sum_range_zero,
      pyramidIH, octahedronF]
    norm_num
    ring
  · intro k hk
    dsimp only
    have hv : (pyramidIH k).toNat + (if k = 1 ∨ k = 2 then 1 else 0) =
        (simplicialH 3 octahedronF k).toNat := by
      interval_cases k <;> decide
    refine ⟨?_, (P1e _ _).1, (P1e _ _).1⟩
    intro p q
    change (if p = k ∧ q = k then (pyramidIH k).toNat else 0) +
      (if p = k ∧ q = k then (if k = 1 ∨ k = 2 then 1 else 0) else 0) =
      (if p = k ∧ q = k then (simplicialH 3 octahedronF k).toNat else 0)
    by_cases h : p = k ∧ q = k
    · rw [if_pos h, if_pos h, if_pos h]
      exact hv
    · rw [if_neg h, if_neg h, if_neg h]
