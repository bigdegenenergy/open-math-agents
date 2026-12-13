import OMAStatements.S_mo_412576
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open OMA.S_mo_412576

namespace OMA.P_mo_412576

def sign (b : Bool) : ℝ := if b then -1 else 1

theorem char_prod {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    walshChar S x = ∏ i : Fin n, if i ∈ S then sign (x i) else 1 := by
  rw [Finset.prod_ite_mem_eq]
  rfl

theorem row_sum {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Fin n → Bool, walshChar S x * walshChar T x =
      if S = T then (2 : ℝ) ^ n else 0 := by
  let g (i : Fin n) (b : Bool) : ℝ :=
    (if i ∈ S then sign b else 1) * (if i ∈ T then sign b else 1)
  have expand : ∑ x : Fin n → Bool, walshChar S x * walshChar T x =
      ∏ i, ∑ b : Bool, g i b := by
    simp only [char_prod, ← Finset.prod_mul_distrib]
    simpa only [Fintype.piFinset_univ] using
      (Finset.sum_prod_piFinset (Finset.univ : Finset Bool) g)
  rw [expand]
  by_cases h : S = T
  · subst T
    rw [if_pos rfl]
    have hg (i : Fin n) : ∑ b : Bool, g i b = 2 := by
      rw [Fintype.univ_bool]
      by_cases hi : i ∈ S <;> norm_num [g, sign, hi, Finset.sum_insert]
    simp only [hg]
    simp
  · rw [if_neg h]
    have hi : ∃ i : Fin n, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra hn
      push_neg at hn
      exact h (Finset.ext hn)
    obtain ⟨i, hi⟩ := hi
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Fintype.univ_bool]
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
      simp [hs, ht] at hi <;> norm_num [g, sign, hs, ht, Finset.sum_insert]

theorem col_sum {n : ℕ} (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), walshChar S x * walshChar S y =
      if x = y then (2 : ℝ) ^ n else 0 := by
  let g (i : Fin n) := sign (x i) * sign (y i)
  have expand : ∑ S : Finset (Fin n), walshChar S x * walshChar S y =
      ∏ i, (g i + 1) := by
    simpa only [Finset.powerset_univ, Finset.prod_const_one, mul_one, walshChar,
      ← Finset.prod_mul_distrib, g, sign] using
      (Finset.prod_add g (fun _ => 1) Finset.univ).symm
  rw [expand]
  by_cases h : x = y
  · subst y
    rw [if_pos rfl]
    have hg (i : Fin n) : g i + 1 = 2 := by
      cases hx : x i <;> norm_num [g, sign, hx]
    simp [hg]
  · classical
    rw [if_neg h]
    have hi : ∃ i : Fin n, x i ≠ y i := by
      by_contra hn
      push_neg at hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hi
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : x i <;> cases hy : y i <;>
      simp [hx, hy] at hi <;> norm_num [g, sign, hx, hy]

theorem inversion (n : ℕ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    f x = ∑ S : Finset (Fin n), fourierCoeff f S * walshChar S x := by
  classical
  have hn : (2 : ℝ) ^ n ≠ 0 := by positivity
  symm
  calc
    _ = ((2 : ℝ) ^ n)⁻¹ * ∑ S : Finset (Fin n), ∑ y : Fin n → Bool,
          f y * (walshChar S y * walshChar S x) := by
      simp only [fourierCoeff, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    _ = ((2 : ℝ) ^ n)⁻¹ * ∑ y : Fin n → Bool,
          f y * (if y = x then (2 : ℝ) ^ n else 0) := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, col_sum]
    _ = f x := by
      simp_rw [mul_ite, mul_zero]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ x)]
      rw [mul_comm (f x), ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem parseval (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 =
      ((2 : ℝ) ^ n)⁻¹ * ∑ x, (f x) ^ 2 := by
  calc
    _ = ((2 : ℝ) ^ n)⁻¹ * ∑ S : Finset (Fin n), ∑ x : Fin n → Bool,
          f x * (fourierCoeff f S * walshChar S x) := by
      simp only [pow_two]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      conv_lhs =>
        arg 2
        rw [fourierCoeff]
      rw [← mul_assoc, mul_comm (fourierCoeff f S), mul_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, ← inversion n f, pow_two]

end OMA.P_mo_412576

open OMA.P_mo_412576

theorem OMA.solution : type_of% @OMA.S_mo_412576.main := by
  intro n
  refine ⟨?_, inversion n, parseval n⟩
  intro S T
  rw [row_sum]
  split <;> simp
