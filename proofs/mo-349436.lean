import OMAStatements.S_mo_349436
import Mathlib.Analysis.Calculus.Deriv.Slope

open OMA.S_mo_349436
open scoped BigOperators

namespace OMA.P_mo_349436

theorem conjugates_mul {n : ℕ} (P Q D E : Matrix (Fin n) (Fin n) ℝ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hDE : D * E = 1) :
    (P * D * Q) * (P * E * Q) = 1 := by
  calc
    (P * D * Q) * (P * E * Q) = P * (D * ((Q * P) * (E * Q))) := by
      simp only [Matrix.mul_assoc]
    _ = P * Q := by
      simp only [hQP, Matrix.one_mul, ← Matrix.mul_assoc, hDE, Matrix.mul_one]
    _ = 1 := hPQ

theorem diagonal_entry {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (i j : Fin n) :
    (P * Matrix.diagonal d * Q) i j = ∑ k, P i k * d k * Q k j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

theorem r_deriv {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → ℝ) (c : Fin n → ℤ) (i j : Fin n) :
    HasDerivAt (fun q : ℝ => Rmat P Q s c q i j)
      (∑ k, P i k * (s k * (c k : ℝ)) * Q k j) 1 := by
  simp only [Rmat, diagonal_entry]
  apply HasDerivAt.fun_sum
  intro k _
  have h : HasDerivAt (fun q : ℝ => q ^ c k) (c k : ℝ) 1 := by
    simpa only [one_zpow, mul_one] using
      (hasDerivAt_zpow (c k) (1 : ℝ) (Or.inl one_ne_zero))
  exact ((h.const_mul (s k)).const_mul (P i k)).mul_const (Q k j)

theorem first_limit {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → ℝ) (c : Fin n → ℤ) (i j : Fin n) :
    Filter.Tendsto
      (fun ε : ℝ => ((Rmat P Q s c (1 + ε) - Smat P Q s c (1 + ε)) i j) / ε)
      (nhdsWithin 0 {0}ᶜ) (nhds (Amat P Q s c i j)) := by
  have h := (r_deriv P Q s c i j).sub (r_deriv P Q s (fun k => -c k) i j)
  have hA : (∑ k, P i k * (s k * (c k : ℝ)) * Q k j) -
      (∑ k, P i k * (s k * ((-c k : ℤ) : ℝ)) * Q k j) = Amat P Q s c i j := by
    simp only [← Finset.sum_sub_distrib, Amat, diagonal_entry,
      Int.cast_neg]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hd : HasDerivAt (fun q : ℝ => Rmat P Q s c q i j - Smat P Q s c q i j)
      (Amat P Q s c i j) 1 := by
    rw [← hA]
    exact h
  apply hd.tendsto_slope_zero.congr
  intro ε
  have hOne : Rmat P Q s c 1 i j = Smat P Q s c 1 i j := by
    simp [Rmat, Smat]
  rw [hOne, sub_self, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rfl

end OMA.P_mo_349436

open OMA.P_mo_349436

theorem OMA.solution : type_of% @OMA.S_mo_349436.main := by
  constructor
  · intro n P Q s c hPQ hQP hs
    refine ⟨?_, ?_, first_limit P Q s c, ?_⟩
    · intro q hq
      unfold Rmat Smat
      apply conjugates_mul _ _ _ _ hPQ hQP
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext k
      have hsq : s k * s k = 1 := by
        rcases hs k with hk | hk <;> rw [hk] <;> norm_num
      rw [zpow_neg, mul_mul_mul_comm, hsq, one_mul, mul_inv_cancel₀ (zpow_ne_zero _ hq)]
    · unfold Rmat
      apply conjugates_mul _ _ _ _ hPQ hQP
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext k
      rcases hs k with hk | hk <;> rw [hk, one_zpow] <;> norm_num
    · intro p q
      apply ((first_limit P Q s c p.1 q.1).mul (first_limit P Q s c p.2 q.2)).congr
      intro ε
      simp only [div_mul_div_comm, pow_two, Matrix.add_apply, Matrix.sub_apply, kronecker]
      congr 1
      ring
  · norm_num
