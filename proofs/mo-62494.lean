import OMAStatements.S_mo_62494
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators

open OMA.S_mo_62494
open scoped ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_62494.main := by
  intro X N s z w
  have hsym : bergmanKernel s w z = star (bergmanKernel s z w) := by
    simp only [bergmanKernel, star_sum, star_mul, star_star]
  have hdiag (x : X) : (bergmanKernel s x x).re = ∑ i, ‖s i x‖ ^ 2 := by
    change Complex.reCLM (∑ i, s i x * conj (s i x)) = _
    rw [map_sum]
    simp only [Complex.mul_conj, Complex.reCLM_apply, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hpos : 0 ≤ (bergmanKernel s z z).re := by
    rw [hdiag]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have him : (bergmanKernel s z z).im = 0 := by
    change Complex.imCLM (∑ i, s i z * conj (s i z)) = 0
    rw [map_sum]
    simp only [Complex.mul_conj, Complex.imCLM_apply, Complex.ofReal_im, Finset.sum_const_zero]
  have hnorm : ‖bergmanKernel s z w‖ ≤ ∑ i, ‖s i z‖ * ‖s i w‖ := by
    change ‖∑ i, s i z * conj (s i w)‖ ≤ _
    simpa only [Complex.norm_mul, Complex.norm_conj] using
      (norm_sum_le Finset.univ (fun i : Fin N => s i z * conj (s i w)))
  have hbound : ‖bergmanKernel s z w‖ ^ 2 ≤
      (bergmanKernel s z z).re * (bergmanKernel s w w).re := by
    rw [hdiag, hdiag]
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖s i z‖) (fun i => ‖s i w‖))
  refine ⟨hsym, hpos, him, hbound, ?_⟩
  intro m
  rw [Complex.norm_pow, ← pow_mul, Nat.mul_comm m 2, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) hbound m
