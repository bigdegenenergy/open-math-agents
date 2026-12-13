import OMAStatements.S_mo_384462
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open OMA.S_mo_384462
open scoped ComplexConjugate

namespace OMA.P_mo_384462

theorem exp_orthogonal (h : ℝ) (hh : h ≠ 0) (m n : ℕ) :
    (∫ t : ℝ in 0..(2 * Real.pi / h),
      Complex.exp (((m : ℂ) - n) * Complex.I * (h : ℂ) * (t : ℂ))) =
      if m = n then ((2 * Real.pi / h : ℝ) : ℂ) else 0 := by
  by_cases he : m = n
  · subst n
    simp
  rw [if_neg he, integral_exp_mul_complex]
  · have hp : Complex.exp
        (((m : ℂ) - n) * Complex.I * (h : ℂ) * ((2 * Real.pi / h : ℝ) : ℂ)) = 1 := by
      push_cast
      convert Complex.exp_int_mul_two_pi_mul_I ((m : ℤ) - n) using 2
      push_cast
      have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
      field_simp
      <;> ring
    rw [hp]
    simp
  apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ?_) Complex.I_ne_zero)
  · exact_mod_cast hh
  · exact_mod_cast he

theorem period_integral (h : ℝ) (hh : h ≠ 0) {N : ℕ}
    (b : Fin N → ℂ) :
    (∫ t : ℝ in 0..(2 * Real.pi / h),
      ‖∑ n : Fin N, b n * Complex.exp (-(n.val : ℂ) * Complex.I * (h : ℂ) * (t : ℂ))‖ ^ 2) =
    (2 * Real.pi / h) * ∑ n : Fin N, ‖b n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_mul, Complex.ofReal_sum]
  let T := 2 * Real.pi / h
  let f (n m : Fin N) (t : ℝ) :=
    b n * conj (b m) * Complex.exp (((m.val : ℂ) - n.val) * Complex.I * (h : ℂ) * (t : ℂ))
  have hf (n m : Fin N) : Continuous (f n m) := by unfold f; fun_prop
  have hexpand (t : ℝ) :
      ((‖∑ n : Fin N, b n * Complex.exp
        (-(n.val : ℂ) * Complex.I * (h : ℂ) * (t : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ n : Fin N, ∑ m : Fin N, f n m t := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rw [map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [f, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_natCast,
      Complex.conj_I, Complex.conj_ofReal]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [hexpand]
  change (∫ t in (0 : ℝ)..T, ∑ n : Fin N, ∑ m : Fin N, f n m t) = _
  rw [intervalIntegral.integral_finsetSum
    (fun n _ => (continuous_finsetSum _ fun m _ => hf n m).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_finsetSum
    (fun m _ => (hf _ m).intervalIntegrable (0 : ℝ) T)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  calc
    (∑ m : Fin N, ∫ t in (0 : ℝ)..T, f n m t) = ∫ t in (0 : ℝ)..T, f n n t := by
      refine Finset.sum_eq_single n (fun m _ hm => ?_) (by simp)
      have hv : m.val ≠ n.val := fun e => hm (Fin.ext e)
      simp [f, T, exp_orthogonal h hh, hv]
    _ = _ := by
      simp only [f, T, intervalIntegral.integral_const_mul, exp_orthogonal h hh, ↓reduceIte,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      ring

end OMA.P_mo_384462

open OMA.P_mo_384462

theorem OMA.solution : type_of% @OMA.S_mo_384462.main := by
  intro q hq N a σ
  dsimp only
  have hq0 : 0 < q := by linarith
  have hh : 0 < Real.log q := Real.log_pos hq
  have hT : (2 * Real.pi / Real.log q) ≠ 0 := by positivity
  let b (n : Fin N) := a n * Complex.exp (-(n.val : ℂ) * (σ : ℂ) * (Real.log q : ℂ))
  have hp (t : ℝ) : dirichletPoly q N a σ t =
      ∑ n : Fin N, b n * Complex.exp (-(n.val : ℂ) * Complex.I * (Real.log q : ℂ) * (t : ℂ)) := by
    unfold dirichletPoly
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [b]
    rw [mul_assoc (a n), ← Complex.exp_add]
    congr 2
    ring
  have hb (n : Fin N) :
      ‖b n‖ ^ 2 = ‖a n‖ ^ 2 * q ^ (-(2 * (n.val : ℝ)) * σ) := by
    dsimp only [b]
    rw [norm_mul, mul_pow, Complex.norm_exp, Real.rpow_def_of_pos hq0, ← Real.exp_nat_mul]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im]
    congr 2
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hp]
    rw [period_integral _ hh.ne', ← mul_assoc, inv_mul_cancel₀ hT, one_mul]
    simp_rw [hb]
  · intro hs
    refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq.le ?_) (sq_nonneg _)
    nlinarith [mul_nonneg (show 0 ≤ (n.val : ℝ) by positivity) (show 0 ≤ 2 * σ - 1 by linarith)]
  · intro hs hN
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [mul_left_comm, ← Real.rpow_add hq0]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq.le ?_) (sq_nonneg _)
    have hn : (n.val : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show n.val ≤ N - 1 by have := n.isLt; omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 1 - 2 * σ by linarith)]
