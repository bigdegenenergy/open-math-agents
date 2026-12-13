import OMAStatements.S_mo_319735
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open OMA.S_mo_319735
open Real

namespace OMA.P_mo_319735

theorem linear_deriv (a x : ℝ) : HasDerivAt (fun s => a * s) a x := by
  simpa only [mul_one] using (hasDerivAt_id' x).const_mul a

theorem sine_second (n a x : ℝ) :
    deriv (fun r => deriv (fun s => a * sin (n * s)) r) x =
      -(n ^ 2) * (a * sin (n * x)) := by
  have h (r : ℝ) : deriv (fun s => a * sin (n * s)) r = a * (cos (n * r) * n) :=
    ((linear_deriv n r).sin.const_mul a).deriv
  simp_rw [h]
  have hc := (((linear_deriv n x).cos.mul_const n).const_mul a).deriv
  rw [hc]
  ring

theorem spatial_integral (n a : ℝ) :
    (∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π, (a * (sin (n * x) * sin (n * y))) ^ 2) =
      a ^ 2 * (∫ x in (0 : ℝ)..π, sin (n * x) ^ 2) ^ 2 := by
  simp_rw [mul_pow]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const]
  ring

theorem spatial_positive (n : ℝ) (hn : 1 ≤ n) :
    0 < ∫ x in (0 : ℝ)..π, sin (n * x) ^ 2 := by
  have hden : 0 < 2 * n := by linarith
  apply intervalIntegral.integral_pos pi_pos
  · exact (continuous_sin.comp (continuous_const.mul continuous_id)).pow 2 |>.continuousOn
  · intro x hx
    exact sq_nonneg _
  · refine ⟨π / (2 * n), ⟨div_nonneg pi_pos.le hden.le, ?_⟩, ?_⟩
    · exact (div_le_iff₀ hden).2 (by
        simpa using mul_le_mul_of_nonneg_left (show 1 ≤ 2 * n by linarith) pi_pos.le)
    · have he : n * (π / (2 * n)) = π / 2 := by
        field_simp [show n ≠ 0 by linarith]
      rw [he, sin_pi_div_two]
      norm_num

theorem time_integral (k : ℝ) :
    (∫ t in (0 : ℝ)..1, (-k * exp (-k * t)) ^ 2) =
      (k / 2) * (1 - exp (-2 * k)) := by
  have hd (t : ℝ) : HasDerivAt (fun s => -(k / 2) * exp ((-2 * k) * s))
      ((-k * exp (-k * t)) ^ 2) t := by
    have he : exp (-k * t) ^ 2 = exp (-2 * k * t) := by
      rw [pow_two, ← exp_add]
      congr 1
      ring
    have hv : (-k * exp (-k * t)) ^ 2 =
        -(k / 2) * (exp (-2 * k * t) * (-2 * k)) := by
      rw [mul_pow, he]
      ring
    rw [hv]
    exact ((linear_deriv (-2 * k) t).exp.const_mul (-(k / 2)))
  have hc : Continuous (fun t : ℝ => (-k * exp (-k * t)) ^ 2) :=
    (continuous_const.mul (continuous_exp.comp (continuous_const.mul continuous_id))).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable 0 1)]
  simp only [mul_one, mul_zero, exp_zero]
  ring

end OMA.P_mo_319735

open OMA.P_mo_319735

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319735.main) := by
  intro estimate
  obtain ⟨C, hC, bound⟩ := estimate 1 one_pos 2 (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C + 1)
  let N : ℝ := n
  let k : ℝ := 2 * N ^ 2
  have hN : 1 ≤ N := by change 1 ≤ (n : ℝ); linarith
  have hk : 1 ≤ k := by dsimp [k]; nlinarith [sq_nonneg (N - 1)]
  let u (t x y : ℝ) := exp (-k * t) * (sin (N * x) * sin (N * y))
  have ht (t x y : ℝ) : deriv (fun s => u s x y) t =
      (-k * exp (-k * t)) * (sin (N * x) * sin (N * y)) := by
    change deriv (fun s => exp (-k * s) * (sin (N * x) * sin (N * y))) t = _
    rw [((linear_deriv (-k) t).exp.mul_const (sin (N * x) * sin (N * y))).deriv]
    ring
  have hxx (t x y : ℝ) :
      deriv (fun r => deriv (fun s => u t s y) r) x = -(N ^ 2) * u t x y := by
    have hx (s : ℝ) : u t s y = (exp (-k * t) * sin (N * y)) * sin (N * s) := by
      dsimp [u]
      ring
    simp_rw [hx]
    exact sine_second N _ x
  have hyy (t x y : ℝ) :
      deriv (fun r => deriv (fun s => u t x s) r) y = -(N ^ 2) * u t x y := by
    have hy (s : ℝ) : u t x s = (exp (-k * t) * sin (N * x)) * sin (N * s) := by
      simp only [u, mul_assoc]
    simp_rw [hy]
    exact sine_second N _ y
  have hpde (t x y : ℝ) :
      deriv (fun s => u s x y) t -
        (deriv (fun r => deriv (fun s => u t s y) r) x +
         deriv (fun r => deriv (fun s => u t x s) r) y) = 0 := by
    rw [ht, hxx, hyy]
    dsimp [u, k]
    ring
  have hboundary (t x y : ℝ) (h : x = 0 ∨ x = π ∨ y = 0 ∨ y = π) : u t x y = 0 := by
    rcases h with h | h | h | h <;> simp [u, h, N, sin_nat_mul_pi]
  have h := bound u hpde hboundary
  simp_rw [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h
  have htime := le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) h
  let J := ∫ x in (0 : ℝ)..π, sin (N * x) ^ 2
  have hJ : 0 < J := spatial_positive N hN
  have hu0 (x y : ℝ) : u 0 x y = 1 * (sin (N * x) * sin (N * y)) := by simp [u]
  simp_rw [ht, hu0, spatial_integral] at htime
  change √(∫ t in (0 : ℝ)..1, (-k * exp (-k * t)) ^ 2 * J ^ 2) ≤
    C * √((1 : ℝ) ^ 2 * J ^ 2) at htime
  rw [intervalIntegral.integral_mul_const, time_integral, Real.sqrt_mul' _ (sq_nonneg J),
    one_pow, one_mul, Real.sqrt_sq hJ.le] at htime
  have hc := le_of_mul_le_mul_right htime hJ
  have hexp : exp (-2 * k) ≤ 1 / 2 := by
    calc
      exp (-2 * k) ≤ exp (-1) := exp_le_exp.mpr (by linarith)
      _ = 1 / exp 1 := by rw [exp_neg, one_div]
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by
        have he := add_one_le_exp (1 : ℝ)
        linarith)
  have hA : 0 ≤ k / 2 * (1 - exp (-2 * k)) :=
    mul_nonneg (by linarith) (by linarith)
  have hs := Real.sq_sqrt hA
  have hsq : (√(k / 2 * (1 - exp (-2 * k)))) ^ 2 ≤ C ^ 2 := by
    gcongr
  rw [hs] at hsq
  have hl := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - exp (-2 * k) by linarith)
    (show 0 ≤ k / 2 by linarith)
  change 2 * C + 1 < N at hn
  have hNlarge : C ^ 2 < N ^ 2 / 2 := by
    nlinarith [mul_pos (show 0 < N - 2 * C by linarith) (show 0 < N + 2 * C by linarith),
      sq_nonneg C]
  dsimp [k] at hl hsq
  linarith
