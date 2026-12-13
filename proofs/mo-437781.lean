import OMAStatements.S_mo_437781
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NoncommRing

open OMA.S_mo_437781
open Filter Topology

namespace OMA.P_mo_437781

lemma exp_bound {A : Type} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (x : A) : ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  have hx := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) x
  have hy := NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖x‖
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine (norm_tsum_le_tsum_norm hx).trans (hx.tsum_mono hy fun k => ?_)
  have hk : 0 ≤ ((Nat.factorial k : ℝ)⁻¹) := by positivity
  dsimp only
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le x k) hk

lemma pow_bound {A : Type} [NormedRing A] [NormOneClass A] (x y : A) (B : ℝ)
    (hB : 1 ≤ B) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ n * B ^ n * ‖x - y‖ := by
  have hB0 : 0 ≤ B := by linarith
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : x ^ (m + 1) - y ^ (m + 1) =
        (x ^ m - y ^ m) * x + y ^ m * (x - y) := by
      rw [pow_succ, pow_succ]
      noncomm_ring
    have hpow : ‖y ^ m‖ ≤ B ^ m :=
      (norm_pow_le y m).trans (pow_le_pow_left₀ (norm_nonneg _) hy _)
    calc
      _ = ‖(x ^ m - y ^ m) * x + y ^ m * (x - y)‖ := congrArg (fun z : A => ‖z‖) hsplit
      _ ≤ ‖(x ^ m - y ^ m) * x‖ + ‖y ^ m * (x - y)‖ := norm_add_le _ _
      _ ≤ (m * B ^ m * ‖x - y‖) * B + B ^ (m + 1) * ‖x - y‖ := by
        apply add_le_add
        · exact (norm_mul_le _ _).trans
            (mul_le_mul ih hx (norm_nonneg _) (by positivity))
        · exact (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right
              (hpow.trans (pow_le_pow_right₀ hB (Nat.le_succ m))) (norm_nonneg _))
      _ = _ := by push_cast; rw [pow_succ]; ring

end OMA.P_mo_437781

open OMA.P_mo_437781

theorem OMA.solution : type_of% @OMA.S_mo_437781.main := by
  intro A _ _ _ _ a g hg t
  obtain ⟨δ, hδ, C, hC, herror⟩ := hg
  let K : ℝ := |t| * ‖a‖ + C * t ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hsmall : ∀ᶠ n : ℕ in atTop, |t / (n : ℝ)| < δ := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (|t|)).eventually (gt_mem_nhds hδ)
    simpa only [abs_div, Nat.abs_cast] using h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (C * t ^ 2 * Real.exp K))
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with n hsmalln hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let ε : ℝ := t / (n : ℝ)
  let x : A := g ε
  let y : A := NormedSpace.exp (ε • a)
  let u : ℝ := |t| * ‖a‖ / (n : ℝ)
  let v : ℝ := C * t ^ 2 / (n : ℝ)
  let B : ℝ := Real.exp (K / (n : ℝ))
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hBsum : B = Real.exp (u + v) := by dsimp [B, K, u, v]; rw [add_div]
  have hB : 1 ≤ B := Real.one_le_exp (div_nonneg hK hn0.le)
  have he : ‖x - y‖ ≤ C * ε ^ 2 := herror ε hsmalln.le
  have he' : C * ε ^ 2 = v / (n : ℝ) := by
    dsimp [ε, v]
    ring
  have hev : ‖x - y‖ ≤ v := by
    rw [he'] at he
    exact he.trans ((div_le_iff₀ hn0).2 (by nlinarith))
  have hyu : ‖y‖ ≤ Real.exp u := by
    refine (exp_bound (ε • a)).trans (le_of_eq ?_)
    congr 1
    rw [norm_smul, Real.norm_eq_abs, show |ε| = |t| / (n : ℝ) by
      simp [ε, abs_div, abs_of_nonneg hn0.le]]
    dsimp [u]
    ring
  have hy : ‖y‖ ≤ B := hyu.trans (by rw [hBsum]; exact Real.exp_le_exp.mpr (le_add_of_nonneg_right hv))
  have hx : ‖x‖ ≤ B := calc
    ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
    _ ≤ v + Real.exp u := add_le_add hev hyu
    _ ≤ (v + 1) * Real.exp u := by
      have hmul := mul_le_mul_of_nonneg_left (Real.one_le_exp hu) hv
      linarith only [hmul, add_mul v 1 (Real.exp u), one_mul (Real.exp u), mul_one v]
    _ ≤ B := by
      rw [hBsum, add_comm u v, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp v) (Real.exp_nonneg u)
  have hy_pow : y ^ n = NormedSpace.exp (t • a) := by
    dsimp [y, ε]
    letI := NormedAlgebra.restrictScalars ℚ ℝ A
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      ← mul_div_assoc, mul_div_cancel_left₀ t hn0.ne']
  have hB_pow : B ^ n = Real.exp K := by
    dsimp [B]
    rw [← Real.exp_nat_mul, ← mul_div_assoc, mul_div_cancel_left₀ K hn0.ne']
  change ‖x ^ n - NormedSpace.exp (t • a)‖ ≤ C * t ^ 2 * Real.exp K / (n : ℝ)
  rw [← hy_pow]
  calc
    _ ≤ n * B ^ n * ‖x - y‖ := pow_bound x y B hB hx hy n
    _ ≤ n * B ^ n * (C * ε ^ 2) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
      rw [hB_pow, he']
      dsimp [v]
      field_simp
      <;> ring
