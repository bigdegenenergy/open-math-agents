import OMAStatements.S_mo_13562
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma

open OMA.S_mo_13562
open MeasureTheory

namespace OMA.P_mo_13562

theorem transpose (m : ℕ) (A : Fin m → Fin m → ℝ) (t : Fin m → ℝ) (n : Fin m → ℕ) :
    ∑ j : Fin m, t j * (∑ i : Fin m, A j i * (n i : ℝ)) =
      ∑ i : Fin m, (n i : ℝ) * (∑ j : Fin m, A j i * t j) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem geometric (u : ℝ) (hu : 0 < u) :
    ∑' n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) * u)) =
      Real.exp (-u) / (1 - Real.exp (-u)) := by
  calc
    _ = ∑' n : ℕ, Real.exp (-u) * Real.exp (-u) ^ n := by
      apply tsum_congr
      intro n
      rw [← mul_neg, Real.exp_nat_mul, pow_succ, mul_comm]
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)), div_eq_mul_inv]

theorem gamma_term (c k : ℝ) (hc : 0 < c) (hk : 0 < k) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) * t ^ (k - 1) =
      Real.Gamma k * c ^ (-k) := by
  simpa only [Real.rpow_one, sub_add_cancel, div_one, one_mul, mul_one, neg_mul, mul_comm] using
    integral_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (q := k - 1) one_pos
      (by linarith : -1 < k - 1) hc

theorem shintani (a k : ℝ) (ha : 0 < a) (hk : 1 < k) :
    ∑' n : ℕ, (a * ((n + 1 : ℕ) : ℝ)) ^ (-k) =
      (Real.Gamma k)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-a * t) / (1 - Real.exp (-a * t))) * t ^ (k - 1) := by
  let s := Set.Ioi (0 : ℝ)
  let c (n : ℕ) := a * ((n + 1 : ℕ) : ℝ)
  let f (n : ℕ) (t : ℝ) := Real.exp (-(c n) * t) * t ^ (k - 1)
  have hc (n : ℕ) : 0 < c n := by dsimp [c]; positivity
  have hk0 : 0 < k := by linarith
  have hg := Real.Gamma_pos_of_pos hk0
  have hint (n : ℕ) : (∫ t in s, f n t) = Real.Gamma k * c n ^ (-k) :=
    gamma_term (c n) k (hc n) hk0
  have hi (n : ℕ) : IntegrableOn (f n) s := by
    apply Integrable.of_integral_ne_zero
    rw [hint]
    exact (mul_pos hg (Real.rpow_pos_of_pos (hc n) _)).ne'
  have hs : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ (-k)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-k)) 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith))
  have hnorm (n : ℕ) : (∫ t in s, ‖f n t‖) = Real.Gamma k * c n ^ (-k) := by
    rw [← hint]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := ht
    exact Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg ht0.le _))
  have hsum : Summable (fun n : ℕ => ∫ t in s, ‖f n t‖) := by
    simp_rw [hnorm, c, Real.mul_rpow ha.le (Nat.cast_nonneg _), ← mul_assoc]
    exact hs.mul_left _
  have hkernel (t : ℝ) (ht : t ∈ s) :
      (∑' n : ℕ, f n t) =
        (Real.exp (-a * t) / (1 - Real.exp (-a * t))) * t ^ (k - 1) := by
    have he (n : ℕ) : -(c n) * t = -(((n + 1 : ℕ) : ℝ) * (a * t)) := by
      dsimp [c]
      ring
    have ht0 : 0 < t := ht
    have haeq : -(a * t) = -a * t := by ring
    simp_rw [f, he, tsum_mul_right, geometric (a * t) (mul_pos ha ht0), haeq]
  have hswap : (∑' n : ℕ, ∫ t in s, f n t) =
      ∫ t in s, (Real.exp (-a * t) / (1 - Real.exp (-a * t))) * t ^ (k - 1) := by
    rw [integral_tsum_of_summable_integral_norm hi hsum]
    exact setIntegral_congr_fun measurableSet_Ioi hkernel
  rw [← hswap]
  simp_rw [hint, tsum_mul_left, ← mul_assoc, inv_mul_cancel₀ hg.ne', one_mul, c]

theorem diagonal (m : ℕ) (a : Fin m → ℝ) (k : ℝ) (ha : ∀ j, 0 < a j) :
    ∏ j : Fin m, (∑' n : ℕ, (a j * ((n + 1 : ℕ) : ℝ)) ^ (-k)) =
      (∏ j : Fin m, a j ^ (-k)) *
        (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-k)) ^ m := by
  have hfactor (j : Fin m) (n : ℕ) :
      (a j * ((n + 1 : ℕ) : ℝ)) ^ (-k) =
        a j ^ (-k) * ((n + 1 : ℕ) : ℝ) ^ (-k) :=
    Real.mul_rpow (ha j).le (Nat.cast_nonneg _)
  simp_rw [hfactor, tsum_mul_left, Finset.prod_mul_distrib, Fin.prod_const]

end OMA.P_mo_13562

open OMA.P_mo_13562

theorem OMA.solution : type_of% @OMA.S_mo_13562.main := by
  exact ⟨transpose, geometric, gamma_term, shintani, fun m a k ha _ => diagonal m a k ha⟩
