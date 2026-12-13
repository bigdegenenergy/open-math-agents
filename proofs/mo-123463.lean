import OMAStatements.S_mo_123463
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin

open Filter
open OMA.S_mo_123463

namespace OMA.P_mo_123463

theorem lowerPower (n k : ℕ) (hk : k < n) (a : ℝ) :
    Tendsto (fun t : ℝ => a * t ^ k / t ^ n) atTop (nhds 0) := by
  have hInv : Tendsto (fun t : ℝ => (t ^ (n - k))⁻¹) atTop (nhds 0) :=
    (tendsto_pow_atTop (α := ℝ) (show n - k ≠ 0 by omega)).inv_tendsto_atTop
  have hLimit : Tendsto (fun t : ℝ => a * (t ^ (n - k))⁻¹) atTop (nhds 0) := by
    simpa only [mul_zero] using hInv.const_mul a
  apply hLimit.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hpow : t ^ n = t ^ k * t ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk.le]
  rw [hpow, ← div_div, mul_div_cancel_right₀ _ (pow_ne_zero _ (by linarith : t ≠ 0)),
    div_eq_mul_inv]

theorem remainder (n : ℕ) (x C δ : ℝ) (R : ℝ → ℝ) (hδ : 0 < δ)
    (hR : ∀ᶠ t in atTop, |R t| ≤ C * Real.exp ((x - δ) * t)) :
    Tendsto (fun t => R t / (Real.exp (x * t) * t ^ n)) atTop (nhds 0) := by
  have hLinear : Tendsto (fun t : ℝ => -δ * t) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hδ)).2 tendsto_id
  have hExp : Tendsto (fun t : ℝ => Real.exp (-δ * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hLinear
  have hBound : Tendsto (fun t : ℝ => C * Real.exp (-δ * t)) atTop (nhds 0) := by
    simpa only [mul_zero] using hExp.const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun t => abs_nonneg _) ?_ hBound
  filter_upwards [hR, eventually_ge_atTop (1 : ℝ)] with t hrt ht
  have he := Real.exp_pos (x * t)
  have hp : 1 ≤ t ^ n := one_le_pow₀ ht
  have hd : 0 < Real.exp (x * t) * t ^ n := mul_pos he (by linarith)
  rw [abs_div, abs_of_pos hd]
  calc
    |R t| / (Real.exp (x * t) * t ^ n) ≤ |R t| / Real.exp (x * t) := by
      apply div_le_div_of_nonneg_left (abs_nonneg _) he
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hp he.le
    _ ≤ (C * Real.exp ((x - δ) * t)) / Real.exp (x * t) :=
      div_le_div_of_nonneg_right hrt he.le
    _ = C * Real.exp (-δ * t) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2 <;> ring

theorem polynomial (n : ℕ) (a : Fin (n + 1) → ℝ) :
    Tendsto (fun t : ℝ => (∑ k, a k * t ^ k.val) / t ^ n) atTop
      (nhds (a (Fin.last n))) := by
  have hLower : Tendsto (fun t : ℝ =>
      ∑ k : Fin n, a k.castSucc * t ^ k.val / t ^ n) atTop (nhds 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (a := fun _ : Fin n => (0 : ℝ)) Finset.univ
        (fun k _ => lowerPower n k.val k.isLt (a k.castSucc)))
  have hAdd : Tendsto (fun t : ℝ =>
      (∑ k : Fin n, a k.castSucc * t ^ k.val / t ^ n) + a (Fin.last n)) atTop
      (nhds (a (Fin.last n))) := by
    simpa only [zero_add] using hLower.add (tendsto_const_nhds (x := a (Fin.last n)))
  apply hAdd.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [Fin.sum_univ_castSucc, add_div]
  simp only [Fin.val_castSucc, Fin.val_last, mul_div_cancel_right₀ _
    (pow_ne_zero n (by linarith : t ≠ 0)), div_eq_mul_inv, Finset.sum_mul]

end OMA.P_mo_123463

open OMA.P_mo_123463

theorem OMA.solution : type_of% @OMA.S_mo_123463.main := by
  intro m hm
  cases m with
  | zero => omega
  | succ n =>
    intro x C δ c R hδ hR
    let a : Fin (n + 1) → ℝ := fun k => c k / (k.val.factorial : ℝ)
    change Tendsto (fun t => dominantPoleExpansion (n + 1) x c R t /
      (Real.exp (x * t) * t ^ n)) atTop (nhds (a (Fin.last n))) ∧
      (0 < c (Fin.last n) → 0 < a (Fin.last n))
    refine ⟨?_, fun hc => div_pos hc (by exact_mod_cast Nat.factorial_pos n)⟩
    have hSum := (polynomial n a).add (remainder n x C δ R hδ hR)
    rw [add_zero] at hSum
    apply hSum.congr'
    apply Eventually.of_forall
    intro t
    change (∑ k, a k * t ^ k.val) / t ^ n + R t / (Real.exp (x * t) * t ^ n) =
      (Real.exp (x * t) * (∑ k, a k * t ^ k.val) + R t) / (Real.exp (x * t) * t ^ n)
    rw [add_div, mul_div_mul_left _ _ (Real.exp_ne_zero _)]
