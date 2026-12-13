import OMAStatements.S_mo_80631
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Set
open OMA.S_mo_80631

theorem OMA.solution : type_of% @OMA.S_mo_80631.main := by
  intro u u' u'' lam hu hu' _ hu0 hu1 hnonzero heq
  let w : ℝ → ℝ := fun x => Real.exp (-x ^ 2 / 2)
  let f : ℝ → ℝ := fun x => w x * (u' x) ^ 2
  let g : ℝ → ℝ := fun x => w x * (u x) ^ 2
  have hab : (0 : ℝ) < 1 := zero_lt_one
  have hw (x : ℝ) : HasDerivAt w (w x * (-x)) x := by
    have h := (((hasDerivAt_id x).fun_pow 2).neg.div_const 2).exp
    convert h using 1 <;> simp [w, id] <;> ring
  have huc : ContinuousOn u (Icc 0 1) :=
    fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hu'c : ContinuousOn u' (Icc 0 1) :=
    fun x hx => (hu' x hx).continuousAt.continuousWithinAt
  have hwc : ContinuousOn w (Icc 0 1) :=
    fun x _ => (hw x).continuousAt.continuousWithinAt
  have hf : ContinuousOn f (Icc 0 1) := hwc.mul (hu'c.pow 2)
  have hg : ContinuousOn g (Icc 0 1) := hwc.mul (huc.pow 2)
  have hd (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t => w t * u' t * u t) (f x - lam * g x) x := by
    have hode : u'' x = x * u' x - lam * u x := by linarith [heq x hx]
    have hv : (w x * (-x) * u' x + w x * u'' x) * u x +
        (w x * u' x) * u' x = f x - lam * g x := by
      dsimp [f, g]
      rw [hode]
      ring
    rw [← hv]
    exact ((hw x).mul (hu' x hx)).mul (hu x hx)
  have hlg : ContinuousOn (fun x => lam * g x) (Icc 0 1) :=
    continuousOn_const.mul hg
  have hi : (∫ x in (0 : ℝ)..1, f x - lam * g x) =
      w 1 * u' 1 * u 1 - w 0 * u' 0 * u 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (hwc.mul hu'c |>.mul huc) (fun x hx => hd x ⟨hx.1.le, hx.2.le⟩)
      ((hf.sub hlg).intervalIntegrable_of_Icc hab.le)
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc hab.le)
    (hlg.intervalIntegrable_of_Icc hab.le), intervalIntegral.integral_const_mul,
    hu0, hu1, mul_zero, mul_zero, sub_self] at hi
  have henergy : (∫ x in (0 : ℝ)..1, f x) = lam * (∫ x in (0 : ℝ)..1, g x) :=
    sub_eq_zero.mp hi
  obtain ⟨y, hy, hyu⟩ := hnonzero
  have hypos : 0 < y := by
    refine lt_of_le_of_ne hy.1 ?_
    intro h
    exact hyu (h ▸ hu0)
  obtain ⟨z, hz, hzu'⟩ := exists_hasDerivAt_eq_slope u u' hypos
    (huc.mono (fun _ ht => ⟨ht.1, ht.2.trans hy.2⟩))
    (fun t ht => hu t ⟨ht.1.le, ht.2.le.trans hy.2⟩)
  have hzne : u' z ≠ 0 := by
    rw [hzu', hu0, sub_zero]
    exact div_ne_zero hyu (ne_of_gt (sub_pos.mpr hypos))
  have hwpos (x : ℝ) : 0 < w x := Real.exp_pos _
  have hfi : 0 < ∫ x in (0 : ℝ)..1, f x :=
    intervalIntegral.integral_pos hab hf
      (fun x _ => mul_nonneg (hwpos x).le (sq_nonneg _))
      ⟨z, ⟨hz.1.le, hz.2.le.trans hy.2⟩, mul_pos (hwpos z) (sq_pos_of_ne_zero hzne)⟩
  have hgi : 0 ≤ ∫ x in (0 : ℝ)..1, g x :=
    intervalIntegral.integral_nonneg_of_forall hab.le
      (fun x => mul_nonneg (hwpos x).le (sq_nonneg _))
  refine ⟨henergy, lt_of_not_ge ?_⟩
  intro hlam
  rw [henergy] at hfi
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hlam hgi)) hfi
