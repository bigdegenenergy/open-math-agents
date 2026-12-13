import OMAStatements.S_mo_443188
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open OMA.S_mo_443188

namespace OMA.P_mo_443188

lemma mass (t : ℝ) (ht : 0 < t) : ∫ x : ℝ, heatKernel t x = 1 := by
  have hd : (4 * t : ℝ) ≠ 0 := by positivity
  have he (x : ℝ) : -x ^ 2 / (4 * t) = -(1 / (4 * t)) * x ^ 2 := by
    field_simp
  have ha : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by
    rw [div_div_eq_mul_div, div_one]
    ring
  have hs : Real.sqrt (4 * Real.pi * t) ≠ 0 := by positivity
  simp only [heatKernel, he]
  rw [MeasureTheory.integral_const_mul, integral_gaussian, ha, inv_mul_cancel₀ hs]

lemma space (t x : ℝ) (ht : 0 < t) :
    HasDerivAt (heatKernel t) ((-x / (2 * t)) * heatKernel t x) x := by
  have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
  have h := ((hid.pow 2).neg.div_const (4 * t)).exp.const_mul
    (Real.sqrt (4 * Real.pi * t))⁻¹
  convert h using 1 <;> try rfl
  simp only [heatKernel, Pi.neg_apply, Pi.pow_apply]
  field_simp [ht.ne'] <;> ring

lemma time (t : ℝ) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => heatKernel s x)
      ((-1 / (2 * t) + x ^ 2 / (4 * t ^ 2)) * heatKernel t x) t := by
  have hst : 0 < 4 * Real.pi * t := by positivity
  have hr : Real.sqrt (4 * Real.pi * t) ≠ 0 := by positivity
  have hsq := Real.sq_sqrt hst.le
  have hd : (4 * t : ℝ) ≠ 0 := by positivity
  have hc : HasDerivAt (fun s : ℝ => 4 * Real.pi * s) (4 * Real.pi) t :=
    hasDerivAt_const_mul _
  have hp : HasDerivAt (fun s : ℝ => (Real.sqrt (4 * Real.pi * s))⁻¹)
      ((-1 / (2 * t)) * (Real.sqrt (4 * Real.pi * t))⁻¹) t := by
    convert (hc.sqrt hst.ne').fun_inv hr using 1 <;> try rfl
    rw [hsq]
    field_simp [ht.ne', Real.pi_ne_zero, hr] <;> ring
  have hd' : HasDerivAt (fun s : ℝ => 4 * s) 4 t := hasDerivAt_const_mul _
  have he : HasDerivAt (fun s : ℝ => -x ^ 2 / (4 * s))
      (x ^ 2 / (4 * t ^ 2)) t := by
    convert (hasDerivAt_const t (-x ^ 2)).fun_div hd' hd using 1 <;> try rfl
    field_simp [ht.ne'] <;> ring
  convert hp.mul he.exp using 1 <;> try rfl
  unfold heatKernel
  field_simp [ht.ne'] <;> ring

end OMA.P_mo_443188

open OMA.P_mo_443188

theorem OMA.solution : type_of% @OMA.S_mo_443188.main := by
  refine ⟨mass, ?_⟩
  intro t ht x
  simp_rw [(space t _ ht).deriv]
  have hl : HasDerivAt (fun y : ℝ => -y / (2 * t)) (-1 / (2 * t)) x :=
    (hasDerivAt_id' x).neg.div_const (2 * t)
  rw [(time t ht x).deriv, (hl.fun_mul (space t x ht)).deriv]
  field_simp [ht.ne'] <;> ring
