import OMAStatements.S_mo_348463
import Mathlib.MeasureTheory.Group.Integral

open OMA.S_mo_348463 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_348463.main := by
  intro x v dt hdt
  let m := x + v * dt
  let b := (1 : ℝ) / (2 * dt)
  let c := (Real.sqrt (2 * Real.pi * dt))⁻¹
  let k := (1 / 2 : ℝ) * v ^ 2 * dt
  let g := fun z : ℝ => Real.exp (-b * z ^ 2)
  let j := fun z : ℝ => z * g z
  have hb : 0 < b := by dsimp [b]; positivity
  have hs : Real.sqrt (2 * Real.pi * dt) ≠ 0 := by positivity
  have hc : c ≠ 0 := inv_ne_zero hs
  have hd (a y : ℝ) : gaussDensity a dt y ≠ 0 :=
    mul_ne_zero hc (Real.exp_pos _).ne'
  have hlog (y : ℝ) :
      Real.log (gaussDensity m dt y / gaussDensity x dt y) = v * (y - m) + k := by
    rw [Real.log_div (hd m y) (hd x y)]
    change Real.log (c * Real.exp (-((y - m) ^ 2) / (2 * dt))) -
      Real.log (c * Real.exp (-((y - x) ^ 2) / (2 * dt))) = _
    rw [Real.log_mul hc (Real.exp_pos _).ne', Real.log_mul hc (Real.exp_pos _).ne']
    simp only [Real.log_exp]
    dsimp [m, k]
    field_simp [hdt.ne']
    <;> ring
  have hcenter (y : ℝ) :
      gaussDensity m dt y * Real.log (gaussDensity m dt y / gaussDensity x dt y) =
        c * (v * j (y - m) + k * g (y - m)) := by
    rw [hlog]
    change c * Real.exp (-((y - m) ^ 2) / (2 * dt)) * (v * (y - m) + k) = _
    have hexp : -((y - m) ^ 2) / (2 * dt) = -b * (y - m) ^ 2 := by
      dsimp [b]
      ring
    rw [hexp]
    change c * g (y - m) * (v * (y - m) + k) = _
    dsimp only [j]
    ring
  have hj : (∫ z, j z) = 0 := by
    have hodd (z : ℝ) : j (-z) = -j z := by
      simp [j, g, neg_sq]
    have h := integral_neg_eq_self j (volume : Measure ℝ)
    simp only [hodd, integral_neg] at h
    linarith
  have hnorm : c * (∫ z, g z) = 1 := by
    change c * (∫ z : ℝ, Real.exp (-b * z ^ 2)) = 1
    rw [integral_gaussian]
    have hscale : Real.pi / b = 2 * Real.pi * dt := by
      dsimp [b]
      field_simp [hdt.ne']
      <;> ring
    rw [hscale]
    exact inv_mul_cancel₀ hs
  change (∫ y, gaussDensity m dt y * Real.log (gaussDensity m dt y / gaussDensity x dt y)) = k ∧
    (∫ y, gaussDensity m dt y * Real.log (gaussDensity m dt y / gaussDensity m dt y)) = 0
  constructor
  · simp_rw [hcenter]
    change (∫ y : ℝ, (fun z : ℝ => c * (v * j z + k * g z)) (y - m)) = k
    rw [integral_sub_right_eq_self (μ := volume) (fun z : ℝ => c * (v * j z + k * g z)) m]
    have hjInt : Integrable (fun z => v * j z) :=
      (integrable_mul_exp_neg_mul_sq hb).const_mul v
    have hgInt : Integrable (fun z => k * g z) :=
      (integrable_exp_neg_mul_sq hb).const_mul k
    rw [integral_const_mul c (fun z => v * j z + k * g z), integral_add hjInt hgInt]
    rw [integral_const_mul v j, integral_const_mul k g, hj, mul_zero, zero_add]
    rw [← mul_assoc, mul_comm c k, mul_assoc, hnorm, mul_one]
  · simp [div_self (hd m _)]
