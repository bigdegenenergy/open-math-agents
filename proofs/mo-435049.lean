import OMAStatements.S_mo_435049
import Mathlib.Tactic

open OMA.S_mo_435049

theorem OMA.solution : type_of% @OMA.S_mo_435049.main := by
  intro n c v p hn hc hv hp h
  let m : ℝ := n
  let d : ℝ := 2 * (m - 1)
  let a : ℝ := m / (m - 1)
  let b : ℝ := (m - 2) / (m - 1)
  let e : ℝ := (m - 1) / (m - 2)
  let k : ℝ := c * (2 * m) ^ a / d
  have hm : (3 : ℝ) ≤ m := by
    dsimp [m]
    exact_mod_cast hn
  have hm1 : 0 < m - 1 := by linarith
  have hm2 : 0 < m - 2 := by linarith
  have hm0 : 0 < m := by linarith
  have hd : 0 < d := by dsimp [d]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hL := h (d * v / p) (by positivity)
  change (d * v / p) * v ≤ c * (2 * v + (d * v / p) * p) ^ a at hL
  have harea : 2 * v + (d * v / p) * p = (2 * m) * v := by
    rw [div_mul_cancel₀ _ hp.ne']
    dsimp [d]
    ring
  rw [harea, Real.mul_rpow (by positivity : 0 ≤ 2 * m) hv.le] at hL
  have hscaled : (d / p) * v ^ 2 ≤ (d / p) * ((k * p) * v ^ a) := by
    calc
      (d / p) * v ^ 2 = (d * v / p) * v := by
        ring
      _ ≤ c * ((2 * m) ^ a * v ^ a) := hL
      _ = (d / p) * ((k * p) * v ^ a) := by
        dsimp [k]
        field_simp [hd.ne', hp.ne'] <;> ring
  have hsq : v ^ 2 ≤ (k * p) * v ^ a :=
    le_of_mul_le_mul_left hscaled (by positivity)
  have hab : b + a = 2 := by
    dsimp [b, a]
    field_simp [hm1.ne'] <;> ring
  rw [← Real.rpow_two, ← hab, Real.rpow_add hv] at hsq
  have hb : v ^ b ≤ k * p :=
    le_of_mul_le_mul_right hsq (Real.rpow_pos_of_pos hv _)
  have hbe : b * e = 1 := by
    dsimp [b, e]
    field_simp [hm1.ne', hm2.ne'] <;> ring
  have hpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hv b).le hb he
  rw [← Real.rpow_mul hv.le, hbe, Real.rpow_one, Real.mul_rpow hk hp.le] at hpow
  exact hpow
