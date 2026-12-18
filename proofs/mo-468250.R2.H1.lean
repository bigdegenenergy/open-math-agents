import OMAReductions.R_mo_468250_R2
import Mathlib

/-! Credit: @bigdegenenergy -/

open Polynomial

private lemma norm_int_as_natAbs (m : ℤ) : ‖(m : ℂ)‖ = (m.natAbs : ℝ) := by
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private lemma quadratic_gap_aux (p : Polynomial ℤ) (hp : p ≠ 0)
    (hdeg : p.natDegree ≤ 2) (z w : ℂ) (hzw : z ≠ w)
    (hz : p.eval₂ (Int.castRingHom ℂ) z = 0)
    (hw : p.eval₂ (Int.castRingHom ℂ) w = 0) :
    p.natDegree = 2 ∧ 1 ≤ ((p.coeff 2).natAbs : ℝ) * ‖z - w‖ := by
  let a : ℂ := (p.coeff 2 : ℂ)
  let b : ℂ := (p.coeff 1 : ℂ)
  let c : ℂ := (p.coeff 0 : ℂ)
  have heval (t : ℂ) (ht : p.eval₂ (Int.castRingHom ℂ) t = 0) :
      a * t ^ 2 + b * t + c = 0 := by
    rw [eval₂_eq_sum_range' _ (show p.natDegree < 3 by omega)] at ht
    simp [Finset.sum_range_succ] at ht
    dsimp [a, b, c]
    linear_combination ht
  have hz' := heval z hz
  have hw' := heval w hw
  have hs : a * (z + w) + b = 0 := by
    have hprod : (z - w) * (a * (z + w) + b) = 0 := by
      linear_combination hz' - hw'
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hzw)
  have ha : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using hs
    have hc : c = 0 := by simpa [ha, hb] using hz'
    apply hp
    ext i
    rw [coeff_zero]
    rcases i with _ | _ | _ | i
    · dsimp [c] at hc
      exact_mod_cast hc
    · dsimp [b] at hb
      exact_mod_cast hb
    · dsimp [a] at ha
      exact_mod_cast ha
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hdeg' : p.natDegree = 2 := by
    by_contra hne
    have hh : p.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    exact ha (by simp [a, hh])
  have hprod : a * (z * w) = c := by
    linear_combination z * hs - hz'
  let D : ℤ := p.coeff 1 ^ 2 - 4 * p.coeff 2 * p.coeff 0
  have hdisc : (a * (z - w)) ^ 2 = (D : ℂ) := by
    have hD : (D : ℂ) = b ^ 2 - 4 * a * c := by simp [D, a, b, c]
    rw [hD]
    linear_combination (a * (z + w) - b) * hs - 4 * a * hprod
  have hD_ne : D ≠ 0 := by
    intro he
    have hne := pow_ne_zero 2 (mul_ne_zero ha (sub_ne_zero.mpr hzw))
    exact hne (by simpa [he] using hdisc)
  have hD_nat : 1 ≤ D.natAbs := by
    have := Int.natAbs_pos.mpr hD_ne
    omega
  have hD_norm : 1 ≤ ‖(D : ℂ)‖ := by
    rw [norm_int_as_natAbs]
    exact_mod_cast hD_nat
  have hsq := congrArg (fun x : ℂ => ‖x‖) hdisc
  change ‖(a * (z - w)) ^ 2‖ = ‖(D : ℂ)‖ at hsq
  rw [norm_pow, norm_mul] at hsq
  have hgap : 1 ≤ ‖a‖ * ‖z - w‖ := by
    have hnon : 0 ≤ ‖a‖ * ‖z - w‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsq' : 1 ≤ (‖a‖ * ‖z - w‖) ^ 2 := hsq ▸ hD_norm
    by_contra! hlt
    nlinarith [mul_nonneg hnon (sub_nonneg.mpr hlt.le)]
  refine ⟨hdeg', ?_⟩
  simpa only [a, norm_int_as_natAbs] using hgap

theorem OMA.solution : OMA.R_mo_468250_R2.H1 := by
  intro d H p hH hd hdeg hheight hirr z w hzw hz hw
  have hp : p ≠ 0 := by
    intro he
    apply hirr.ne_zero
    simp [he]
  obtain ⟨hdeg', hgap⟩ := quadratic_gap_aux p hp hdeg z w hzw hz hw
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hd' : (1 : ℝ) ≤ d := by
    have hh : 1 ≤ d := by omega
    exact_mod_cast hh
  have hheight' : ((p.coeff 2).natAbs : ℝ) ≤ H := by exact_mod_cast hheight 2
  have hgap' : 1 ≤ (H : ℝ) * ‖z - w‖ :=
    hgap.trans (mul_le_mul_of_nonneg_right hheight' (norm_nonneg _))
  have hb : 1 ≤ 2 * (H : ℝ) := by linarith
  calc
    Real.rpow (2 * (H : ℝ)) (-(1 * (d : ℝ))) ≤
        Real.rpow (2 * (H : ℝ)) (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hb (by linarith)
    _ = (2 * (H : ℝ))⁻¹ := by
      simpa using Real.rpow_neg_natCast (2 * (H : ℝ)) 1
    _ < ‖z - w‖ := by
      rw [← one_div, div_lt_iff₀ (show 0 < 2 * (H : ℝ) by linarith)]
      nlinarith
