import OMAStatements.S_mo_369329
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

open OMA.S_mo_369329

theorem OMA.solution : type_of% @OMA.S_mo_369329.main := by
  intro φ
  let A := SchwartzMap.seminorm ℝ 0 0 φ
  let B := SchwartzMap.seminorm ℝ 2 0 φ
  let C (R : ℝ) := 2 * B + (2 * R ^ 2 + 1) * A
  have hs : Summable (fun n : ℤ => 1 / (1 + (n : ℝ) ^ 2)) := by
    apply Summable.of_norm_bounded_eventually
      ((Real.summable_one_div_int_pow (p := 2)).2 (by norm_num))
    filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (sq_pos_of_ne_zero hn') (by linarith)
  have hbound (R y : ℝ) (hy : |y| ≤ R) (n : ℤ) :
      ‖φ (y - (n : ℝ))‖ ≤ C R * (1 / (1 + (n : ℝ) ^ 2)) := by
    have h0 : ‖φ (y - (n : ℝ))‖ ≤ A :=
      SchwartzMap.norm_le_seminorm ℝ φ _
    have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ φ 2 (y - (n : ℝ))
    simp only [Real.norm_eq_abs, sq_abs] at h2
    have hy' := abs_le.mp hy
    have hy2 : y ^ 2 ≤ R ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hy'.2) (show 0 ≤ R + y by linarith [hy'.1])]
    have hsq : 1 + (n : ℝ) ^ 2 ≤ 2 * (y - (n : ℝ)) ^ 2 + (2 * R ^ 2 + 1) := by
      nlinarith [sq_nonneg (2 * y - (n : ℝ))]
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    have ha := mul_le_mul_of_nonneg_left h0 (show 0 ≤ 2 * R ^ 2 + 1 by positivity)
    have hb := mul_le_mul_of_nonneg_right hsq (norm_nonneg (φ (y - (n : ℝ))))
    dsimp [C, B, A] at *
    nlinarith only [ha, hb, h2]
  refine ⟨fun x => Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (hbound |x| x le_rfl) (hs.mul_left (C |x|)), ?_, ?_⟩
  · intro x
    unfold periodize
    calc
      (∑' n : ℤ, φ (x + 1 - (n : ℝ))) =
          ∑' n : ℤ, φ (x + 1 - ((n + 1 : ℤ) : ℝ)) :=
        ((Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ => φ (x + 1 - (n : ℝ)))).symm
      _ = ∑' n : ℤ, φ (x - (n : ℝ)) := by
        apply tsum_congr
        intro n
        congr 1
        push_cast
        ring
  · apply continuous_iff_continuousAt.mpr
    intro x
    let R := |x| + 1
    have hx : x ∈ Set.Ioo (-R) R := by
      exact ⟨by dsimp [R]; linarith [neg_abs_le x], by dsimp [R]; linarith [le_abs_self x]⟩
    have hc : ContinuousOn (periodize φ) (Set.Ioo (-R) R) := by
      unfold periodize
      apply continuousOn_tsum (u := fun n : ℤ => C R * (1 / (1 + (n : ℝ) ^ 2)))
      · intro n
        exact (φ.continuous.comp (continuous_id.sub continuous_const)).continuousOn
      · exact hs.mul_left (C R)
      · intro n y hy
        exact hbound R y (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) n
    exact hc.continuousAt (Ioo_mem_nhds hx.1 hx.2)
