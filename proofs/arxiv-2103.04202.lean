import OMAStatements.S_arxiv_2103_04202

open OMA.S_arxiv_2103_04202
open Filter

namespace OMA.P_arxiv_2103_04202

theorem cubicCutoff (t : ℝ) :
    HasDerivAt (fun y : ℝ => max y 0 ^ 3) (3 * (max t 0) ^ 2) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le]
    norm_num
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [continuousAt_id.eventually_lt continuousAt_const ht] with y hy
    simp [max_eq_right (show y ≤ (0 : ℝ) from hy.le)]
  · norm_num
    rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field]
    have he : (fun b : ℝ => (max b 0 ^ 3 - max 0 0 ^ 3) / (b - 0)) =
        fun b : ℝ => max b 0 ^ 2 := by
      funext b
      rcases le_or_gt b 0 with hb | hb
      · simp [max_eq_right hb]
      · simp only [max_eq_left hb.le, max_self, zero_pow (by decide : 3 ≠ 0),
          sub_zero]
        field_simp
    rw [he]
    have hc : ContinuousAt (fun b : ℝ => max b 0 ^ 2) 0 :=
      (continuousAt_id.max continuousAt_const).pow 2
    have hd := hc.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    simpa using hd
  · rw [max_eq_left ht.le]
    have hp : HasDerivAt (fun y : ℝ => y ^ 3) (3 * t ^ 2) t := by
      change HasDerivAt ((fun y : ℝ => y) ^ 3) (3 * t ^ 2) t
      simpa using (hasDerivAt_id' t).pow 3
    apply hp.congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt continuousAt_id ht] with y hy
    simp [max_eq_left (show (0 : ℝ) ≤ y from hy.le)]

end OMA.P_arxiv_2103_04202

open OMA.P_arxiv_2103_04202

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_04202.main := by
  intro n horizontal g perturbed κ K x hκ hK hg hx
  dsimp only
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_fin_one_of]
  have hKκ : 0 < K * κ := mul_pos (by linarith) hκ
  let t := (x - (perturbed - K * κ)) / (K * κ)
  have ha : HasDerivAt (fun y : ℝ => (y - (perturbed - K * κ)) / (K * κ))
      (1 / (K * κ)) x :=
    ((hasDerivAt_id' x).sub_const _).div_const _
  have hb := (cubicCutoff t).comp x ha
  have hf : HasDerivAt
      (fun y : ℝ => y - (perturbed - g) * max ((y - (perturbed - K * κ)) / (K * κ)) 0 ^ 3)
      (1 - (perturbed - g) * (3 * max t 0 ^ 2 * (1 / (K * κ)))) x :=
    (hasDerivAt_id' x).sub (hb.const_mul (perturbed - g))
  rw [hf.deriv]
  have ht : t ≤ 1 := (div_le_iff₀ hKκ).2 (by linarith)
  have hq : max t 0 ≤ 1 := max_le ht (by norm_num)
  have hq0 : 0 ≤ max t 0 := le_max_right _ _
  have hs : 3 * max t 0 ^ 2 ≤ 3 := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq)]
  have hm : |perturbed - g| * (3 * max t 0 ^ 2) ≤ 3 * κ := by
    simpa [mul_comm κ] using
      (mul_le_mul hg.le hs (by positivity : 0 ≤ 3 * max t 0 ^ 2) hκ.le)
  have hd : |(perturbed - g) * (3 * max t 0 ^ 2 * (1 / (K * κ)))| < 1 / 2 := by
    rw [← mul_assoc, ← div_eq_mul_one_div, abs_div, abs_of_pos hKκ, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 3 * max t 0 ^ 2)]
    apply (div_lt_iff₀ hKκ).2
    have hp : 0 < (K - 6) * κ := mul_pos (by linarith) hκ
    nlinarith
  obtain ⟨hl, hu⟩ := abs_lt.mp hd
  constructor <;> linarith
