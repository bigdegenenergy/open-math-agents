import OMAStatements.S_mo_489303
import Mathlib

open OMA.S_mo_489303
open Complex Filter MeasureTheory Topology

namespace OMA.P_mo_489303

noncomputable def ff (z : ℂ) : ℂ := I * (z - I) ^ 4 + 2 * I * (z - I) ^ 2

noncomputable def g (n : ℝ) (z : ℂ) : ℂ := cexp (-(n : ℂ) * ((z - I) ^ 4 + 2 * (z - I) ^ 2))

lemma hIf (z : ℂ) : I * ff z = -((z - I) ^ 4 + 2 * (z - I) ^ 2) := by
  unfold ff
  linear_combination ((z - I) ^ 4 + 2 * (z - I) ^ 2) * I_sq

lemma key (n : ℝ) (z : ℂ) : cexp (I * (n : ℂ) * ff z) = g n z := by
  unfold g
  congr 1
  rw [mul_comm I, mul_assoc, hIf]
  ring

lemma g_diff (n : ℝ) : Differentiable ℂ (g n) := by
  unfold g
  fun_prop

lemma g_cont (n y : ℝ) : Continuous (fun x : ℝ => g n ((x : ℂ) + (y : ℂ) * I)) := by
  have := (g_diff n).continuous
  fun_prop

lemma gbound (n : ℝ) (hn : 0 < n) (x y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ‖g n ((x : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp (9 * n) * Real.exp (-n * x ^ 2) := by
  have hw : (x : ℂ) + (y : ℂ) * I - I = ⟨x, y - 1⟩ := by apply Complex.ext <;> simp
  rw [g, hw, Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hre : (-(n : ℂ) * ((⟨x, y - 1⟩ : ℂ) ^ 4 + 2 * (⟨x, y - 1⟩ : ℂ) ^ 2)).re =
      -n * (((x ^ 2 - (y - 1) ^ 2) ^ 2 - 4 * x ^ 2 * (y - 1) ^ 2) + 2 * (x ^ 2 - (y - 1) ^ 2)) := by
    have hP : ((⟨x, y - 1⟩ : ℂ) ^ 4 + 2 * (⟨x, y - 1⟩ : ℂ) ^ 2).re =
        (((x ^ 2 - (y - 1) ^ 2) ^ 2 - 4 * x ^ 2 * (y - 1) ^ 2) + 2 * (x ^ 2 - (y - 1) ^ 2)) := by
      simp [pow_succ, Complex.mul_re, Complex.mul_im]
      ring
    rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, hP]
    ring
  rw [hre]
  have ht : (y - 1) ^ 2 ≤ 1 := by nlinarith
  have hQ : 0 ≤ (((x ^ 2 - (y - 1) ^ 2) ^ 2 - 4 * x ^ 2 * (y - 1) ^ 2) + 2 * (x ^ 2 - (y - 1) ^ 2))
      - x ^ 2 + 9 := by
    nlinarith [sq_nonneg (x ^ 2 - 5 / 2), mul_nonneg (sq_nonneg x) (sub_nonneg.mpr ht),
      sq_nonneg ((y - 1) ^ 2), sq_nonneg (y - 1)]
  nlinarith [mul_nonneg hn.le hQ]

lemma gint (n : ℝ) (hn : 0 < n) (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Integrable (fun x : ℝ => g n ((x : ℂ) + (y : ℂ) * I)) :=
  ((integrable_exp_neg_mul_sq hn).const_mul (Real.exp (9 * n))).mono'
    (g_cont n y).aestronglyMeasurable (Eventually.of_forall fun x => gbound n hn x y hy0 hy1)

lemma shift (n : ℝ) (hn : 0 < n) :
    ∫ x : ℝ, g n ((x : ℂ) + ((0 : ℝ) : ℂ) * I) = ∫ x : ℝ, g n ((x : ℂ) + ((1 : ℝ) : ℂ) * I) := by
  set K := Real.exp (9 * n)
  have hrect : ∀ T : ℝ, (∫ x : ℝ in (-T)..T, g n (x + (0:ℝ) * I)) -
      (∫ x : ℝ in (-T)..T, g n (x + (1:ℝ) * I)) +
      I • (∫ y : ℝ in (0:ℝ)..(1:ℝ), g n ((T:ℝ) + y * I)) -
      I • (∫ y : ℝ in (0:ℝ)..(1:ℝ), g n ((-T : ℝ) + y * I)) = 0 := by
    intro T
    exact integral_boundary_rect_eq_zero_of_differentiableOn (g n) ⟨-T, 0⟩ ⟨T, 1⟩
      (g_diff n).differentiableOn
  have t1 : Tendsto (fun T : ℝ => ∫ x : ℝ in (-T)..T, g n (x + (0:ℝ) * I)) atTop
      (𝓝 (∫ x : ℝ, g n (x + (0:ℝ) * I))) :=
    intervalIntegral_tendsto_integral (gint n hn 0 le_rfl zero_le_one)
      tendsto_neg_atTop_atBot tendsto_id
  have t2 : Tendsto (fun T : ℝ => ∫ x : ℝ in (-T)..T, g n (x + (1:ℝ) * I)) atTop
      (𝓝 (∫ x : ℝ, g n (x + (1:ℝ) * I))) :=
    intervalIntegral_tendsto_integral (gint n hn 1 zero_le_one le_rfl)
      tendsto_neg_atTop_atBot tendsto_id
  have hGT : Tendsto (fun T : ℝ => K * Real.exp (-n * T ^ 2) * |(1:ℝ) - 0|) atTop (𝓝 0) := by
    have : Tendsto (fun T : ℝ => Real.exp (-n * T ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.2 hn))
    simpa using (this.const_mul K).mul_const |(1:ℝ) - 0|
  have vb : ∀ S : ℝ, ‖∫ y : ℝ in (0:ℝ)..(1:ℝ), g n ((S:ℝ) + y * I)‖ ≤
      K * Real.exp (-n * S ^ 2) * |(1:ℝ) - 0| := by
    intro S
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [Set.uIoc_of_le zero_le_one] at hy
    exact gbound n hn S y hy.1.le hy.2
  have t3 : Tendsto (fun T : ℝ => ∫ y : ℝ in (0:ℝ)..(1:ℝ), g n ((T:ℝ) + y * I)) atTop (𝓝 0) :=
    squeeze_zero_norm vb hGT
  have t4 : Tendsto (fun T : ℝ => ∫ y : ℝ in (0:ℝ)..(1:ℝ), g n ((-T:ℝ) + y * I)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (fun T => ?_) hGT
    simpa [neg_sq] using vb (-T)
  have t5 := ((t1.sub t2).add (t3.const_smul I)).sub (t4.const_smul I)
  have t6 : Tendsto (fun _ : ℝ => (0:ℂ)) atTop (𝓝 ((∫ x : ℝ, g n (x + (0:ℝ) * I)) -
      (∫ x : ℝ, g n (x + (1:ℝ) * I)) + I • 0 - I • 0)) := by
    refine t5.congr fun T => ?_
    exact hrect T
  have t7 := tendsto_nhds_unique t6 tendsto_const_nhds
  simp only [smul_zero, add_zero, sub_zero] at t7
  exact sub_eq_zero.mp t7

/-- The integral along the real line, for `n > 0`. -/
lemma J_eq (n : ℝ) (hn : 0 < n) :
    (∫ x : ℝ, cexp (I * (n : ℂ) * ff (x : ℂ))) =
      Complex.ofReal (∫ x : ℝ, Real.exp (-(n * (x ^ 4 + 2 * x ^ 2)))) := by
  have e1 : (∫ x : ℝ, cexp (I * (n : ℂ) * ff (x : ℂ))) =
      ∫ x : ℝ, g n ((x : ℂ) + ((0 : ℝ) : ℂ) * I) := by
    congr 1; funext x; rw [key]; simp
  rw [e1, shift n hn, ← integral_complex_ofReal]
  congr 1; funext x
  rw [g]
  push_cast
  congr 1
  ring

lemma S_lim : Tendsto (fun n : ℝ => Real.sqrt n * ∫ x : ℝ, Real.exp (-(n * (x ^ 4 + 2 * x ^ 2))))
    atTop (𝓝 (Real.sqrt (Real.pi / 2))) := by
  have hF : ∀ n : ℝ, 0 < n → Real.sqrt n * (∫ x : ℝ, Real.exp (-(n * (x ^ 4 + 2 * x ^ 2)))) =
      ∫ u : ℝ, Real.exp (-2 * u ^ 2 - u ^ 4 / n) := by
    intro n hn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
    have h2 := Measure.integral_comp_div
      (fun x : ℝ => Real.exp (-(n * (x ^ 4 + 2 * x ^ 2)))) (Real.sqrt n)
    rw [abs_of_pos hs, smul_eq_mul] at h2
    rw [← h2]
    congr 1; funext u
    congr 1
    have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
    have h4 : Real.sqrt n ^ 4 = n ^ 2 := by rw [show (4:ℕ) = 2 * 2 by rfl, pow_mul, hsq]
    rw [div_pow, div_pow, h4, hsq]
    field_simp
    ring
  have hlim : Tendsto (fun n : ℝ => ∫ u : ℝ, Real.exp (-2 * u ^ 2 - u ^ 4 / n)) atTop
      (𝓝 (∫ u : ℝ, Real.exp (-2 * u ^ 2))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u => Real.exp (-2 * u ^ 2))
    · exact Eventually.of_forall fun n => (by fun_prop : Continuous
        (fun u : ℝ => Real.exp (-2 * u ^ 2 - u ^ 4 / n))).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with n hn
      refine Eventually.of_forall fun u => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have : 0 ≤ u ^ 4 / n := div_nonneg (by positivity) hn.le
      linarith
    · exact integrable_exp_neg_mul_sq two_pos
    · refine Eventually.of_forall fun u => ?_
      have h0 : Tendsto (fun n : ℝ => u ^ 4 / n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have := (Real.continuous_exp.tendsto (-2 * u ^ 2 - 0)).comp
        ((tendsto_const_nhds : Tendsto (fun _ : ℝ => -2 * u ^ 2) atTop (𝓝 (-2 * u ^ 2))).sub h0)
      rw [sub_zero] at this
      exact this
  rw [integral_gaussian] at hlim
  exact hlim.congr' (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (hF n hn).symm)

lemma ff_deriv (z : ℂ) : HasDerivAt ff (4 * I * (z - I) ^ 3 + 4 * I * (z - I)) z := by
  have h1 : HasDerivAt (fun x : ℂ => x - I) 1 z := (hasDerivAt_id' z).sub_const I
  have := ((h1.fun_pow 4).const_mul I).add ((h1.fun_pow 2).const_mul (2 * I))
  have e : ff = fun y => I * (y - I) ^ 4 + 2 * I * (y - I) ^ 2 := rfl
  rw [e]
  exact this.congr_deriv (by norm_num <;> ring)

lemma deriv_ff : deriv ff = fun z => 4 * I * (z - I) ^ 3 + 4 * I * (z - I) :=
  funext fun z => (ff_deriv z).deriv

lemma deriv2_ff : deriv (deriv ff) = fun z => 12 * I * (z - I) ^ 2 + 4 * I := by
  rw [deriv_ff]
  funext z
  have h1 : HasDerivAt (fun x : ℂ => x - I) 1 z := (hasDerivAt_id' z).sub_const I
  have := ((h1.fun_pow 3).const_mul (4 * I)).add (h1.const_mul (4 * I))
  have h : HasDerivAt (fun z => 4 * I * (z - I) ^ 3 + 4 * I * (z - I))
      (12 * I * (z - I) ^ 2 + 4 * I) z := by
    exact this.congr_deriv (by norm_num <;> ring)
  exact h.deriv

lemma crit_real (x : ℝ) (h : deriv ff (x : ℂ) = 0) : x = 0 := by
  rw [deriv_ff] at h
  have hre := congrArg Complex.re h
  simp [pow_succ, Complex.mul_re, Complex.mul_im] at hre
  nlinarith [sq_nonneg x]

lemma hIf_line (x : ℝ) : I * ff ((x : ℂ) + ((1 : ℝ) : ℂ) * I) = ((-(x ^ 4 + 2 * x ^ 2) : ℝ) : ℂ) := by
  rw [hIf]
  push_cast
  ring

end OMA.P_mo_489303

open OMA.P_mo_489303
theorem OMA.solution : type_of% @OMA.S_mo_489303.main := by
  have hz1 : ((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I = I := by simp
  have hIfI : I * ff I = 0 := by
    have := hIf_line 0
    rw [hz1] at this
    rw [this]; simp
  have hIf0 : I * ff ((0 : ℝ) : ℂ) = 1 := by
    rw [hIf]; push_cast
    linear_combination (-(I ^ 2 + 1)) * I_sq
  have hA : Tendsto (fun n : ℝ => ((Real.sqrt n : ℝ) : ℂ) *
      Complex.exp (-(n : ℂ) * (I * ff (((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I))) *
      (∫ x : ℝ, Complex.exp (I * (n : ℂ) * ff (x : ℂ)))) atTop
      (𝓝 ((Real.sqrt (Real.pi / 2) : ℝ) : ℂ)) := by
    have := (Complex.continuous_ofReal.tendsto _).comp S_lim
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [hz1, hIfI, J_eq n hn]
    simp only [Function.comp_apply, Complex.ofReal_mul, mul_zero, Complex.exp_zero, mul_one]
  refine ⟨⟨ff, fun z => (ff_deriv z).differentiableAt, ⟨0, ?_, ?_⟩, ⟨0, 1, one_ne_zero, ?_, ?_, ?_, hA, ?_⟩⟩, ?_, ?_⟩
  · rw [deriv_ff]; simp
    linear_combination (-4 * I ^ 2) * I_sq
  · rw [deriv2_ff]
    show 12 * I * (((0 : ℝ) : ℂ) - I) ^ 2 + 4 * I ≠ 0
    have : 12 * I * (((0 : ℝ) : ℂ) - I) ^ 2 + 4 * I = -8 * I := by
      push_cast
      linear_combination (12 * I) * I_sq
    rw [this]; simp
  · rw [deriv2_ff, hz1]; simp
  · refine ⟨?_, ?_, ?_⟩
    · rw [deriv_ff, hz1]; simp
    · intro x
      rw [hIf_line, hIf_line, Complex.ofReal_im, Complex.ofReal_im]
    · intro x hx
      rw [hIf_line, hIf_line]
      simp only [Complex.ofReal_re]
      have : 0 < x ^ 2 := by positivity
      nlinarith [sq_nonneg x]
  · intro n hn
    refine ⟨?_, ?_⟩
    · have := gint n hn 0 le_rfl zero_le_one
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp [key]
    · simp only [key]
      have := shift n hn
      simpa using this
  · intro x₀ hx₀
    have h0 := crit_real x₀ hx₀
    subst h0
    refine ⟨?_, ?_⟩
    · rw [hz1, hIfI, hIf0]; simp
    · rw [hIf0]
      have hJ : Tendsto (fun n : ℝ => ∫ x : ℝ, Complex.exp (I * (n : ℂ) * ff (x : ℂ))) atTop
          (𝓝 0) := by
        have hinv : Tendsto (fun n : ℝ => (((Real.sqrt n)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
          have := (Complex.continuous_ofReal.tendsto _).comp
            (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
          rw [Complex.ofReal_zero] at this
          exact this
        have := hinv.mul hA
        rw [zero_mul] at this
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        rw [hz1, hIfI]
        have hs : (Real.sqrt n : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr hn).ne'
        push_cast
        field_simp
        simp
      have hE : Tendsto (fun n : ℝ => Complex.exp (-(n : ℂ) * 1)) atTop (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto _).comp
            (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
        rw [Complex.ofReal_zero] at this
        refine this.congr fun n => ?_
        simp [Complex.ofReal_exp]
      simpa using hE.mul hJ
  · have eL : ∀ x : ℝ, I * (I * ((x : ℂ) + ((0 : ℝ) : ℂ) * I) ^ 2) = ((-(x ^ 2) : ℝ) : ℂ) := by
      intro x; push_cast; linear_combination ((x : ℂ) ^ 2) * I_sq
    refine ⟨?_, ?_, ?_⟩
    · have : deriv (fun z : ℂ => I * z ^ 2) = fun z => I * (2 * z) := by
        funext z
        have := (hasDerivAt_pow 2 z).const_mul I
        rw [this.deriv]; simp
      rw [this]; simp
    · intro x
      beta_reduce
      rw [eL, eL, Complex.ofReal_im, Complex.ofReal_im]
    · intro x hx
      beta_reduce
      rw [eL, eL, Complex.ofReal_re, Complex.ofReal_re]
      have : 0 < x ^ 2 := by positivity
      nlinarith
  · intro n hn
    have : (fun x : ℝ => Complex.exp (I * (n : ℂ) * (I * (x : ℂ) ^ 2))) =
        fun x : ℝ => ((Real.exp (-n * x ^ 2) : ℝ) : ℂ) := by
      funext x
      push_cast
      congr 1
      linear_combination ((n : ℂ) * (x : ℂ) ^ 2) * I_sq
    rw [this, integral_complex_ofReal, integral_gaussian]
