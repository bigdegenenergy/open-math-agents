import OMAStatements.S_mo_321041
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Trigonometric

open OMA.S_mo_321041
open MeasureTheory Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_321041.main := by
  intro a _ f hf hdecay z hz
  change |z.im| < a at hz
  let d := (a - |z.im|) / 3
  let c := |z.im| + d
  have hd : 0 < d := by dsimp [d]; linarith
  have hc : c < a := by dsimp [c, d]; linarith
  have hb : c + d < a := by dsimp [c, d]; linarith
  let s : Set ℂ := {w | |w.im| < c}
  have hzs : z ∈ s := by change |z.im| < c; dsimp [c]; linarith
  have hs : s ∈ 𝓝 z :=
    (isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds hzs
  let F (w : ℂ) (x : ℝ) := Complex.exp (-Complex.I * w * (x : ℂ)) * f x
  let D (w : ℂ) (x : ℝ) :=
    (Complex.exp (-Complex.I * w * (x : ℂ)) * (-Complex.I * (x : ℂ))) * f x
  have hm (w : ℂ) : AEStronglyMeasurable (F w) volume := by
    have h : Continuous (fun x : ℝ => Complex.exp (-Complex.I * w * (x : ℂ))) := by
      fun_prop
    exact h.aestronglyMeasurable.mul hf
  have hdm : AEStronglyMeasurable (D z) volume := by
    have h : Continuous (fun x : ℝ =>
        Complex.exp (-Complex.I * z * (x : ℂ)) * (-Complex.I * (x : ℂ))) := by
      fun_prop
    exact h.aestronglyMeasurable.mul hf
  have he (w : ℂ) (hw : w ∈ s) (x : ℝ) :
      ‖Complex.exp (-Complex.I * w * (x : ℂ))‖ ≤ Real.exp (c * |x|) := by
    change |w.im| < c at hw
    rw [Complex.norm_exp]
    apply Real.exp_le_exp_of_le
    have hre : (-Complex.I * w * (x : ℂ)).re = w.im * x := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    calc
      w.im * x ≤ |w.im * x| := le_abs_self _
      _ = |w.im| * |x| := abs_mul _ _
      _ ≤ c * |x| := mul_le_mul_of_nonneg_right hw.le (abs_nonneg x)
  have hi : Integrable (F z) volume := by
    refine (hdecay c hc).mono (hm z) (Eventually.of_forall fun x => ?_)
    simpa only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_pos _).le] using
        mul_le_mul_of_nonneg_right (he z hzs x) (norm_nonneg (f x))
  let B (x : ℝ) := d⁻¹ * ‖(Real.exp ((c + d) * |x|) : ℂ) * f x‖
  have hB : Integrable B volume := (hdecay (c + d) hb).norm.const_mul d⁻¹
  have hbound : ∀ᵐ x ∂volume, ∀ w ∈ s, ‖D w x‖ ≤ B x := by
    refine Eventually.of_forall fun x w hw => ?_
    have hx : |x| ≤ d⁻¹ * Real.exp (d * |x|) := by
      rw [mul_comm d⁻¹, ← div_eq_mul_inv, le_div_iff₀ hd, mul_comm |x| d]
      linarith [Real.add_one_le_exp (d * |x|)]
    have hexp : Real.exp ((c + d) * |x|) =
        Real.exp (c * |x|) * Real.exp (d * |x|) := by
      rw [add_mul, Real.exp_add]
    simp only [D, B, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    rw [hexp]
    calc
      ‖Complex.exp (-Complex.I * w * (x : ℂ))‖ * |x| * ‖f x‖ ≤
          (Real.exp (c * |x|) * (d⁻¹ * Real.exp (d * |x|))) * ‖f x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (he w hw x) hx (abs_nonneg x) (Real.exp_pos _).le) (norm_nonneg _)
      _ = d⁻¹ * (Real.exp (c * |x|) * Real.exp (d * |x|) * ‖f x‖) := by ring
  have hdiff : ∀ᵐ x ∂volume, ∀ w ∈ s, HasDerivAt (F · x) (D w x) w := by
    refine Eventually.of_forall fun x w _ => ?_
    have h : HasDerivAt (fun v : ℂ => -Complex.I * v * (x : ℂ))
        (-Complex.I * (x : ℂ)) w :=
      (hasDerivAt_const_mul (-Complex.I)).mul_const (x : ℂ)
    exact ((Complex.hasDerivAt_exp _).comp w h).mul_const (f x)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs (Eventually.of_forall hm) hi hdm hbound hB hdiff).2.differentiableAt.differentiableWithinAt
