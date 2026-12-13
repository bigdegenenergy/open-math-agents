import OMAStatements.S_mo_477957
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Complex.BigOperators

open OMA.S_mo_477957

theorem OMA.solution : type_of% @OMA.S_mo_477957.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d h ω α a0 at1 att ax axx φ hh hω
    dsimp only
    set E : ℂ := ((Real.sqrt h)⁻¹ : ℝ) * Complex.exp (Complex.I * (φ : ℂ))
    have hn : ‖E * a0‖ ^ 2 = (1 / h) * ‖a0‖ ^ 2 := by
      have he : ‖E‖ = (Real.sqrt h)⁻¹ := by
        simp [E, norm_mul, Complex.norm_exp_I_mul_ofReal, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg h))]
      rw [norm_mul, mul_pow, he, inv_pow, Real.sq_sqrt hh.le, one_div]
    have hs : (∑ k : Fin d, (-(ω k ^ 2 / h ^ 2 : ℝ) : ℂ)) =
        (-(1 / h ^ 2 : ℝ) : ℂ) := by
      have hr : (∑ k : Fin d, -(ω k ^ 2 / h ^ 2)) = -(1 / h ^ 2) := by
        simp only [Finset.sum_neg_distrib, div_eq_mul_inv, ← Finset.sum_mul, hω]
      simpa only [Complex.ofReal_sum, Complex.ofReal_neg] using
        congrArg (fun r : ℝ => (r : ℂ)) hr
    have hsum :
        (∑ k : Fin d, E * ((-(ω k ^ 2 / h ^ 2 : ℝ) : ℂ) * a0 +
          (2 * Complex.I * (ω k : ℂ) / (h : ℂ)) * ax k + axx k)) =
        E * ((-(1 / h ^ 2 : ℝ) : ℂ) * a0 +
          (2 * Complex.I / (h : ℂ)) * (∑ k : Fin d, (ω k : ℂ) * ax k) + ∑ k, axx k) := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs]
      congr 2
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hsum, hn]
    push_cast
    ring
  · intro h c f f' s _ hf
    have hp : HasDerivAt (fun t : ℝ => Complex.I * ((c * t / h : ℝ) : ℂ))
        (Complex.I * (c : ℂ) / (h : ℂ)) s := by
      convert (((hasDerivAt_id s).const_mul c).div_const h).ofReal_comp.const_mul
        Complex.I using 1 <;> try rfl
      push_cast
      ring
    unfold wkbOsc
    convert ((hp.cexp).const_mul (((Real.sqrt h)⁻¹ : ℝ) : ℂ)).mul hf using 1 <;> try rfl
    ring
  · intro b α hb s
    have hd (t : ℝ) : HasDerivAt (fun t => ‖b t‖ ^ 2) 0 t := by
      let k : ℝ := -(α t * ‖b t‖ ^ 2) / 2
      have hbt : HasDerivAt b (Complex.I * ((k : ℂ) * b t)) t := by
        convert hb t using 1
        dsimp [k]
        push_cast
        ring
      have hr : HasDerivAt (fun u => (b u).re) (-(k * (b t).im)) t := by
        simpa [Function.comp_def, Complex.I_mul_re, Complex.mul_im] using
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hbt
      have hi : HasDerivAt (fun u => (b u).im) (k * (b t).re) t := by
        simpa [Function.comp_def, Complex.I_mul_im, Complex.mul_re] using
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hbt
      simp only [Complex.sq_norm, Complex.normSq_apply]
      convert (hr.mul hr).add (hi.mul hi) using 1 <;> try rfl
      ring
    exact is_const_of_deriv_eq_zero
      (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0
  · intro b₀ α A hA
    let k : ℝ := -(‖b₀‖ ^ 2) / 2
    let p : ℝ → ℂ := fun t => Complex.I * ((k * (A t - A 0) : ℝ) : ℂ)
    let b : ℝ → ℂ := fun t => b₀ * Complex.exp (p t)
    have hn (t : ℝ) : ‖b t‖ ^ 2 = ‖b₀‖ ^ 2 := by
      simp only [b, p, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    refine ⟨b, by simp [b, p], hn, ?_⟩
    intro t
    rw [hn]
    have hp : HasDerivAt p (Complex.I * ((k * α t : ℝ) : ℂ)) t :=
      (((hA t).sub_const (A 0)).const_mul k).ofReal_comp.const_mul Complex.I
    convert hp.cexp.const_mul b₀ using 1 <;> try rfl
    change _ * (b₀ * Complex.exp (p t)) = _
    dsimp only [k]
    push_cast
    ring
