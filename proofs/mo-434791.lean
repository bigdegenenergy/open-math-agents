import OMAStatements.S_mo_434791

open scoped ContDiff FourierTransform MatrixGroups SchwartzMap
open CongruenceSubgroup MeasureTheory UpperHalfPlane
open OMA.S_mo_434791

namespace OMA.P_mo_434791

private noncomputable def atHeight (x y : ℝ) (hy : 0 < y) : ℍ :=
  ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa [Complex.mul_im] using hy⟩

private lemma atHeight_im (x y : ℝ) (hy : 0 < y) : (atHeight x y hy).im = y := by
  simp [atHeight, UpperHalfPlane.im, Complex.mul_im]

private noncomputable def damping (r : ℝ) : ℂ :=
  Real.exp (-(2 * Real.pi * r))

private lemma norm_e_real (r : ℝ) : ‖e (r : ℂ)‖ = 1 := by
  simp [e, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma e_line (m x t B : ℝ) (hB : 0 < B) :
    e ((m : ℂ) * (atHeight (x + t / B) B⁻¹ (inv_pos.mpr hB) : ℂ)) =
      e ((x : ℂ) * (m : ℂ)) * damping (m / B) * e ((t * (m / B) : ℝ) : ℂ) := by
  simp only [e, damping, atHeight, Complex.ofReal_exp, ← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  simp only [div_eq_mul_inv]
  linear_combination
    (2 * (Real.pi : ℂ) * (m : ℂ) * (B : ℂ)⁻¹) * Complex.I_mul_I

private lemma inverse_integral (g : 𝓢(ℝ, ℂ)) (r : ℝ) :
    (∫ t : ℝ, e ((t * r : ℝ) : ℂ) * (𝓕 g) t) = g r := by
  have hInv : 𝓕⁻ ((𝓕 g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) r = g r := by
    rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hInv
  rw [← hInv]
  apply integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [e, smul_eq_mul]
  have hExponent : 2 * (Real.pi : ℂ) * Complex.I * ((t * r : ℝ) : ℂ) =
      ((-2 * Real.pi * t * -r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hExponent]

private lemma smoothing (f : ℍ → ℂ) (c : ℕ → ℂ)
    (hc : ∀ z : ℍ, HasSum (fun n : ℕ ↦ c (n + 1) * e (((n : ℂ) + 1) * (z : ℂ))) (f z))
    (g : 𝓢(ℝ, ℂ)) (B x : ℝ) (hB : 0 < B) :
    (∫ t : ℝ, f (atHeight (x + t / B) B⁻¹ (inv_pos.mpr hB)) * (𝓕 g) t) =
      ∑' n : ℕ, c (n + 1) * e ((x : ℂ) * ((n : ℂ) + 1)) *
        (damping (((n : ℝ) + 1) / B) * g (((n : ℝ) + 1) / B)) := by
  let r (n : ℕ) : ℝ := ((n : ℝ) + 1) / B
  let A (n : ℕ) : ℂ := c (n + 1) * e ((x : ℂ) * ((n : ℂ) + 1)) * damping (r n)
  let F : 𝓢(ℝ, ℂ) := 𝓕 g
  let K (n : ℕ) (t : ℝ) : ℂ := A n * (e ((t * r n : ℝ) : ℂ) * F t)
  have hline (t : ℝ) :
      HasSum (fun n ↦ A n * e ((t * r n : ℝ) : ℂ))
        (f (atHeight (x + t / B) B⁻¹ (inv_pos.mpr hB))) := by
    convert hc (atHeight (x + t / B) B⁻¹ (inv_pos.mpr hB)) using 1
    funext n
    have h := e_line ((n : ℝ) + 1) x t B hB
    push_cast at h
    simp only [A, r, h, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one, mul_assoc]
  have hA : Summable (fun n ↦ ‖A n‖) := by
    apply summable_norm_iff.mpr
    simpa [e] using (hline 0).summable
  have hKsum (t : ℝ) :
      HasSum (fun n ↦ K n t) (f (atHeight (x + t / B) B⁻¹ (inv_pos.mpr hB)) * F t) := by
    simpa only [K, mul_assoc] using (hline t).mul_right (F t)
  have hKnorm (n : ℕ) (t : ℝ) : ‖K n t‖ = ‖A n‖ * ‖F t‖ := by
    simp only [K, norm_mul, norm_e_real, one_mul]
  have hKint (n : ℕ) : Integrable (K n) := by
    refine (F.integrable.norm.const_mul ‖A n‖).mono' ?_ (ae_of_all _ fun t ↦ (hKnorm n t).le)
    have hExp : Continuous (fun t : ℝ ↦ e ((t * r n : ℝ) : ℂ)) := by
      unfold e
      fun_prop
    exact (continuous_const.mul (hExp.mul F.continuous)).aestronglyMeasurable
  have hKintSum : Summable (fun n ↦ ∫ t : ℝ, ‖K n t‖) := by
    simp_rw [hKnorm, integral_const_mul]
    exact hA.mul_right _
  calc
    (∫ t : ℝ, f (atHeight (x + t / B) B⁻¹ (inv_pos.mpr hB)) * (𝓕 g) t) =
        ∫ t : ℝ, ∑' n : ℕ, K n t := by simp_rw [(hKsum _).tsum_eq]; rfl
    _ = ∑' n : ℕ, ∫ t : ℝ, K n t :=
      (integral_tsum_of_summable_integral_norm hKint hKintSum).symm
    _ = _ := by
      apply tsum_congr
      intro n
      simp only [K, integral_const_mul, F, inverse_integral, A, mul_assoc]
      rfl

private lemma uniform_bound (N : ℕ) (hN : 0 < N)
    (f : CuspForm (↑(Gamma1 N) : Subgroup (GL (Fin 2) ℝ)) 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x B : ℝ) (hB : 0 < B),
      ‖f (atHeight x B⁻¹ (inv_pos.mpr hB))‖ ≤ M * Real.sqrt B := by
  let _ : NeZero N := ⟨hN.ne'⟩
  obtain ⟨M, hM⟩ := CuspFormClass.exists_bound f
  refine ⟨max M 0, le_max_right _ _, fun x B hB ↦ ?_⟩
  apply (hM _).trans
  simp only [atHeight_im, Int.cast_one, ← Real.sqrt_eq_rpow, Real.sqrt_inv, div_inv_eq_mul]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)

private lemma smooth_twist_bound (f : ℍ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ (x B : ℝ) (hB : 0 < B), ‖f (atHeight x B⁻¹ (inv_pos.mpr hB))‖ ≤ M * Real.sqrt B)
    (c : ℕ → ℂ)
    (hc : ∀ z : ℍ, HasSum (fun n : ℕ ↦ c (n + 1) * e (((n : ℂ) + 1) * (z : ℂ))) (f z))
    (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x B : ℝ), 0 < B →
      ‖∑' n : ℕ, c (n + 1) * e ((x : ℂ) * ((n : ℂ) + 1)) * w (((n : ℝ) + 1) / B)‖
        ≤ C * Real.sqrt B := by
  let v : ℝ → ℂ := fun s ↦ (Real.exp (2 * Real.pi * s) : ℂ)
  have hv : ContDiff ℝ ∞ v :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (by fun_prop))
  let g : 𝓢(ℝ, ℂ) := (hwc.mul_left (f := v)).toSchwartzMap (hv.mul hw)
  have hg (s : ℝ) : damping s * g s = w s := by
    change (Real.exp (-(2 * Real.pi * s)) : ℂ) *
      ((Real.exp (2 * Real.pi * s) : ℂ) * w s) = w s
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, Complex.ofReal_one, one_mul]
  let F : 𝓢(ℝ, ℂ) := 𝓕 g
  let L : ℝ := ∫ t : ℝ, ‖F t‖
  have hL : 0 ≤ L := integral_nonneg fun t ↦ norm_nonneg (F t)
  refine ⟨M * L, mul_nonneg hM hL, fun x B hB ↦ ?_⟩
  have hEq := smoothing f c hc g B x hB
  simp only [hg] at hEq
  rw [← hEq]
  calc
    ‖∫ t : ℝ, f (atHeight (x + t / B) B⁻¹ (inv_pos.mpr hB)) * F t‖
        ≤ ∫ t : ℝ, ‖f (atHeight (x + t / B) B⁻¹ (inv_pos.mpr hB)) * F t‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (M * Real.sqrt B) * ‖F t‖ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (F.integrable.norm.const_mul _) (ae_of_all _ fun t ↦ ?_)
      exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hf _ B hB) (norm_nonneg _))
    _ = M * L * Real.sqrt B := by
      rw [integral_const_mul]
      change M * Real.sqrt B * L = M * L * Real.sqrt B
      ring

end OMA.P_mo_434791

open OMA.P_mo_434791 in
theorem OMA.solution : type_of% @OMA.S_mo_434791.main := by
  intro N hN χ f hχ c hc w hw hwc
  obtain ⟨M, hM, hf⟩ := uniform_bound N hN f
  obtain ⟨C, hC, h⟩ := smooth_twist_bound (fun z ↦ f z) M hM hf c hc w hw hwc
  refine ⟨C, hC, fun B hB a q hq ↦ ?_⟩
  simpa only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_intCast,
    Complex.ofReal_natCast] using h (-(a : ℝ) / (q : ℝ)) B (lt_of_lt_of_le zero_lt_one hB)
