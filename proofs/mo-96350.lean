import OMAStatements.S_mo_96350

open OMA.S_mo_96350

theorem OMA.solution : type_of% @OMA.S_mo_96350.main := by
  intro M
  refine ⟨isCompact_sphere 0 1, Set.univ, Set.univ, fun _ => 0,
    fun z => z.re * z.re + z.im * z.im - 1, isOpen_univ, isOpen_univ, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro z _
    exact analyticAt_const
  · intro z _
    have hre : AnalyticAt ℝ (fun w : ℂ => w.re) z := Complex.reCLM.analyticAt z
    have him : AnalyticAt ℝ (fun w : ℂ => w.im) z := Complex.imCLM.analyticAt z
    exact ((hre.mul hre).add (him.mul him)).sub analyticAt_const
  · intro z _
    rfl
  · intro z hz
    have h1 : ‖z‖ = 1 := by simpa [M] using hz.2
    have h2 : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, h1]; norm_num
    have h3 : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply]; exact h2
    simp only [h3, sub_self]
  · rintro ⟨W, a, hW, hMW, hf, hg⟩
    have h1 : (1 : ℂ) ∈ W := hMW (by simp [M])
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW 1 h1
    have hz : ((1 + ε / 2 : ℝ) : ℂ) ∈ W := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have : ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    have e1 := hf ⟨hz, Set.mem_univ _⟩
    have e2 := hg ⟨hz, Set.mem_univ _⟩
    simp only at e1 e2
    rw [e1] at e2
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero] at e2
    nlinarith
