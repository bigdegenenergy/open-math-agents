import OMAStatements.S_mo_154533

open OMA.S_mo_154533
open Filter MeasureTheory intervalIntegral

namespace OMA.P_mo_154533

lemma line_ne_zero (σ y : ℝ) (h : 0 < σ) :
    (σ : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  simp [Complex.add_re, Complex.mul_re] at hr
  linarith

end OMA.P_mo_154533

open OMA.P_mo_154533

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154533.main) := by
  classical
  intro h
  let φ : ℂ → ℂ := fun z => if z = 0 then 1 else 0
  have hbound : ∃ C : ℝ, 0 < C ∧
      ∀ σ : ℝ, (0 : EReal) < (σ : EReal) → (σ : EReal) < ⊤ → ∀ y : ℝ,
        ‖φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ <
          C * Real.exp ((Real.pi / 2) * |y|) := by
    refine ⟨1, by norm_num, ?_⟩
    intro σ hσ _ y
    rw [show φ ((σ : ℂ) + (y : ℂ) * Complex.I) = 0 by
      simp [φ, line_ne_zero σ y (EReal.coe_pos.mp hσ)]]
    simpa using Real.exp_pos ((Real.pi / 2) * |y|)
  have hlim := h 0 ⊤ EReal.zero_lt_top φ hbound 1
    (EReal.coe_pos.mpr (by norm_num : (0 : ℝ) < 1)) (EReal.coe_lt_top 1)
    (fun _ => 0) (by
      intro x hx
      have hf : (fun t : ℝ =>
          Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I) *
          φ ((1 : ℂ) + (t : ℂ) * Complex.I) *
          Complex.cpow (x : ℂ) (-((1 : ℂ) + (t : ℂ) * Complex.I))) =
          fun _ => (0 : ℂ) := by
        funext t
        have ht := line_ne_zero 1 t (by norm_num)
        simp [φ, show (1 : ℂ) + (t : ℂ) * Complex.I ≠ 0 by simpa using ht]
      dsimp only
      simp only [Complex.ofReal_one, hf, intervalIntegral.integral_zero, mul_zero]
      exact ⟨fun u v => by simp, tendsto_const_nhds⟩)
  have he : (0 : ℂ) = φ 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  simpa [φ] using he
