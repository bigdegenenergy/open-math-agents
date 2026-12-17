import OMAStatements.S_mo_331926

open OMA.S_mo_331926
open MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_331926.main := by
  intro n hn ⟨V, hV⟩
  have h0 : GlobalBV (fun _ : Space n => (0:ℝ)) := by
    refine ⟨integrable_zero _ _ _, 0, fun φ _ _ _ => by simp⟩
  have hmod : modulus (fun _ : Space n => (0:ℝ)) = modulus (fun _ : Space n => (1:ℝ)) := by
    funext x ε
    simp [modulus]
  have h1 := (hV _ measurable_const).1 h0
  rw [hmod] at h1
  have h2 := ((hV _ measurable_const).2 h1).1
  rw [integrable_const_iff] at h2
  rcases h2 with h2 | h2
  · norm_num at h2
  · have hinf : (volume : Measure (Space n)) univ = ∞ := by
      rw [volume_pi, Measure.pi_univ]
      simp only [Real.volume_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact ENNReal.top_pow hn.ne'
    exact measure_ne_top (volume : Measure (Space n)) univ hinf
