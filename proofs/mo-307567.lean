import OMAStatements.S_mo_307567

open OMA.S_mo_307567

theorem OMA.solution : type_of% @OMA.S_mo_307567.main := by
  intro ε a b c hε hthird hc hleft hright hsquare
  have hscale : 0 ≤ 2 * ε := by linarith
  have horigin : 0 ≤ 1 - 3 * ε := by linarith
  have hsum : 0 ≤ 1 + ε := by linarith
  have h₁ := mul_nonneg hscale (sub_nonneg.mpr hleft)
  have h₂ := mul_nonneg hscale (sub_nonneg.mpr hright)
  have h₃ := mul_nonneg horigin (sub_nonneg.mpr hc)
  have h₄ := mul_nonneg hsum (sub_nonneg.mpr hsquare)
  nlinarith only [h₁, h₂, h₃, h₄, hε]
