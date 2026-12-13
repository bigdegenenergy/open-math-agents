import OMAStatements.S_mo_261512

open OMA.S_mo_261512

open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261512.main) := by
  intro h
  obtain ⟨E, hE, h1, h2, g, hg, hae⟩ := h 1 4 one_pos (by norm_num)
  have hs : Real.sqrt (1 * 4) = 2 := by
    rw [show (1:ℝ) * 4 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hs] at hae
  have : IsFiniteMeasure cell := by
    unfold cell
    infer_instance
  have hcongr : g =ᵐ[cell] (fun x => E.indicator (fun _ => (2:ℝ)) x + Eᶜ.indicator (fun _ => (1/2:ℝ)) x) := by
    filter_upwards [hae] with x hx
    by_cases hx' : x ∈ E
    · simp only [hx', if_true] at hx
      simp only [indicator_of_mem hx', indicator_of_notMem (show x ∉ Eᶜ from fun h => h hx')]
      linarith
    · simp only [hx', if_false] at hx
      simp only [indicator_of_notMem hx', indicator_of_mem (show x ∈ Eᶜ from hx')]
      linarith
  rw [integral_congr_ae hcongr, integral_add ((integrable_const _).indicator hE)
    ((integrable_const _).indicator hE.compl), integral_indicator_const _ hE,
    integral_indicator_const _ hE.compl, h1, h2] at hg
  norm_num at hg
