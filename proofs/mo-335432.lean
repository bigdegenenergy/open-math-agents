import OMAStatements.S_mo_335432

open OMA.S_mo_335432
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_335432.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t a b p
    apply Prod.ext
    · rfl
    · exact mul_left_comm (a ^ 2) (Real.exp t) p.2
  · intro t p _
    change (Real.exp t * p.2) ^ (-2 : ℤ) * Real.exp t =
      Real.exp (-t) * p.2 ^ (-2 : ℤ)
    rw [(Commute.all (Real.exp t) p.2).mul_zpow, mul_right_comm,
      ← zpow_add_one₀ (Real.exp_ne_zero t) (-2)]
    change (Real.exp t) ^ (-1 : ℤ) * p.2 ^ (-2 : ℤ) = _
    rw [zpow_neg_one, Real.exp_neg]
  · intro X _ μ E t hpos hfinite hnull ht
    rintro ⟨φ, himage, hmeasure⟩
    have hle : μ Set.univ ≤ μ Eᶜ := by
      simpa only [hnull, zero_add] using (measure_univ_le_add_compl (μ := μ) E)
    have hfull : μ Eᶜ = μ Set.univ := le_antisymm (measure_mono (Set.subset_univ _)) hle
    have hfactor : ENNReal.ofReal (Real.exp (-t)) < 1 :=
      ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    rw [himage, hfull] at hmeasure
    have hlt := ENNReal.mul_lt_mul_left (ne_of_gt hpos) (ne_of_lt hfinite) hfactor
    rw [one_mul, ← hmeasure] at hlt
    exact (lt_irrefl _ hlt)
