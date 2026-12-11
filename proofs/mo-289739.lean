import OMAStatements.S_mo_289739

open OMA.S_mo_289739 MeasureTheory
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289739.main) := by
  intro h
  let u : ℝ × ℝ → ℝ := fun z => z.1 ^ 2
  have hu : ContDiff ℝ ∞ u := contDiff_fst.pow 2
  have hx : (deriv fun x : ℝ => x ^ 2) = fun x => 2 * x := by
    funext x
    rw [deriv_pow_field]
    norm_num
  have hd : laplacianAreaDensity u = fun _ => (2 : ℝ) := by
    funext z
    change deriv (deriv fun x : ℝ => x ^ 2) z.1 +
      deriv (deriv fun _ : ℝ => z.1 ^ 2) z.2 = 2
    simp only [hx, deriv_const_mul_id, deriv_const', deriv_const, add_zero]
  have hi := (h u hu).1
  rw [hd] at hi
  have hf := (integrable_const_iff_isFiniteMeasure (by norm_num : (2 : ℝ) ≠ 0)).mp hi
  have hv : (volume : Measure (ℝ × ℝ)) Set.univ = ⊤ := by
    rw [Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod,
      Real.volume_univ, ENNReal.top_mul_top]
  exact (ne_of_lt hf.measure_univ_lt_top) hv
