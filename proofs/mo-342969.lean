import OMAStatements.S_mo_342969

open OMA.S_mo_342969
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_342969.main := by
  intro X _ w θ hw
  dsimp only
  constructor
  · refine ⟨?_⟩
    simpa only [Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one] using hw
  · intro A hA
    simp only [Measure.sum_apply _ hA, Measure.smul_apply, Measure.dirac_apply' _ hA,
      smul_eq_mul]
