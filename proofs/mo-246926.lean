import OMAStatements.S_mo_246926

open OMA.S_mo_246926

theorem OMA.solution : type_of% @OMA.S_mo_246926.main := by
  have collision (x : ℂ) (r : ℝ) (h : ‖x‖ < r) :
      ¬ Function.Injective (orbitMap x r) := by
    intro hinj
    let z : normalDisk x r :=
      ⟨0, ⟨⟨0, zero_smul ℝ x⟩, by simpa using h⟩⟩
    have heq : orbitMap x r (-(1 : Circle), z) = orbitMap x r (1, z) := by
      simp [orbitMap, z]
    exact Circle.neg_ne_self 1 (congrArg Prod.fst (hinj heq))
  constructor
  · intro x r _ hinj
    exact le_of_not_gt fun h => collision x r h hinj
  · intro r hr
    refine ⟨((r / 2 : ℝ) : ℂ), Complex.ofReal_ne_zero.mpr (by positivity), ?_⟩
    apply collision
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
