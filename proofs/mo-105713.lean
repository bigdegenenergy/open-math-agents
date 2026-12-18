import OMAStatements.S_mo_105713

open OMA.S_mo_105713 UpperHalfPlane MatrixGroups Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_105713.main) := by
  intro h
  let T : Module.End ℂ (ModularForm 𝒮ℒ 12) := 1
  have hT : IsHecke 12 1 T := by
    intro f m
    simp [T, Nat.divisors_one]
  have hs := h 12 1 (by decide) T hT
  have hd : Module.finrank ℂ (ModularForm 𝒮ℒ 12) = 2 := by
    apply Module.finrank_eq_of_rank_eq
    simpa [Nat.ModEq] using ModularForm.dimension_level_one 12 (by decide)
  change (1 : Module.End ℂ (ModularForm 𝒮ℒ 12)).charpoly.Separable at hs
  rw [LinearMap.charpoly_one, hd, pow_two] at hs
  apply Polynomial.not_isUnit_X_sub_C (R := ℂ) 1
  rw [Polynomial.C_1]
  exact Polynomial.isUnit_of_self_mul_dvd_separable hs (dvd_refl _)
