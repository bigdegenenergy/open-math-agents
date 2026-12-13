import OMAStatements.S_mo_371570

open OMA.S_mo_371570

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371570.main) := by
  intro h
  have eq := h 1 1 [1] [2] (by decide) (by decide)
    (by simp) (by decide) (by decide)
  have bernoulliFour : bernoulli 4 = (-1 : ℚ) / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  norm_num [connectedGW, disconnectedGW, Finset.sum_range_succ, hookCharacterProduct,
    hookCoefficient, vacuumCoefficient, profileFactor, bernoulliFour, Nat.factorial] at eq
