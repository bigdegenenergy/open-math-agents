import OMAStatements.S_mo_381308

open OMA.S_mo_381308

theorem OMA.solution : type_of% @OMA.S_mo_381308.main := by
  intro m n h
  change ⌊(m : ℝ) + Real.sqrt m⌋₊ < ⌊(n : ℝ) + Real.sqrt n⌋₊
  rw [add_comm (m : ℝ), add_comm (n : ℝ),
    Nat.floor_add_natCast (Real.sqrt_nonneg (m : ℝ)),
    Nat.floor_add_natCast (Real.sqrt_nonneg (n : ℝ))]
  have hs : ⌊Real.sqrt (m : ℝ)⌋₊ ≤ ⌊Real.sqrt (n : ℝ)⌋₊ :=
    Nat.floor_mono (Real.sqrt_le_sqrt (by exact_mod_cast (le_of_lt h)))
  omega
