import OMAStatements.S_mo_107779

open OMA.S_mo_107779

theorem OMA.solution : type_of% @OMA.S_mo_107779.main := by
  constructor
  · intro x
    change Int.fract (x + 1) - (1 / 2 : ℝ) = Int.fract x - 1 / 2
    rw [Int.fract_add_one]
  · intro x
    rw [abs_le]
    have h₀ := Int.fract_nonneg x
    have h₁ := Int.fract_lt_one x
    constructor <;> linarith
