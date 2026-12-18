import OMAStatements.S_mo_446144

open OMA.S_mo_446144

theorem OMA.solution : type_of% @OMA.S_mo_446144.main := by
  intro R _ f g hf hg
  rcases hf with ⟨hf_nonneg, hf_zero, hf_add, hf_mul⟩
  rcases hg with ⟨hg_nonneg, hg_zero, hg_add, hg_mul⟩
  refine ⟨fun x => add_nonneg (hf_nonneg x) (hg_nonneg x), ?_, ?_, ?_⟩
  · intro x
    change f x + g x = 0 ↔ x = 0
    constructor
    · intro h
      apply (hf_zero x).mp
      linarith [hf_nonneg x, hg_nonneg x]
    · rintro rfl
      rw [(hf_zero 0).mpr rfl, (hg_zero 0).mpr rfl, add_zero]
  · intro x y
    change f (x + y) + g (x + y) ≤ (f x + g x) + (f y + g y)
    linarith [hf_add x y, hg_add x y]
  · intro x y
    change f (x * y) + g (x * y) ≤ (f x + g x) * (f y + g y)
    nlinarith [hf_mul x y, hg_mul x y,
      mul_nonneg (hf_nonneg x) (hg_nonneg y), mul_nonneg (hg_nonneg x) (hf_nonneg y)]
