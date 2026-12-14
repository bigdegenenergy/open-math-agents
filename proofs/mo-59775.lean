import OMAStatements.S_mo_59775

open OMA.S_mo_59775

theorem OMA.solution : type_of% @OMA.S_mo_59775.main := by
  classical
  constructor
  · intro S
    let a : ℕ → Bool := fun n => if n ∈ S then true else false
    refine ⟨a, fun n _ => a n, fun _ _ => rfl, ?_⟩
    intro n x
    by_cases h : n ∈ S <;> simp [a, h]
  · intro f e
    refine ⟨e, ?_⟩
    cases f e e <;> simp
