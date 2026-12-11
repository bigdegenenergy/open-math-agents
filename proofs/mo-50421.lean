import OMAStatements.S_mo_50421

open OMA.S_mo_50421

theorem OMA.solution : type_of% @OMA.S_mo_50421.main := by
  classical
  intro satisfies
  let f (i : ℕ) : ℝ :=
    if h : ∃ b, satisfies i b then (Classical.choose h).val 0 else 0
  have hn := not_surjective_countable_uncountable f
  simp only [Function.Surjective, not_forall] at hn
  obtain ⟨x, hx⟩ := hn
  let a : ConvergentSeries := ⟨fun n => if n = 0 then x else 0, by
    refine ⟨1, zero_lt_one, summable_of_ne_finset_zero (s := {0}) ?_⟩
    intro n hn
    have hn0 : n ≠ 0 := fun h => hn (by simp [h])
    simp [hn0]⟩
  refine ⟨a, ?_⟩
  intro i h
  have hi : ∃ b, satisfies i b := ⟨a, h.1⟩
  apply hx
  refine ⟨i, ?_⟩
  simp only [f, dif_pos hi]
  simpa [a] using congrArg (fun b : ConvergentSeries => b.val 0)
    (h.2 _ (Classical.choose_spec hi))
