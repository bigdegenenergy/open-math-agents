import OMAStatements.S_mo_288933

open OMA.S_mo_288933

namespace OMA.P_mo_288933

lemma notCounts (n : ℕ) (hn : 5 ≤ n) (d : ℕ) : ¬ Counts (S n) d := by
  rintro ⟨e⟩
  haveI : Finite (S n) := Finite.of_equiv _ e.symm
  let f : ℕ → S n := fun i =>
    ⟨Formula.all i (.eq (.var i) (.var i)), by
      refine ⟨?_, ?_⟩
      · simp [Formula.free, Term.free]
      · simp only [Formula.length, Term.length]
        omega⟩
  have hf : Function.Injective f := by
    intro i j h
    have h2 := congrArg Subtype.val h
    simp only [f, Formula.all.injEq] at h2
    exact h2.1
  haveI := Finite.of_injective f hf
  exact not_finite ℕ

end OMA.P_mo_288933

theorem OMA.solution : type_of% @OMA.S_mo_288933.main := by
  intro I E n hn
  refine ⟨?_, ?_⟩
  · rintro ⟨x, a, d, -, hd, -⟩
    exact OMA.P_mo_288933.notCounts n hn d hd
  · rintro ⟨x, a, b, d, -, -, hd, -⟩
    exact OMA.P_mo_288933.notCounts n hn d hd
