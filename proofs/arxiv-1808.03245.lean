import OMAStatements.S_arxiv_1808_03245

open OMA.S_arxiv_1808_03245
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_03245.main := by
  intro r n _ _ B _ hB c
  by_cases hc : c = 0
  · rw [if_pos hc]
    subst c
    simp [Fintype.card_pi_const, ZMod.card]
  · rw [if_neg hc]
    let ψ : AddChar (Fin n → ZMod r) ℂ :=
      ZMod.stdAddChar.compAddMonoidHom (B c).toAddMonoidHom
    change (∑ x, ψ x) = 0
    apply AddChar.sum_eq_zero_of_ne_one
    intro hψ
    apply hc
    refine hB.1 c (fun x => ZMod.injective_stdAddChar ?_)
    calc
      ZMod.stdAddChar (B c x) = ψ x := rfl
      _ = 1 := congrArg (fun χ : AddChar (Fin n → ZMod r) ℂ => χ x) hψ
      _ = ZMod.stdAddChar 0 := (AddChar.map_zero_eq_one _).symm
