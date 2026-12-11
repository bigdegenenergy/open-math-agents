import OMAStatements.S_mo_86617

open OMA.S_mo_86617

theorem OMA.solution : type_of% @OMA.S_mo_86617.main := by
  refine ⟨(fun a b c d => if (a, b, c, d) = (0, 1, 0, 1) then 1 else 0),
    (fun a b c d => if (a, b, c, d) = (1, 0, 0, 1) then 1 else 0),
    (fun a b c d => if (a, b, c, d) = (0, 0, 1, 0) then 1 else 0),
    (fun a b c d => if (a, b, c, d) = (0, 0, 1, 0) then 1 else 0), ?_⟩
  intro heq
  have hat := congrArg (fun F : SquareFunction => F 0 0 0 0) heq
  norm_num [horizontal, vertical, Fin.sum_univ_two] at hat
