import OMAStatements.S_mo_462557

open OMA.S_mo_462557

namespace OMA.P_mo_462557

def vertices : Fin 7 → Point :=
  ![(-1, -1, -1), (1/2, 1/2, 2), (-1, 2, -1), (2, -1, 2),
    (1/2, 1/2, -1), (2, 2, 2), (-1, -1, -1)]

end OMA.P_mo_462557

open OMA.P_mo_462557

theorem OMA.solution : type_of% @OMA.S_mo_462557.main := by
  refine ⟨vertices, rfl, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [vertices, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [vertices, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] <;> decide
  · intro x y z
    fin_cases x <;> fin_cases y <;> fin_cases z
    · exact ⟨5, 2/3, by norm_num [pointOn, vertices, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]⟩
    · exact ⟨0, 2/3, by norm_num [pointOn, vertices, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]⟩
    · exact ⟨2, 1/3, by norm_num [pointOn, vertices, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]⟩
    · exact ⟨1, 1/3, by norm_num [pointOn, vertices, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]⟩
    · exact ⟨3, 2/3, by norm_num [pointOn, vertices, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]⟩
    · exact ⟨2, 2/3, by norm_num [pointOn, vertices, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]⟩
    · exact ⟨4, 1/3, by norm_num [pointOn, vertices, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]⟩
    · exact ⟨5, 1/3, by norm_num [pointOn, vertices, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]⟩
