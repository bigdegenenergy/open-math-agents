import OMAStatements.S_wpc_local_langlands

open OMA.S_wpc_local_langlands

namespace OMA.P_wpc_local_langlands

def badModel : LocalLanglandsModel where
  Representation := ℕ
  Parameter := Unit
  componentCharacters := fun _ => Unit
  isIrreducibleSmooth := fun _ => True
  parameterMap := fun _ => ()
  isLParameter := fun _ => True
  lFunctionOfRepresentation := fun _ _ => 0
  lFunctionOfParameter := fun _ _ => 0
  epsilonFactorOfRepresentation := fun _ => 0
  epsilonFactorOfParameter := fun _ => 0

end OMA.P_wpc_local_langlands

theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_local_langlands.main) := by
  intro h
  have hf := (h OMA.P_wpc_local_langlands.badModel).1 ()
  have heq : {r : OMA.P_wpc_local_langlands.badModel.Representation |
      OMA.P_wpc_local_langlands.badModel.isIrreducibleSmooth r ∧
        OMA.P_wpc_local_langlands.badModel.parameterMap r = ()} = (Set.univ : Set ℕ) := by
    ext r
    simp [OMA.P_wpc_local_langlands.badModel]
  rw [heq] at hf
  exact Set.infinite_univ (α := ℕ) hf
