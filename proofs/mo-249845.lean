import OMAStatements.S_mo_249845

open OMA.S_mo_249845

namespace OMA.P_mo_249845

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma tangentRootCount : Fintype.card {r : E7Root // tangentRoot r} = 64 := by
  decide

lemma eviDimension : Module.finrank ℂ EVIComplexTangent = 64 := by
  rw [Module.finrank_fintype_fun_eq_card, tangentRootCount]

end OMA.P_mo_249845

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249845.main) := by
  change Module.finrank ℂ EVIComplexTangent ≠ 32
  rw [OMA.P_mo_249845.eviDimension]
  decide
