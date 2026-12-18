import OMAStatements.S_mo_117562

open OMA.S_mo_117562

namespace OMA.P_mo_117562

instance (n : ℕ) (s t : Equiv.Perm (Fin n)) : Decidable (Adj n s t) := by
  unfold Adj
  infer_instance

end OMA.P_mo_117562

theorem OMA.solution : type_of% @OMA.S_mo_117562.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals decide +kernel
