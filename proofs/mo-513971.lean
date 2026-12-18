import OMAStatements.S_mo_513971

open OMA.S_mo_513971

namespace OMA.P_mo_513971

private theorem rows_eq (A : Fin 3 → Fin 3 → Bool) :
    toRows A = [[A 0 0, A 0 1, A 0 2], [A 1 0, A 1 1, A 1 2], [A 2 0, A 2 1, A 2 2]] := by
  simp [toRows, List.ofFn_succ]

set_option maxHeartbeats 4000000 in
private theorem all_stable :
    ∀ a b c d e f g h i : Bool, Stable (iter 3 [[a, b, c], [d, e, f], [g, h, i]]) := by
  decide +kernel

end OMA.P_mo_513971

theorem OMA.solution : type_of% @OMA.S_mo_513971.main := by
  constructor
  · intro A
    rw [OMA.P_mo_513971.rows_eq]
    exact OMA.P_mo_513971.all_stable _ _ _ _ _ _ _ _ _
  · refine ⟨![![false, true, false], ![true, false, true], ![true, true, false]], ?_⟩
    intro t hlo hhi
    have ht : t = 1 ∨ t = 2 := by omega
    rcases ht with rfl | rfl
    all_goals
      rw [OMA.P_mo_513971.rows_eq]
      decide +kernel
