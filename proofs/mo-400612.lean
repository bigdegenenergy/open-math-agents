import OMAStatements.S_mo_400612

open OMA.S_mo_400612

namespace OMA.P_mo_400612

set_option maxHeartbeats 4000000 in
theorem bounded_check :
    ∀ n m : Fin 26, 2 ≤ n.val → 1 ≤ m.val → m.val ≤ n.val →
      (3 ^ m.val - 1) % (2 ^ n.val - 1) ≠ 0 := by
  decide +kernel

end OMA.P_mo_400612

theorem OMA.solution : type_of% @OMA.S_mo_400612.main := by
  intro n m hn hnMax hm hd
  by_contra h
  have hmn : m ≤ n := Nat.le_of_not_gt h
  have hnBound : n < 26 := by omega
  have hmBound : m < 26 := by omega
  exact OMA.P_mo_400612.bounded_check ⟨n, hnBound⟩ ⟨m, hmBound⟩ hn hm hmn
    (Nat.mod_eq_zero_of_dvd hd)
