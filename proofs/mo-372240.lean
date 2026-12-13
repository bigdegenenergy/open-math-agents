import OMAStatements.S_mo_372240

open OMA.S_mo_372240

namespace OMA.P_mo_372240
end OMA.P_mo_372240

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372240.main) := by
  rintro ⟨e, a, b, k, _, hk, hper, hmin⟩
  have h0 : IsPeriodOn e 0 (Set.Icc a b) := by
    intro x hx
    rcases hper x hx with ⟨y, _, hy1⟩
    exact ⟨y, hy1, hy1⟩
  have hk0 : k ≤ 0 := hmin 0 h0
  omega
