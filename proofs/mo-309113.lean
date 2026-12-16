import OMAStatements.S_mo_309113
import Mathlib.Tactic

open OMA.S_mo_309113

namespace OMA.P_mo_309113

theorem perv_le (p : Nat → Nat) (hp : IsPerversity p) : ∀ k : Nat, 2 ≤ k → p k ≤ k - 2 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp [hp.1]
  | succ k hk ih =>
    have := (hp.2 k hk).2
    omega

theorem dual_perv (p : Nat → Nat) (hp : IsPerversity p) : IsPerversity (dualPerv p) := by
  refine ⟨?_, ?_⟩
  · simp [dualPerv, hp.1]
  · intro k hk
    have h1 := hp.2 k hk
    have h2 := perv_le p hp k hk
    unfold dualPerv
    omega

end OMA.P_mo_309113

open OMA.P_mo_309113

theorem OMA.solution : type_of% @OMA.S_mo_309113.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i x h
    fin_cases i <;> fin_cases x <;> simp_all [cwNotStratified]
  · intro h
    have := h 1 0 ⟨0, by simp [cwNotStratified], by simp [cwNotStratified]⟩ 1
      (by simp [cwNotStratified])
    simp [cwNotStratified] at this
  · intro p hp
    have hle := perv_le p hp
    refine ⟨hle, dual_perv p hp, ?_, ?_⟩
    · intro k hk
      have := hle k hk
      unfold dualPerv
      omega
    · intro k hk
      have := hle k hk
      unfold dualPerv
      omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨rfl, fun k _ => by simp [zeroPerv]⟩
    · refine ⟨rfl, fun k hk => ?_⟩
      unfold topPerv
      omega
    · refine ⟨rfl, fun k hk => ?_⟩
      unfold lowerMidPerv
      omega
    · refine ⟨rfl, fun k hk => ?_⟩
      unfold upperMidPerv
      omega
    · intro k hk
      simp [dualPerv, zeroPerv, topPerv]
    · intro k hk
      unfold dualPerv lowerMidPerv upperMidPerv
      omega
  · intro n p b hn hp hb i hi
    have hpn := perv_le p hp n hn
    have key : ∀ j k : Nat, j ≤ n - 1 → k = n - 1 - j → b j = b k := by
      intro j k hj hk
      subst hk
      exact hb j hj
    unfold ihSuspBetti dualPerv
    simp only
    split_ifs <;> first | rfl | omega | (apply key <;> omega)
  · refine ⟨by decide, ?_⟩
    intro i hi
    interval_cases i <;> decide
