import OMAStatements.S_mo_424726
import Mathlib.Tactic.Linarith

open OMA.S_mo_424726

namespace OMA.P_mo_424726

theorem eventually_lt {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    EventuallyLt (beattyFn r) (beattyFn s) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (s - r))
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hgap := (div_lt_iff₀ (sub_pos.mpr hrs)).mp (hN.trans hn')
  unfold beattyFn
  apply Nat.succ_le_iff.mp
  apply Nat.le_floor
  rw [Nat.cast_succ]
  have hfloor := Nat.floor_le (mul_nonneg hr (Nat.cast_nonneg n))
  linarith only [hfloor, hgap]

theorem ne_of_eventually_lt {f g : ℕ → ℕ} (h : EventuallyLt f g) : f ≠ g := by
  rintro rfl
  obtain ⟨N, hN⟩ := h
  exact (lt_irrefl _) (hN (N + 1) (Nat.lt_succ_self N))

end OMA.P_mo_424726

theorem OMA.solution : type_of% @OMA.S_mo_424726.main := by
  constructor
  · intro r s hr hrs
    exact OMA.P_mo_424726.eventually_lt hr hrs
  · intro r s hr hs h
    rcases lt_trichotomy r s with hrs | hrs | hsr
    · exact (OMA.P_mo_424726.ne_of_eventually_lt
        (OMA.P_mo_424726.eventually_lt hr hrs) h).elim
    · exact hrs
    · exact (OMA.P_mo_424726.ne_of_eventually_lt
        (OMA.P_mo_424726.eventually_lt hs hsr) h.symm).elim
