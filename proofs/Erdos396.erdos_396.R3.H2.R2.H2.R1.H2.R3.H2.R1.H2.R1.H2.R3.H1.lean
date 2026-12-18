import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R3
import Mathlib

/-! Write `m = p * k` with `k ≠ 0`; then `m / p = k` and `v_p(p * k) = v_p(p) + v_p(k) = 1 + v_p(k)`. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R3.H1 := by
  intro m p hp hd hm
  obtain ⟨k, rfl⟩ := hd
  have hp0 : p ≠ 0 := hp.ne_zero
  have hk : k ≠ 0 := by
    rintro rfl
    exact hm (Nat.mul_zero p)
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hp0), padicValNat.mul hp0 hk,
    padicValNat.self hp.one_lt, Nat.add_comm]
