import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4
import Mathlib

/-!
Kummer/Legendre: `(p - 1) * v_p (choose (n + n) n) = s(n) + s(n) - s(n + n)` with `s` the base-`p`
digit sum. If `p ∣ centralBinom n` then `v_p ≥ 1`, so the right side is at least `p - 1 ≥ 1`,
which gives `s(2n) < 2 * s(n)`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4.H1 := by
  intro p n hp hdvd
  have := Fact.mk hp
  have hK := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := n) (n := n)
  rw [Nat.centralBinom_eq_two_mul_choose] at hdvd
  rw [show n + n = 2 * n by ring] at hK
  have hne : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hv : 1 ≤ padicValNat p ((2 * n).choose n) :=
    one_le_padicValNat_of_dvd hne hdvd
  have hp2 := hp.two_le
  have h1 : 1 ≤ (p - 1) * padicValNat p ((2 * n).choose n) := by
    calc 1 ≤ (p - 1) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hv
  rw [hK] at h1
  omega
