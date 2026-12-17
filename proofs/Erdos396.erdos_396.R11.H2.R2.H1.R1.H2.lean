import OMAReductions.R_Erdos396_erdos_396_R11_H2_R2_H1_R1
import Mathlib

/-!
Kummer: `v_p (choose (n + n) n) = #{j ∈ [1, b) | p ^ j ≤ n % p ^ j + n % p ^ j}`.
If `p ∣ m` and `i < p`, then for `j ≥ 1` the residue `m % p ^ j` is a multiple of `p` below `p ^ j`,
so `m % p ^ j + i < p ^ j` and `(m + i) % p ^ j = m % p ^ j + i ≥ m % p ^ j`.
Every carry position for `m + m` is a carry position for `(m + i) + (m + i)`.
-/

namespace OMA.E396R11Proof

lemma mod_mono (m i p j : ℕ) (hp : p.Prime) (hpm : p ∣ m) (hi : i < p) (hj : 1 ≤ j) :
    m % p ^ j ≤ (m + i) % p ^ j := by
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have hpq : p ∣ p ^ j := dvd_pow_self p (by omega)
  have hile : i < p ^ j := lt_of_lt_of_le hi (Nat.le_of_dvd hq hpq)
  have hpr : p ∣ m % p ^ j := (Nat.dvd_mod_iff hpq).mpr hpm
  have hr : m % p ^ j < p ^ j := Nat.mod_lt _ hq
  have hle : m % p ^ j + p ≤ p ^ j := by
    obtain ⟨a, ha⟩ := hpr
    obtain ⟨b, hb⟩ := hpq
    rw [ha, hb] at hr ⊢
    have hab : a < b := Nat.lt_of_mul_lt_mul_left hr
    have h2 : p * (a + 1) ≤ p * b := Nat.mul_le_mul_left p hab
    nlinarith [h2]
  have hlt : m % p ^ j + i < p ^ j := by linarith
  rw [Nat.add_mod, Nat.mod_eq_of_lt hile, Nat.mod_eq_of_lt hlt]
  exact Nat.le_add_right _ _

end OMA.E396R11Proof

open OMA.E396R11Proof in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11_H2_R2_H1_R1.H2 := by
  intro m i p hp hpm hi
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose, two_mul, two_mul]
  have hb2 : Nat.log p ((m + i) + (m + i)) < Nat.log p ((m + i) + (m + i)) + 1 :=
    Nat.lt_succ_self _
  have hb1 : Nat.log p (m + m) < Nat.log p ((m + i) + (m + i)) + 1 :=
    lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb2
  rw [Nat.factorization_choose' hp hb1, Nat.factorization_choose' hp hb2]
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  refine ⟨hj.1, ?_⟩
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj.1).1
  have h := mod_mono m i p j hp hpm hi hj1
  linarith [hj.2]
