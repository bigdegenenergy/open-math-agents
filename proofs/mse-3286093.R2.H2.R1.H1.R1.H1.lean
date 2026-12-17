import OMAReductions.R_mse_3286093_R2_H2_R1_H1_R1
import Mathlib

/-! Finite even box for `mse-3286093.R2.H2.R1.H1.R1.H1`.

Write `m = 2 * k`. From `2 ^ (2 * k) ∣ b ^ 2` we get `2 ^ k ∣ b`, so `b = 2 ^ k * t`.
The bounds `m < 24`, `n < 5 * m` and `b ≤ m * n` give `k < 12`, `n < 10 * k` and
`t ≤ 2 * k * n / 2 ^ k`. A kernel-evaluated Boolean checker covers this box (2,807 triples). -/

namespace OMA.P_mse_3286093_R2_H2_R1_H1_R1_H1

open OMA.S_mse_3286093

/-- The box checker. -/
def chk : Bool :=
  (List.range 12).all fun k =>
    (List.range (10 * k)).all fun n =>
      (List.range (2 * k * n / 2 ^ k + 1)).all fun t =>
        !(decide (2 ≤ k) && decide (2 * k ≤ n) && decide (n < 2 ^ k * t)) ||
          (L 2 (2 ^ k * t) != L (2 * k) n)

theorem chk_true : chk = true := by decide +kernel

theorem chk_spec {k n t : ℕ} (hk2 : 2 ≤ k) (hk : k < 12) (hn : n < 10 * k)
    (hkn : 2 * k ≤ n) (ht : t < 2 * k * n / 2 ^ k + 1) (hnt : n < 2 ^ k * t) :
    L 2 (2 ^ k * t) ≠ L (2 * k) n := by
  have h := chk_true
  simp only [chk, List.all_eq_true, List.mem_range] at h
  have h1 := h k hk n hn t ht
  simp only [hk2, hkn, hnt, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    bne_iff_ne, ne_eq] at h1
  exact h1

end OMA.P_mse_3286093_R2_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mse_3286093_R2_H2_R1_H1_R1.H1 := by
  intro m n b hm hm24 hmn hn5 hnb hbmn h2m _h2n _h2b hdvd
  obtain ⟨k, rfl⟩ := h2m
  have hpow : (2 ^ k) ^ 2 ∣ b ^ 2 := by
    rw [← pow_mul, mul_comm k 2]
    exact hdvd
  have hkb : 2 ^ k ∣ b := (Nat.pow_dvd_pow_iff (by norm_num)).mp hpow
  obtain ⟨t, rfl⟩ := hkb
  have hpos : 0 < 2 ^ k := by positivity
  have ht : t ≤ 2 * k * n / 2 ^ k := by
    rw [Nat.le_div_iff_mul_le hpos, mul_comm]
    exact hbmn
  exact OMA.P_mse_3286093_R2_H2_R1_H1_R1_H1.chk_spec (by omega) (by omega) (by omega)
    hmn (by omega) hnb
