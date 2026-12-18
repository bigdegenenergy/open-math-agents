import OMAStatements.S_mo_358583

open OMA.S_mo_358583

namespace OMA.P_mo_358583

private theorem residue_square (r : ℕ) (hr : r < 24)
    (h2 : r % 2 ≠ 0) (h3 : r % 3 ≠ 0) : (r * r) % 24 = 1 := by
  interval_cases r <;> norm_num at *

end OMA.P_mo_358583

theorem OMA.solution : type_of% @OMA.S_mo_358583.main := by
  intro p hp hp5
  dsimp only
  let r := p % 24
  let q := p / 24
  let a := (p ^ 2 - 1) / 24
  let x := a - p * q
  change 1 ≤ x ∧ x ≤ p - 1 ∧ p ∣ 24 * x + 1 ∧
    ∀ y : ℕ, 1 ≤ y → y < x → ¬ p ∣ 24 * y + 1
  have h2 : ¬ 2 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 2 h with h | h <;> omega
  have h3 : ¬ 3 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  have hm2 := mt Nat.dvd_of_mod_eq_zero h2
  have hm3 := mt Nat.dvd_of_mod_eq_zero h3
  have hr : r < 24 := Nat.mod_lt _ (by decide)
  have hqr : r + 24 * q = p := Nat.mod_add_div p 24
  have hr2 : r % 2 ≠ 0 := by omega
  have hr3 : r % 3 ≠ 0 := by omega
  have hsq : p ^ 2 % 24 = 1 := by
    rw [pow_two, Nat.mul_mod]
    exact OMA.P_mo_358583.residue_square r hr hr2 hr3
  have hab : 24 * a + 1 = p ^ 2 := by
    dsimp [a]
    omega
  have hsplit : p ^ 2 = p * r + 24 * (p * q) := calc
    p ^ 2 = p * (r + 24 * q) := by rw [hqr, pow_two]
    _ = p * r + 24 * (p * q) := by ring
  have hx : 24 * x + 1 = p * r := by
    dsimp [x]
    omega
  have hrpos : 1 ≤ r := by omega
  have hlo : p ≤ p * r := by simpa using Nat.mul_le_mul_left p hrpos
  have hhi : p * r < 24 * p := by
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hr (show 0 < p by omega)
  have hxp : x < p := by omega
  have hd : p ∣ 24 * x + 1 := ⟨r, hx⟩
  refine ⟨by omega, by omega, hd, ?_⟩
  intro y hy hyx hdy
  have hdiff : p ∣ 24 * (x - y) := by
    have h := Nat.dvd_sub hd hdy
    rw [Nat.mul_sub]
    convert h using 1 <;> omega
  have hn2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hn3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hn24 : ¬ p ∣ 24 := by
    change ¬ p ∣ 2 * (2 * (2 * 3))
    simp only [hp.dvd_mul, hn2, hn3, false_or, not_false_eq_true]
  have hpd : p ∣ x - y := ((hp.dvd_mul).mp hdiff).resolve_left hn24
  have := Nat.le_of_dvd (show 0 < x - y by omega) hpd
  omega
