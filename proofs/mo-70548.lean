import OMAStatements.S_mo_70548

open OMA.S_mo_70548

namespace OMA.P_mo_70548

def squareIter (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n + 1 => squareIter x n ^ 2

theorem squareIter_eq (x n : ℕ) : squareIter x n = x ^ (2 ^ n) := by
  induction n with
  | zero => simp [squareIter]
  | succ n ih => rw [squareIter, ih, ← pow_mul, pow_succ (2 : ℕ)]

theorem dvd_of_le {m n : ℕ} (h : m ≤ n) : a m ∣ a n := by
  unfold a
  exact Nat.dvd_gcd
    ((Nat.gcd_dvd_left ..).trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (pow_dvd_pow 2 h)))
    ((Nat.gcd_dvd_right ..).trans (Nat.pow_sub_one_dvd_pow_sub_one 3 (pow_dvd_pow 2 h)))

set_option maxHeartbeats 0 in
theorem endpoints (n : ℕ) (h : n = 20 ∨ n = 24) :
    a n = 5 * 17 * 257 * 65537 * 13631489 := by
  unfold a
  rw [← squareIter_eq, ← squareIter_eq]
  rcases h with rfl | rfl <;> decide +kernel

end OMA.P_mo_70548

open OMA.P_mo_70548

theorem OMA.solution : type_of% @OMA.S_mo_70548.main := by
  intro n hn
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
  apply Nat.dvd_antisymm
  · simpa only [endpoints 24 (Or.inr rfl)] using dvd_of_le hu
  · simpa only [endpoints 20 (Or.inl rfl)] using dvd_of_le hl
