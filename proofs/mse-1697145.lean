import OMAStatements.S_mse_1697145

open OMA.S_mse_1697145

namespace OMA.P_mse_1697145

def divisor : Fin 7 → ℕ := ![3, 5, 7, 13, 19, 37, 73]

theorem divisor_data : ∀ i, 1 < divisor i ∧ divisor i ≤ 73 ∧
    (140100870 ≡ 0 [MOD divisor i]) ∧ (2 ^ 36 ≡ 1 [MOD divisor i]) := by
  decide +kernel

theorem cover : ∀ r : Fin 36, ∃ i : Fin 7,
    78557 * 2 ^ (r : ℕ) + 1 ≡ 0 [MOD divisor i] := by
  decide +kernel

end OMA.P_mse_1697145

open OMA.P_mse_1697145

theorem OMA.solution : type_of% @OMA.S_mse_1697145.main := by
  intro j
  constructor
  · refine ⟨39278 + 70050435 * j, ?_⟩
    unfold coefficient
    omega
  intro n hp
  obtain ⟨i, hi⟩ := cover ⟨n % 36, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hi₁, hi₂, hstep, hperiod⟩ := divisor_data i
  have hk : coefficient j ≡ 78557 [MOD divisor i] := by
    simpa [coefficient] using (hstep.mul_right j).add_left 78557
  have hn : 2 ^ n ≡ 2 ^ (n % 36) [MOD divisor i] := by
    have he : n % 36 + 36 * (n / 36) = n := Nat.mod_add_div n 36
    calc
      2 ^ n = 2 ^ (n % 36) * (2 ^ 36) ^ (n / 36) := by
        rw [← pow_mul, ← pow_add, he]
      _ ≡ 2 ^ (n % 36) [MOD divisor i] := by
        simpa using (hperiod.pow (n / 36)).mul_left (2 ^ (n % 36))
  have hd : divisor i ∣ coefficient j * 2 ^ n + 1 :=
    Nat.modEq_zero_iff_dvd.mp (((hk.mul hn).add_right 1).trans hi)
  have hle : coefficient j ≤ coefficient j * 2 ^ n :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hbase : 78557 ≤ coefficient j := by unfold coefficient; omega
  rcases hp.eq_one_or_self_of_dvd _ hd with h | h <;> omega
