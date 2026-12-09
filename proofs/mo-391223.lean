import OMAStatements.S_mo_391223

open OMA.S_mo_391223

namespace OMA.P_mo_391223

lemma plog_ne : plog 2 5 2 ≠ 0 := by
  norm_num [plog, plogSum, Finset.sum_range_succ]

lemma plog_one : plog 2 1 2 = 0 := by
  norm_num [plog, plogSum, Finset.sum_range_succ]

end OMA.P_mo_391223

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391223.main) := by
  intro h
  have key := h 2 Nat.prime_two 2 5 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) OMA.P_mo_391223.plog_ne
  have hA : (5 ^ 1 : ℕ) % 2 ^ 2 = 1 := by norm_num
  rw [hA] at key
  have hd : dlog 2 5 1 2 = 0 := by
    simp [dlog, OMA.P_mo_391223.plog_one]
  rw [hd] at key
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : padicNorm 2 ((0 : ℚ) - ((1 : ℕ) : ℚ)) = 1 := by
    rw [show ((0 : ℚ) - ((1 : ℕ) : ℚ)) = -1 by norm_num, padicNorm.neg, padicNorm.one]
  have h2 : padicNorm 2 (((2 : ℕ) : ℚ) ^ (2 - 1)) = 1 / 2 := by
    rw [show ((2 : ℕ) : ℚ) ^ (2 - 1) = ((2 : ℕ) : ℚ) by norm_num,
      padicNorm.padicNorm_p_of_prime]
    norm_num
  rw [h1, h2] at key
  norm_num at key
