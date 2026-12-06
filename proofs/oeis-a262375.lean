import OMAStatements.S_oeis_a262375

open OMA.S_oeis_a262375

namespace OMA.P_oeis_a262375

lemma prime_2 : Nat.Prime 2 := by norm_num
lemma prime_3 : Nat.Prime 3 := by norm_num
lemma prime_5 : Nat.Prime 5 := by norm_num
lemma prime_7 : Nat.Prime 7 := by norm_num
lemma prime_11 : Nat.Prime 11 := by norm_num
lemma prime_47 : Nat.Prime 47 := by norm_num
lemma prime_157 : Nat.Prime 157 := by norm_num
lemma prime_8219 : Nat.Prime 8219 := by norm_num
lemma prime_9181 : Nat.Prime 9181 := by norm_num
lemma prime_13469 : Nat.Prime 13469 := by norm_num
lemma prime_223837 : Nat.Prime 223837 := by norm_num

lemma prime_61651424911 : Nat.Prime 61651424911 := by
  apply lucas_primality 61651424911 (3 : ZMod 61651424911)
  · reduce_mod_char
  · intro q hq hd
    have hf : 61651424911 - 1 = (2 * (3 * (5 * (9181 * (223837)))) : ℕ) := by norm_num
    rw [hf] at hd
    simp only [Nat.Prime.dvd_mul hq, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_9181, Nat.prime_dvd_prime_iff_eq hq prime_223837] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

lemma prime_1006381284177809 : Nat.Prime 1006381284177809 := by
  apply lucas_primality 1006381284177809 (3 : ZMod 1006381284177809)
  · reduce_mod_char
  · intro q hq hd
    have hf : 1006381284177809 - 1 = (2 * (2 * (2 * (2 * (7 * (11 * (47 * (157 * (13469 * (8219))))))))) : ℕ) := by norm_num
    rw [hf] at hd
    simp only [Nat.Prime.dvd_mul hq, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_47, Nat.prime_dvd_prime_iff_eq hq prime_157, Nat.prime_dvd_prime_iff_eq hq prime_13469, Nat.prime_dvd_prime_iff_eq hq prime_8219] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

lemma fac25 : value 25 = 61651424911 * 1006381284177809 := by
  norm_num [value, Nat.factorial]

lemma record25 : 61651424911 ≤ term 25 := by
  unfold term
  rw [fac25]
  apply (Nat.le_minFac.mpr ?_).resolve_left (by norm_num)
  intro q hq hd
  rcases (hq.dvd_mul.mp hd) with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_61651424911).mp h]
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_1006381284177809).mp h]
    norm_num

lemma previous (k : ℕ) (hk : k < 25) : term k ≤ 61651424911 := by
  unfold term
  interval_cases k
  · apply (Nat.minFac_le (by norm_num [value, Nat.factorial])).trans
    norm_num [value, Nat.factorial]
  · apply (Nat.minFac_le (by norm_num [value, Nat.factorial])).trans
    norm_num [value, Nat.factorial]
  · apply (Nat.minFac_le (by norm_num [value, Nat.factorial])).trans
    norm_num [value, Nat.factorial]
  · apply (Nat.minFac_le (by norm_num [value, Nat.factorial])).trans
    norm_num [value, Nat.factorial]
  · apply (Nat.minFac_le (by norm_num [value, Nat.factorial])).trans
    norm_num [value, Nat.factorial]
  · apply (Nat.minFac_le (by norm_num [value, Nat.factorial])).trans
    norm_num [value, Nat.factorial]
  · apply (Nat.minFac_le (by norm_num [value, Nat.factorial])).trans
    norm_num [value, Nat.factorial]
  · apply (Nat.minFac_le (by norm_num [value, Nat.factorial])).trans
    norm_num [value, Nat.factorial]
  · apply (Nat.minFac_le (by norm_num [value, Nat.factorial])).trans
    norm_num [value, Nat.factorial]
  · apply (Nat.minFac_le (by norm_num [value, Nat.factorial])).trans
    norm_num [value, Nat.factorial]
  · apply (Nat.minFac_le (by norm_num [value, Nat.factorial])).trans
    norm_num [value, Nat.factorial]
  · apply (Nat.minFac_le (by norm_num [value, Nat.factorial])).trans
    norm_num [value, Nat.factorial]
  · apply (Nat.minFac_le_of_dvd (m := 73) (by norm_num) (by norm_num [value, Nat.factorial])).trans
    norm_num
  · apply (Nat.minFac_le_of_dvd (m := 47) (by norm_num) (by norm_num [value, Nat.factorial])).trans
    norm_num
  · apply (Nat.minFac_le_of_dvd (m := 61) (by norm_num) (by norm_num [value, Nat.factorial])).trans
    norm_num
  · apply (Nat.minFac_le_of_dvd (m := 4993) (by norm_num) (by norm_num [value, Nat.factorial])).trans
    norm_num
  · apply (Nat.minFac_le_of_dvd (m := 43) (by norm_num) (by norm_num [value, Nat.factorial])).trans
    norm_num
  · apply (Nat.minFac_le_of_dvd (m := 455999) (by norm_num) (by norm_num [value, Nat.factorial])).trans
    norm_num
  · apply (Nat.minFac_le_of_dvd (m := 409) (by norm_num) (by norm_num [value, Nat.factorial])).trans
    norm_num
  · apply (Nat.minFac_le_of_dvd (m := 1562713) (by norm_num) (by norm_num [value, Nat.factorial])).trans
    norm_num
  · apply (Nat.minFac_le_of_dvd (m := 1249) (by norm_num) (by norm_num [value, Nat.factorial])).trans
    norm_num
  · apply (Nat.minFac_le_of_dvd (m := 59) (by norm_num) (by norm_num [value, Nat.factorial])).trans
    norm_num
  · apply (Nat.minFac_le_of_dvd (m := 50207) (by norm_num) (by norm_num [value, Nat.factorial])).trans
    norm_num
  · apply (Nat.minFac_le_of_dvd (m := 29) (by norm_num) (by norm_num [value, Nat.factorial])).trans
    norm_num
  · apply (Nat.minFac_le_of_dvd (m := 71) (by norm_num) (by norm_num [value, Nat.factorial])).trans
    norm_num

end OMA.P_oeis_a262375

open OMA.P_oeis_a262375

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a262375.main) := by
  intro h
  have hp := (h 25).mp (fun k hk => (previous k hk).trans record25)
  rw [fac25] at hp
  exact Nat.not_prime_of_dvd_of_lt (m := 61651424911) (by norm_num) (by norm_num) (by norm_num) hp
