import OMAReductions.R_mse_1148543_R1

-- Credit: @bigdegenenergy

private theorem residue {p : ℕ} (hp : p.Prime) (hp' : (p + 2).Prime)
    (hs : 12 < p + (p + 2)) : p = 6 * (p / 6) + 5 := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h₀ : ¬ 3 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  have h₂ : ¬ 3 ∣ (p + 2) := fun h => by
    rcases hp'.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  have hodd' : p % 6 % 2 = 1 := by
    rwa [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)]
  have hmod : p % 6 = 1 ∨ p % 6 = 3 ∨ p % 6 = 5 := by omega
  have hadd := Nat.mod_add_div p 6
  rcases hmod with h | h | h
  · exact (h₂ ⟨2 * (p / 6) + 1, by omega⟩).elim
  · exact (h₀ ⟨2 * (p / 6) + 1, by omega⟩).elim
  · omega

-- Trial division by the integers from 2 to the square root, inclusive.
private def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt - 1)).all (fun i => decide (n % (i + 2) ≠ 0))

private theorem primeTest_spec {n : ℕ} : primeTest n = true ↔ n.Prime := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun m hm hs hd => ?_⟩
    have hi : m - 2 < n.sqrt - 1 := by omega
    have he : m - 2 + 2 = m := by omega
    exact h (m - 2) hi (by rw [he]; exact Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun i hi hz => ?_⟩
    exact h (i + 2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hz)

private def alternative (p q : ℕ) : Bool :=
  let r := p + (p + 2) - q
  primeTest q && primeTest r && decide (q < r) && decide (q ≠ p)

private def test (p : ℕ) : Bool :=
  if primeTest p && primeTest (p + 2) && decide (12 < p + (p + 2)) then
    [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].any (alternative p)
  else true

-- Check the 6n+5 candidates in blocks of 100 values of n.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem block (a : ℕ) (ha : a < 17) :
    (List.range 100).all (fun b => test (6 * (100 * a + b) + 5)) = true := by
  interval_cases a <;> decide +kernel

theorem OMA.solution : OMA.R_mse_1148543_R1.H1 := by
  intro p hb hp hp' hs
  let n := p / 6
  have he : p = 6 * n + 5 := residue hp hp' hs
  have ha : n / 100 < 17 := by omega
  have ht := List.all_eq_true.mp (block (n / 100) ha) (n % 100)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change test (6 * (100 * (n / 100) + n % 100) + 5) = true at ht
  rw [Nat.div_add_mod, ← he] at ht
  simp only [test, primeTest_spec.mpr hp, primeTest_spec.mpr hp',
    decide_eq_true hs, Bool.and_self, if_true] at ht
  obtain ⟨q, _, hq⟩ := List.any_eq_true.mp ht
  simp only [alternative, Bool.and_eq_true, primeTest_spec, decide_eq_true_eq] at hq
  rcases hq with ⟨⟨⟨hq, hr⟩, hlt⟩, hne⟩
  exact ⟨q, p + (p + 2) - q, hq, hr, hlt, by omega, hne⟩
