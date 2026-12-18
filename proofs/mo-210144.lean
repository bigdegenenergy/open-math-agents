import OMAStatements.S_mo_210144

open OMA.S_mo_210144

theorem OMA.solution : type_of% @OMA.S_mo_210144.main := by
  have hlcm : (Finset.Icc 1 4).lcm id = 12 := by decide +kernel
  ext q
  change (q.Prime ∧ ∃ d : ℕ, d ∣ (Finset.Icc 1 4).lcm id ∧ q = 1 + d) ↔
    q ∈ ({2, 3, 5, 7, 13} : Finset ℕ)
  rw [hlcm]
  constructor
  · rintro ⟨hp, d, hd, rfl⟩
    have hle : d ≤ 12 := Nat.le_of_dvd (by decide) hd
    revert hp hd
    interval_cases d <;> decide +kernel
  · intro hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    refine ⟨?_, q - 1, ?_, ?_⟩ <;>
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
