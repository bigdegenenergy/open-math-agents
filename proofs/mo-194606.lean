import OMAStatements.S_mo_194606

open OMA.S_mo_194606

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194606.main) := by
  intro h
  have hcount : Nat.count Nat.Prime 41 = 12 := by decide +kernel
  have hnth : Nat.nth Nat.Prime 12 = 41 := by
    rw [← hcount]
    exact Nat.nth_count (by decide +kernel : Nat.Prime 41)
  have hbound := h 13 (by decide)
  change primorial (Nat.nth Nat.Prime 12) ≤ 13 ^ 13 at hbound
  rw [hnth] at hbound
  exact (by decide +kernel : ¬ primorial 41 ≤ 13 ^ 13) hbound
