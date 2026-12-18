import OMAStatements.S_mo_509682

open OMA.S_mo_509682

theorem OMA.solution : type_of% @OMA.S_mo_509682.main := by
  intro n
  have h : 1 < n.factorial + 1 := Nat.succ_lt_succ (Nat.factorial_pos n)
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
  refine ⟨q, hq, lt_of_not_ge ?_, Nat.le_of_dvd (Nat.zero_lt_succ _) hd⟩
  intro hle
  have hf := Nat.dvd_factorial hq.pos hle
  exact hq.not_dvd_one ((Nat.dvd_add_iff_right hf).2 hd)
