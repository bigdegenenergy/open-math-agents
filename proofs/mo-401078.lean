import OMAStatements.S_mo_401078

theorem OMA.solution : type_of% @OMA.S_mo_401078.main := by
  intro x n p q hx hn hp hq hd
  have h1 : (x + 1) * (x + 1) ≤ p * q :=
    Nat.mul_le_mul (Nat.succ_le_of_lt hp) (Nat.succ_le_of_lt hq)
  have h2 : n ^ 2 + 1 ≤ x ^ 2 + 1 :=
    Nat.add_le_add_right (Nat.pow_le_pow_left hn 2) 1
  have h3 : p * q ≤ n ^ 2 + 1 := Nat.le_of_dvd (Nat.succ_pos _) hd
  nlinarith
