import OMAStatements.S_mo_76941

open OMA.S_mo_76941

theorem OMA.solution : type_of% @OMA.S_mo_76941.main := by
  intro n hn
  constructor
  · intro h
    have hi : n - 1 < n := by omega
    have hs : n - 1 + 1 = n := by omega
    have hw := h (n - 1) hi
    rw [hs, Nat.mod_self] at hw
    omega
  · intro he i hi
    have hle : i + 1 ≤ n := by omega
    rcases lt_or_eq_of_le hle with hl | hw
    · rw [Nat.mod_eq_of_lt hl]
      omega
    · rw [hw, Nat.mod_self]
      omega
