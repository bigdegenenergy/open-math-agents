import OMAStatements.S_mo_425858

open OMA.S_mo_425858

theorem OMA.solution : type_of% @OMA.S_mo_425858.main := by
  constructor
  · let f : ℤ → ℤ × ℤ × ℤ := fun n =>
      (2 * n ^ 2 + 2 * n + 1, 2 * n + 1, 2 * n ^ 2 + 2 * n + 2)
    apply Set.infinite_of_injective_forall_mem (f := f)
    · intro a b h
      have he := congrArg (fun v : ℤ × ℤ × ℤ => v.2.1) h
      change 2 * a + 1 = 2 * b + 1 at he
      omega
    · intro n
      change (2 * n ^ 2 + 2 * n + 2) ^ 2 -
        (2 * n ^ 2 + 2 * n + 1) ^ 2 - (2 * n + 1) ^ 2 = 2
      ring
  · rintro ⟨x, y, z, hx, hy, hz, he⟩
    have hx' : 1 ≤ x := by omega
    have hy' : 1 ≤ y := by omega
    have hz' : 1 ≤ z - x - y := by omega
    have h₁ := mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ z - x - y by omega)
    have h₂ := mul_nonneg (show 0 ≤ y by omega) (show 0 ≤ z - x - y by omega)
    have h₃ := mul_nonneg (show 0 ≤ x - 1 by omega) (show 0 ≤ y - 1 by omega)
    have h₄ := sq_nonneg (z - x - y - 1)
    nlinarith
