import OMAStatements.S_mo_34766

open OMA.S_mo_34766

theorem OMA.solution : type_of% @OMA.S_mo_34766.main := by
  intro G _
  constructor
  · constructor
    · intro h
      refine ⟨{ toFun := fun p => p.1 * p.2
                map_one' := mul_one (1 : G)
                map_mul' := ?_ }, fun _ => rfl⟩
      rintro ⟨a, b⟩ ⟨c, d⟩
      change (a * c) * (b * d) = (a * b) * (c * d)
      simp only [mul_assoc]
      rw [← mul_assoc c b d, h c b, mul_assoc]
    · rintro ⟨m, hm⟩ x y
      have h := m.map_mul (1, y) (x, 1)
      simp only [hm] at h
      change (1 * x) * (y * 1) = (1 * y) * (x * 1) at h
      simpa only [one_mul, mul_one] using h
  · constructor
    · intro h
      refine ⟨{ toFun := fun x => x⁻¹
                map_one' := inv_one
                map_mul' := ?_ }, fun _ => rfl⟩
      intro x y
      exact (mul_inv_rev x y).trans (h y⁻¹ x⁻¹)
    · rintro ⟨i, hi⟩ x y
      have h := i.map_mul y⁻¹ x⁻¹
      simpa only [hi, mul_inv_rev, inv_inv] using h
