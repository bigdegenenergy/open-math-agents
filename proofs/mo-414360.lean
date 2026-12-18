import OMAStatements.S_mo_414360

open OMA.S_mo_414360

theorem OMA.solution : type_of% @OMA.S_mo_414360.main := by
  intro R _ _ h
  have unit_eq_one {a : R} (ha : IsUnit a) : a = 1 := by
    obtain ⟨u, rfl⟩ := ha
    rw [h u, Units.val_one]
  constructor
  · have hneg : (-1 : R) = 1 := by
      simpa only [Units.coe_neg_one, Units.val_one] using
        congrArg (fun u : Rˣ => (u : R)) (h (-1))
    apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).2
    simpa only [Nat.cast_ofNat, hneg, one_add_one_eq_two] using
      (neg_add_cancel (1 : R))
  · apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨s, hs⟩ := Ideal.exists_mul_add_sub_mem_of_mem_jacobson x hx
    rw [Ideal.mem_bot, sub_eq_zero] at hs
    have hy : s - 1 ∈ Ideal.jacobson (⊥ : Ideal R) := by
      rw [mul_add, mul_one] at hs
      have heq : s - 1 = -(s * x) := by
        apply eq_neg_of_add_eq_zero_left
        calc
          (s - 1) + s * x = (s * x + s) - 1 := by abel
          _ = 0 := by rw [hs, sub_self]
      rw [heq]
      exact (Ideal.jacobson (⊥ : Ideal R)).neg_mem
        ((Ideal.jacobson (⊥ : Ideal R)).mul_mem_left s hx)
    obtain ⟨t, ht⟩ := Ideal.exists_mul_sub_mem_of_sub_one_mem_jacobson s hy
    rw [Ideal.mem_bot, sub_eq_zero] at ht
    have hxt : x + 1 = t := calc
      x + 1 = (t * s) * (x + 1) := by rw [ht, one_mul]
      _ = t := by rw [mul_assoc, hs, mul_one]
    have hu : IsUnit (x + 1) := ⟨⟨x + 1, s, by rw [hxt, ht], hs⟩, rfl⟩
    exact Ideal.mem_bot.mpr (add_right_cancel (show x + 1 = 0 + 1 by
      rw [zero_add, unit_eq_one hu]))
