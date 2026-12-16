import OMAStatements.S_mo_431960

-- Credit: @bigdegenenergy.
open OMA.S_mo_431960

private def shifted : B →ₐ[A] A where
  toFun x := x.fst + 2 * x.snd
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]
    ring
  map_mul' x y := by
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    have h : (2 : A) * 2 = 0 := by decide
    linear_combination -(x.snd * y.snd) * h
  commutes' a := by simp [TrivSqZeroExt.algebraMap_eq_inl]

theorem OMA.solution : type_of% @OMA.S_mo_431960.main := by
  let g : B →ₐ[A] A := TrivSqZeroExt.fstHom A A A
  have surj (k : B →ₐ[A] A) : Function.Surjective k := by
    intro a
    exact ⟨algebraMap A B a, by simp⟩
  refine ⟨shifted, g, surj shifted, surj g, ?_, ?_⟩
  · intro p hp
    have h2 : (2 : A) ∈ p := hp.mem_of_pow_mem 2 (by
      rw [show (2 : A) ^ 2 = 0 by decide]
      exact p.zero_mem)
    have hz : Ideal.Quotient.mk p (2 : A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h2
    apply RingHom.ext
    intro x
    change Ideal.Quotient.mk p (x.fst + 2 * x.snd) = Ideal.Quotient.mk p x.fst
    rw [map_add, map_mul, hz, zero_mul, add_zero]
  · rintro ⟨h, hh⟩
    have he := DFunLike.congr_fun hh (TrivSqZeroExt.inr (1 : A))
    have h0 : (0 : A) = 2 := by
      simpa [g, shifted] using he
    exact (by decide : (0 : A) ≠ 2) h0
