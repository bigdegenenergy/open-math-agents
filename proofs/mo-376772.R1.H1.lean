import OMAReductions.R_mo_376772_R1

-- Credit: @bigdegenenergy.

open scoped BigOperators

/-- Character orthogonality bounds the number of irreducible classes by the
 dimension of the space of complex-valued functions on the finite group. -/
theorem OMA.solution : OMA.R_mo_376772_R1.H1 := by
  classical
  intro Q _ _ n
  letI : Fintype Q := Fintype.ofFinite Q
  let R := {ρ : Representation ℂ Q (Fin n → ℂ) // ρ.IsIrreducible}
  let S : Setoid R :=
    { r := fun a b => Nonempty (Representation.Equiv a.val b.val)
      iseqv := ⟨fun a => ⟨Representation.Equiv.refl a.val⟩,
        fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩ }
  let I := Quotient S
  let rep : I → R := Quotient.out
  let χ : I → Q → ℂ := fun i => (rep i).val.character
  let test : I → Module.Dual ℂ (Q → ℂ) := fun i =>
    { toFun := fun a => (Nat.card Q : ℂ)⁻¹ * ∑ g : Q, a g * χ i g⁻¹
      map_add' := by
        intro a b
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intro c a
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        rw [mul_left_comm] }
  have orth (i j : I) : test i (χ j) =
      if Nonempty (Representation.Equiv (rep i).val (rep j).val) then 1 else 0 := by
    haveI : (rep i).val.IsIrreducible := (rep i).property
    haveI : (rep j).val.IsIrreducible := (rep j).property
    exact Representation.char_orthonormal (rep j).val (rep i).val
  have independent : LinearIndependent ℂ χ :=
    LinearIndependent.of_pairwise_dual_eq_zero_one χ test (by
      intro i j hij
      rw [orth, if_neg]
      intro h
      apply hij
      have h' : Quotient.mk S (rep i) = Quotient.mk S (rep j) := Quotient.sound h
      simpa only [rep, Quotient.out_eq] using h') (by
      intro i
      rw [orth, if_pos ⟨Representation.Equiv.refl (rep i).val⟩])
  haveI : Finite I := independent.finite
  letI : Fintype I := Fintype.ofFinite I
  refine ⟨Finset.univ.image rep, ?_⟩
  intro ρ
  let i : I := Quotient.mk S ρ
  refine ⟨rep i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
  exact Quotient.exact (Quotient.out_eq i).symm
