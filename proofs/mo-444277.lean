import OMAStatements.S_mo_444277

open OMA.S_mo_444277

theorem OMA.solution : type_of% @OMA.S_mo_444277.main := by
  constructor
  · constructor
    · intro x
      exact ⟨FreeSemigroup.of x, rfl⟩
    · intro a b
      refine ⟨Homeomorph.refl PUnit, ?_⟩
      intro u
      change u = PUnit.unit
      exact @Subsingleton.elim PUnit inferInstance u PUnit.unit
  · intro C e he h
    obtain ⟨F, hF⟩ := h
    let f : PositiveLength → FreeSemigroup PositiveLength := fun x => F.obj (e.symm x)
    have hm (x y : PositiveLength) : f (x * y) = f x * f y := by
      have hh : e.symm (x * y) = C.mulObj (e.symm x) (e.symm y) := by
        apply e.injective
        simp [he]
      unfold f
      rw [hh]
      exact F.map_mulObj _ _
    have hb (n : ℕ) (x : PositiveLength) : n ≤ (f x).length := by
      induction n generalizing x with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        let y : PositiveLength := ⟨x.val / 2, by have := x.property; positivity⟩
        have hy : y * y = x := by
          apply Subtype.ext
          change x.val / 2 + x.val / 2 = x.val
          ring
        rw [← hy, hm, FreeSemigroup.length_mul]
        have h₁ := ih y
        have h₂ : 0 < (f y).length := by
          unfold FreeSemigroup.length
          omega
        omega
    let x : PositiveLength := ⟨1, zero_lt_one⟩
    have hh := hb ((f x).length + 1) x
    omega
