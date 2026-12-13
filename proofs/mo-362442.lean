import OMAStatements.S_mo_362442

open OMA.S_mo_362442

theorem OMA.solution : type_of% @OMA.S_mo_362442.main := by
  intro R A B _ _ _ _ _ _ _ g ψ hleft hright φ
  have hφ (x c : A) : φ (x * c) = MulOpposite.op c • φ x :=
    φ.map_smul (MulOpposite.op c) x
  let t := ψ (φ 1)
  have h (x : A) : ψ (φ x) = t * x := by
    rw [← one_mul x, hφ, hright, one_mul]
  let v := φ.symm (ψ.symm 1)
  have htv : t * v = 1 := by
    rw [← h]
    simp [v]
  have hvt : v * t = 1 := by
    apply φ.injective
    apply ψ.injective
    rw [h, h, ← mul_assoc, htv, one_mul, mul_one]
  have ht (x : A) : t * (v * x) = x := by rw [← mul_assoc, htv, one_mul]
  have hv (x : A) : v * (t * x) = x := by rw [← mul_assoc, hvt, one_mul]
  let e : A ≃ₐ[R] A :=
    { toFun := fun x => v * x * t
      invFun := fun x => t * x * v
      left_inv := by
        intro x
        simp only [mul_assoc, htv, mul_one, ht]
      right_inv := by
        intro x
        simp only [mul_assoc, hvt, mul_one, hv]
      map_mul' := by
        intro x y
        simp only [mul_assoc, ht]
      map_add' := by
        intro x y
        rw [mul_add, add_mul]
      commutes' := by
        intro r
        rw [mul_assoc, Algebra.commutes r t, ← mul_assoc, hvt, one_mul] }
  let f := g.trans e
  have hf (a : A) : f a = v * g a * t := rfl
  let u : Aˣ := ⟨t, v, htv, hvt⟩
  refine ⟨f, ?_, ⟨u, hf⟩, ?_, ?_⟩
  · intro a
    apply φ.injective
    apply ψ.injective
    rw [φ.apply_symm_apply, hleft, h, hf]
    simp only [mul_assoc, ht, t]
  · intro a x c
    apply ψ.injective
    rw [h, hleft, hright, h, hf]
    simp only [mul_assoc, ht]
  · intro y
    refine ⟨φ.symm y, ?_⟩
    rw [← hφ, one_mul, φ.apply_symm_apply]
