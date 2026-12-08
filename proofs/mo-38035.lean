import OMAStatements.S_mo_38035

open OMA.S_mo_38035
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_38035.main := by
  intro K H A _ _ _ _ _ _ _ _ _ hc M
  obtain ⟨lam, hone, hint⟩ := hc
  let f : A ⊗[K] H →ₗ[K] A :=
    (TensorProduct.rid K A).toLinearMap ∘ₗ lam.lTensor A
  let ev : Module.Dual K H →ₗ[K] K := Module.Dual.eval K H 1
  let g : A ⊗[K] Module.Dual K H →ₗ[K] A :=
    (TensorProduct.rid K A).toLinearMap ∘ₗ ev.lTensor A
  have hf (a : A) (h : H) : f (a ⊗ₜ[K] h) = lam h • a := by
    simp [f]
  have hg (a : A) (p : Module.Dual K H) : g (a ⊗ₜ[K] p) = p 1 • a := by
    simp [g, ev]
  have hl (x : A) (y : A ⊗[K] H) :
      f ((mulLeftK (K := K) x).rTensor H y) = x * f y := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a h =>
      rw [LinearMap.rTensor_tmul]
      change f ((x * a) ⊗ₜ[K] h) = x * f (a ⊗ₜ[K] h)
      simp [hf, mul_smul_comm]
    | add y z hy hz => simp [map_add, hy, hz, mul_add]
  have hr (x : A) (y : A ⊗[K] H) :
      f (rightActionAH M x y) = f y * x := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp [map_add, hy, hz, add_mul]
    | tmul a h =>
      rw [hf]
      let L : H ⊗[K] H →ₗ[K] H :=
        (TensorProduct.rid K H).toLinearMap ∘ₗ lam.lTensor H
      have ht (t : H ⊗[K] H) :
          f ((rightActionStep M x).rTensor H
            ((TensorProduct.assoc K A H H).symm (a ⊗ₜ[K] t))) =
          a * M.act (L t) x := by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add t u ht hu => simp [TensorProduct.tmul_add, map_add, ht, hu, mul_add]
        | tmul h₁ h₂ =>
          simp [L, rightActionStep, hf, smul_mul_assoc, mul_smul_comm]
      have hh : L (Coalgebra.comul (R := K) h) = algebraMap K H (lam h) := by
        simpa [L] using DFunLike.congr_fun hint h
      change f ((rightActionStep M x).rTensor H
        ((TensorProduct.assoc K A H H).symm (a ⊗ₜ[K] Coalgebra.comul (R := K) h))) =
        lam h • a * x
      rw [ht, hh, Algebra.algebraMap_eq_smul_one]
      simp [M.act_one, smul_mul_assoc, mul_smul_comm]
  refine ⟨g ∘ₗ f.rTensor (Module.Dual K H), ?_, ?_, ?_⟩
  · intro a
    simp [hf, hg, hone, Bialgebra.counit_one]
  · intro x m
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add m n hm hn => simp [map_add, hm, hn, mul_add]
    | tmul y p => simp [leftAction, hg, hl, mul_smul_comm]
  · intro x m
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add m n hm hn => simp [map_add, hm, hn, add_mul]
    | tmul y p => simp [rightAction, hg, hr, smul_mul_assoc]
