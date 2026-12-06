import OMAStatements.S_mo_213051

open OMA.S_mo_213051

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_213051.main := by
  intro k H _ _ _
  rw [eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
  rintro _ ⟨x, y, rfl⟩
  let r := Coalgebra.Repr.arbitrary k x
  let a₁ := fun i => Coalgebra.Repr.arbitrary k (r.left i)
  let a₂ := fun i => Coalgebra.Repr.arbitrary k (r.right i)
  let g : H ⊗[k] H →ₗ[k] H := LinearMap.mulRight k y ∘ₗ LinearMap.mul' k H ∘ₗ
    (HopfAlgebra.antipode k).lTensor H
  have h := congr((g.lTensor H) $(Coalgebra.sum_tmul_tmul_eq r a₁ a₂))
  simp only [map_sum, LinearMap.lTensor_tmul, g, LinearMap.comp_apply,
    LinearMap.mul'_apply, LinearMap.mulRight_apply] at h
  have h1 : ∑ i ∈ r.index, r.left i ⊗ₜ[k] Coalgebra.counit (R := k) (r.right i) = x ⊗ₜ[k] 1 :=
    Coalgebra.sum_tmul_counit_eq r
  have h2 := congr(TensorProduct.rid k H $h1)
  simp only [map_sum, TensorProduct.rid_tmul, one_smul] at h2
  have key : x ⊗ₜ[k] y = ∑ i ∈ r.index,
      Coalgebra.comul (R := k) (r.left i) *
        (1 ⊗ₜ[k] (HopfAlgebra.antipode k (r.right i) * y)) := by
    calc x ⊗ₜ[k] y
        = ∑ i ∈ r.index, r.left i ⊗ₜ[k] ((Coalgebra.counit (R := k) (r.right i) • (1 : H)) * y) := by
          simp only [smul_mul_assoc, one_mul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          rw [← TensorProduct.sum_tmul, h2]
      _ = ∑ i ∈ r.index, ∑ j ∈ (a₂ i).index,
            r.left i ⊗ₜ[k] ((a₂ i).left j * HopfAlgebra.antipode k ((a₂ i).right j) * y) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← TensorProduct.tmul_sum, ← Finset.sum_mul, HopfAlgebra.sum_mul_antipode_eq_smul]
      _ = ∑ i ∈ r.index, ∑ j ∈ (a₁ i).index,
            (a₁ i).left j ⊗ₜ[k] ((a₁ i).right j * HopfAlgebra.antipode k (r.right i) * y) := h.symm
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← (a₁ i).eq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_assoc]
  rw [key]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, _, rfl⟩
