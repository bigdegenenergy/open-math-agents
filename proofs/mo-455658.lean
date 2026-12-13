import OMAStatements.S_mo_455658

open OMA.S_mo_455658
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_455658.main := by
  intro R K M N _ _ _ _ _ _ _ _ _ _ f hf
  have hinj : Function.Injective (TensorProduct.mk R K M 1) := by
    apply (IsLocalizedModule.injective_iff_isRegular
      (nonZeroDivisors R) (TensorProduct.mk R K M 1)).2
    intro s
    exact IsSMulRegular.of_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp s.property)
  have hf' : Function.Injective f := by
    intro x y hxy
    apply hinj
    change (1 : K) ⊗ₜ[R] x = (1 : K) ⊗ₜ[R] y
    apply hf
    simp only [LinearMap.baseChange_tmul, hxy]
  exact ⟨hf', LinearMap.ker_eq_bot_of_injective hf'⟩
