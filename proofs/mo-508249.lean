import OMAStatements.S_mo_508249

open CategoryTheory MonoidalCategory DerivedCategory OMA.S_mo_508249

theorem OMA.solution : type_of% @OMA.S_mo_508249.main := by
  intro C _ J _ _ _ _ _ _ ι shiftTensor F G H φ p q
  let pairing (α : hyper J F p) (β : hyper J G q) : hyper J H (p + q) :=
    ι.hom ≫ (λ_ (𝟙_ (D J))).inv ≫ (ι.inv ⊗ₘ ι.inv) ≫ (α ⊗ₘ β) ≫
      (shiftTensor (Q.obj F) (Q.obj G) p q).hom ≫
        (shiftFunctor (D J) (p + q)).map (Functor.LaxMonoidal.μ Q F G ≫ Q.map φ)
  have add_left (α₁ α₂ : hyper J F p) (β : hyper J G q) :
      pairing (α₁ + α₂) β = pairing α₁ β + pairing α₂ β := by
    simp only [pairing, MonoidalPreadditive.add_tensor, Preadditive.add_comp,
      Preadditive.comp_add]
  have add_right (α : hyper J F p) (β₁ β₂ : hyper J G q) :
      pairing α (β₁ + β₂) = pairing α β₁ + pairing α β₂ := by
    simp only [pairing, MonoidalPreadditive.tensor_add, Preadditive.add_comp,
      Preadditive.comp_add]
  let bilinear := LinearMap.mk₂ ℤ pairing add_left (by
    intro c α β
    let f : hyper J F p →+ hyper J H (p + q) :=
      { toFun := fun a => pairing a β
        map_zero' := by simp [pairing]
        map_add' := fun a b => add_left a b β }
    exact map_zsmul f c α) add_right (by
    intro c α β
    let f : hyper J G q →+ hyper J H (p + q) :=
      { toFun := pairing α
        map_zero' := by simp [pairing]
        map_add' := add_right α }
    exact map_zsmul f c β)
  refine ⟨TensorProduct.lift bilinear, ?_, ?_⟩
  · intro α β
    rfl
  · intro other h
    apply TensorProduct.ext'
    intro α β
    exact (h α β).trans (TensorProduct.lift.tmul (f' := bilinear) α β).symm
