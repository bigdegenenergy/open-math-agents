import OMAStatements.S_mo_447365

open OMA.S_mo_447365

namespace OMA.P_mo_447365

open scoped TensorProduct
open Representation

variable {G V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρV : Representation ℂ G V) (ρW : Representation ℂ G W)

lemma key (f : IntertwiningMap (ρW.tprod ρV) (Representation.trivial ℂ G ℂ)) (g : G) (w : W)
    (v : V) : f (ρW g w ⊗ₜ ρV g v) = f (w ⊗ₜ v) := by
  have h := IntertwiningMap.isIntertwining _ _ f g (w ⊗ₜ v)
  simpa [Representation.tprod_apply, Representation.trivial_apply] using h

lemma mem (hW : IsSmooth ρW)
    (f : IntertwiningMap (ρW.tprod ρV) (Representation.trivial ℂ G ℂ)) (w : W) :
    TensorProduct.curry f.toLinearMap w ∈ (contragredient ρV).toSubmodule := by
  obtain ⟨H, hH⟩ := hW w
  refine ⟨H, fun h hh => ?_⟩
  ext v
  rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    TensorProduct.curry_apply, TensorProduct.curry_apply]
  calc f.toLinearMap (w ⊗ₜ ρV h⁻¹ v) = f (ρW h⁻¹ w ⊗ₜ ρV h⁻¹ v) := by
        rw [hH h⁻¹ (H.inv_mem hh)]; rfl
    _ = f (w ⊗ₜ v) := key ρV ρW f h⁻¹ w v

noncomputable def fwd (hW : IsSmooth ρW)
    (f : IntertwiningMap (ρW.tprod ρV) (Representation.trivial ℂ G ℂ)) :
    IntertwiningMap ρW (contragredient ρV).toRepresentation where
  toLinearMap := (TensorProduct.curry f.toLinearMap).codRestrict _ (mem ρV ρW hW f)
  isIntertwining' g := by
    ext w v
    change f (ρW g w ⊗ₜ v) = (ρV.dual g (TensorProduct.curry f.toLinearMap w)) v
    rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
      TensorProduct.curry_apply]
    calc f (ρW g w ⊗ₜ v) = f (ρW g w ⊗ₜ ρV g (ρV g⁻¹ v)) := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      _ = f (w ⊗ₜ ρV g⁻¹ v) := key ρV ρW f g w _

noncomputable def bwd (φ : IntertwiningMap ρW (contragredient ρV).toRepresentation) :
    IntertwiningMap (ρW.tprod ρV) (Representation.trivial ℂ G ℂ) where
  toLinearMap := TensorProduct.lift
    ((contragredient ρV).toSubmodule.subtype ∘ₗ φ.toLinearMap)
  isIntertwining' g := by
    apply TensorProduct.ext'
    intro w v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Representation.tprod_apply,
      TensorProduct.map_tmul, Representation.trivial_apply, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul]
    change ((φ (ρW g w) : Module.Dual ℂ V)) (ρV g v) = ((φ w : Module.Dual ℂ V)) v
    rw [IntertwiningMap.isIntertwining _ _ φ]
    change (ρV.dual g (φ w : Module.Dual ℂ V)) (ρV g v) = _
    rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
      ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

noncomputable def equiv (hW : IsSmooth ρW) :
    IntertwiningMap (ρW.tprod ρV) (Representation.trivial ℂ G ℂ) ≃ₗ[ℂ]
      IntertwiningMap ρW (contragredient ρV).toRepresentation where
  toFun := fwd ρV ρW hW
  invFun := bwd ρV ρW
  map_add' f₁ f₂ := by
    ext w v
    rfl
  map_smul' c f := by
    ext w v
    rfl
  left_inv f := by
    ext w v
    change (TensorProduct.lift ((contragredient ρV).toSubmodule.subtype ∘ₗ
      (fwd ρV ρW hW f).toLinearMap) : W ⊗[ℂ] V →ₗ[ℂ] ℂ) (w ⊗ₜ v) = f (w ⊗ₜ v)
    rw [TensorProduct.lift.tmul]
    rfl
  right_inv φ := by
    ext w v
    change (TensorProduct.lift ((contragredient ρV).toSubmodule.subtype ∘ₗ
      φ.toLinearMap) : W ⊗[ℂ] V →ₗ[ℂ] ℂ) (w ⊗ₜ v) = ((φ w : Module.Dual ℂ V)) v
    rw [TensorProduct.lift.tmul]
    rfl

end OMA.P_mo_447365

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447365.main) := by
  rintro ⟨G, _, _, _, _, _, _, V, W, _, _, _, _, ρV, ρW, -, hW, hE⟩
  exact hE.false (OMA.P_mo_447365.equiv ρV ρW hW)
