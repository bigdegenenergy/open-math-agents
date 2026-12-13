import OMAStatements.S_mo_278429

open OMA.S_mo_278429
open scoped TensorProduct

namespace OMA.P_mo_278429

def liftNat {M N L : Type} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid L]
    (f : M →+ N →+ L) : (M ⊗[ℕ] N) →+ L :=
  TensorProduct.liftAddHom f (by
    intro r m n
    change f (r • m) n = f m (r • n)
    simp only [map_nsmul] <;> rfl)

def liftInt {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    (f : M →+ N →+ L) : (M ⊗[ℤ] N) →+ L :=
  TensorProduct.liftAddHom f (by
    intro r m n
    change f (r • m) n = f m (r • n)
    simp only [map_zsmul] <;> rfl)

def curryNat {M N L : Type} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid L]
    (f : (M ⊗[ℕ] N) →+ L) : M →+ N →+ L where
  toFun m := f.comp (TensorProduct.mk ℕ M N m).toAddMonoidHom
  map_zero' := by
    apply AddMonoidHom.ext
    intro n
    change f ((0 : M) ⊗ₜ[ℕ] n) = 0
    rw [TensorProduct.zero_tmul, map_zero]
  map_add' m m' := by
    apply AddMonoidHom.ext
    intro n
    change f ((m + m') ⊗ₜ[ℕ] n) = f (m ⊗ₜ[ℕ] n) + f (m' ⊗ₜ[ℕ] n)
    rw [TensorProduct.add_tmul, map_add]

end OMA.P_mo_278429

open OMA.P_mo_278429

theorem OMA.solution : type_of% @OMA.S_mo_278429.main := by
  constructor
  · intro M N L _ _ _
    let e : ((M ⊗[ℕ] N) →+ L) ≃ (M →+ (N →+ L)) :=
      { toFun := curryNat
        invFun := liftNat
        left_inv := by
          intro f
          apply AddMonoidHom.ext
          intro x
          change liftNat (curryNat f) x = f x
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul m n => rfl
          | add x y hx hy => simp only [map_add, hx, hy]
        right_inv := by
          intro f
          apply AddMonoidHom.ext
          intro m
          apply AddMonoidHom.ext
          intro n
          rfl }
    exact ⟨e, fun _ _ _ => rfl⟩
  · intro M N _ _
    let f : (M ⊗[ℕ] N) →+ (M ⊗[ℤ] N) :=
      liftNat (LinearMap.toAddMonoidHom'.comp (TensorProduct.mk ℤ M N).toAddMonoidHom)
    let g : (M ⊗[ℤ] N) →+ (M ⊗[ℕ] N) :=
      liftInt (LinearMap.toAddMonoidHom'.comp (TensorProduct.mk ℕ M N).toAddMonoidHom)
    have hf (m : M) (n : N) : f (m ⊗ₜ[ℕ] n) = m ⊗ₜ[ℤ] n := rfl
    have hg (m : M) (n : N) : g (m ⊗ₜ[ℤ] n) = m ⊗ₜ[ℕ] n := rfl
    let e : (M ⊗[ℕ] N) ≃+ (M ⊗[ℤ] N) :=
      { toFun := f
        invFun := g
        map_add' := f.map_add
        left_inv := by
          intro x
          change g (f x) = x
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul m n => rw [hf, hg]
          | add x y hx hy => simp only [map_add, hx, hy]
        right_inv := by
          intro x
          change f (g x) = x
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul m n => rw [hg, hf]
          | add x y hx hy => simp only [map_add, hx, hy] }
    exact ⟨e, hf⟩
