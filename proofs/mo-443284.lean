import OMAStatements.S_mo_443284
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic

open OMA.S_mo_443284
open scoped TensorProduct
open Algebra.TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_443284.main := by
  intro k A B _ _ _ _ _ _ _
  let Φ : ((A ≃ₐ[k] A) × (B ≃ₐ[k] B)) →* ((A ⊗[k] B) ≃ₐ[k] (A ⊗[k] B)) :=
    { toFun := fun p => Algebra.TensorProduct.congr p.1 p.2
      map_one' := by
        change Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A)
          (AlgEquiv.refl : B ≃ₐ[k] B) = AlgEquiv.refl
        exact Algebra.TensorProduct.congr_refl
      map_mul' := fun p q => by
        change Algebra.TensorProduct.congr (q.1.trans p.1) (q.2.trans p.2) =
          (Algebra.TensorProduct.congr q.1 q.2).trans (Algebra.TensorProduct.congr p.1 p.2)
        exact Algebra.TensorProduct.congr_trans q.1 p.1 q.2 p.2 }
  refine ⟨Φ, ?_, fun _ _ => rfl⟩
  intro p q h
  change Algebra.TensorProduct.congr p.1 p.2 = Algebra.TensorProduct.congr q.1 q.2 at h
  apply Prod.ext
  · apply AlgEquiv.ext
    intro a
    apply includeLeft_injective (S := k) (A := A) (algebraMap k B).injective
    simpa only [includeLeft_apply, congr_apply, map_tmul, AlgEquiv.coe_algHom, map_one] using
      congrArg (fun e : (A ⊗[k] B) ≃ₐ[k] (A ⊗[k] B) => e (a ⊗ₜ[k] (1 : B))) h
  · apply AlgEquiv.ext
    intro b
    apply includeRight_injective (B := B) (algebraMap k A).injective
    simpa only [includeRight_apply, congr_apply, map_tmul, AlgEquiv.coe_algHom, map_one] using
      congrArg (fun e : (A ⊗[k] B) ≃ₐ[k] (A ⊗[k] B) => e ((1 : A) ⊗ₜ[k] b)) h
