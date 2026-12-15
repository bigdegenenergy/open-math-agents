import OMAStatements.S_mo_269464
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open CategoryTheory
open scoped BigOperators
open OMA.S_mo_269464

theorem OMA.solution : type_of% @OMA.S_mo_269464.main := by
  constructor
  · intro C D _ _ e
    refine ⟨⟨e.toAdjunction⟩, ?_⟩
    rintro R ⟨adj⟩
    let iso := Adjunction.rightAdjointUniq adj e.toAdjunction
    exact ⟨⟨iso⟩, ⟨Functor.isoWhiskerLeft e.functor iso ≪≫ e.unitIso.symm⟩,
      ⟨Functor.isoWhiskerRight iso e.functor ≪≫ e.counitIso⟩⟩
  · intro K X Y _ _ _ E f g
    change (∑ y, (∑ x, E x y * f x) * g y) =
      ∑ x, f x * (∑ y, E x y * g y)
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [mul_comm (E x y) (f x), mul_assoc]
