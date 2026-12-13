import OMAStatements.S_mo_56267
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open OMA.S_mo_56267

namespace OMA.P_mo_56267

lemma card_range_mul_card_ker {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) : Nat.card A = Nat.card f.range * Nat.card f.ker := by
  calc
    Nat.card A = Nat.card (A ⧸ f.ker) * Nat.card f.ker :=
      AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
    _ = Nat.card f.range * Nat.card f.ker := by
      rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

end OMA.P_mo_56267

open OMA.P_mo_56267

theorem OMA.solution : type_of% @OMA.S_mo_56267.main := by
  constructor
  · intro A₀ A₁ A₂ A₃ A₄ A₅ _ _ _ _ _ _ _ _ _ _ _ _
      f₀ f₁ f₂ f₃ f₄ f₅ h₀ h₁ h₂ h₃ h₄ h₅
    have c₀ := card_range_mul_card_ker f₀
    have c₁ := card_range_mul_card_ker f₁
    have c₂ := card_range_mul_card_ker f₂
    have c₃ := card_range_mul_card_ker f₃
    have c₄ := card_range_mul_card_ker f₄
    have c₅ := card_range_mul_card_ker f₅
    rw [← h₅] at c₀
    rw [← h₀] at c₁
    rw [← h₁] at c₂
    rw [← h₂] at c₃
    rw [← h₃] at c₄
    rw [← h₄] at c₅
    rw [c₀, c₁, c₂, c₃, c₄, c₅]
    ac_rfl
  · intro k _ V₀ V₁ V₂ V₃ V₄ V₅ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      g₀ g₁ g₂ g₃ g₄ g₅ h₀ h₁ h₂ h₃ h₄ h₅
    have d₀ := g₀.finrank_range_add_finrank_ker
    have d₁ := g₁.finrank_range_add_finrank_ker
    have d₂ := g₂.finrank_range_add_finrank_ker
    have d₃ := g₃.finrank_range_add_finrank_ker
    have d₄ := g₄.finrank_range_add_finrank_ker
    have d₅ := g₅.finrank_range_add_finrank_ker
    rw [← h₅] at d₀
    rw [← h₀] at d₁
    rw [← h₁] at d₂
    rw [← h₂] at d₃
    rw [← h₃] at d₄
    rw [← h₄] at d₅
    omega
