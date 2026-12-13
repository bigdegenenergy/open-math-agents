import OMAStatements.S_mo_403014

open OMA.S_mo_403014
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonObj
open CategoryTheory.MonoidalPreadditive Mathlib.Tactic.MonTauto

namespace OMA.P_mo_403014

lemma globalAssoc {C : Type} [Category C] [MonoidalCategory C] (R : C) [MonObj R]
    (f g h : 𝟙_ C ⟶ R) :
    globalMul R (globalMul R f g) h = globalMul R f (globalMul R g h) := by
  let I := 𝟙_ C
  let d := (λ_ I).inv
  have split : d ≫ (d ⊗ₘ 𝟙 I) ≫ (α_ I I I).hom = d ≫ (𝟙 I ⊗ₘ d) := by
    dsimp [d, I]
    monoidal
  calc
    globalMul R (globalMul R f g) h =
        d ≫ (d ⊗ₘ 𝟙 I) ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ (μ[R] ⊗ₘ 𝟙 R) ≫ μ[R] := by
      simp only [globalMul, tensorHom_comp_tensorHom_assoc, Category.comp_id,
        Category.id_comp, Category.assoc, d, I]
    _ = d ≫ (𝟙 I ⊗ₘ d) ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫ (𝟙 R ⊗ₘ μ[R]) ≫ μ[R] := by
      rw [tensorHom_id μ[R] R, MonObj.mul_assoc, associator_naturality_assoc]
      slice_lhs 1 3 => rw [split]
      simp only [Category.assoc, id_tensorHom]
    _ = globalMul R f (globalMul R g h) := by
      simp only [globalMul, tensorHom_comp_tensorHom_assoc, Category.comp_id,
        Category.id_comp, Category.assoc, d, I]

lemma interchange {C : Type} [Category C] [MonoidalCategory C] [BraidedCategory C] (X : C)
    (m₁ m₂ : MonObj X) (hu : m₁.one = m₂.one)
    (hi : (m₁.mul ⊗ₘ m₁.mul) ≫ m₂.mul =
      tensorμ X X X X ≫ (m₂.mul ⊗ₘ m₂.mul) ≫ m₁.mul) :
    m₁.mul = m₂.mul ∧ (β_ X X).hom ≫ m₁.mul = m₁.mul := by
  let I := 𝟙_ C
  let u := m₁.one
  let a := m₁.mul
  let b := m₂.mul
  change u = m₂.one at hu
  change (a ⊗ₘ a) ≫ b = tensorμ X X X X ≫ (b ⊗ₘ b) ≫ a at hi
  have al : (u ⊗ₘ 𝟙 X) ≫ a = (λ_ X).hom := by
    simpa [u, a] using m₁.one_mul
  have ar : (𝟙 X ⊗ₘ u) ≫ a = (ρ_ X).hom := by
    simpa [u, a] using m₁.mul_one
  have bl : (u ⊗ₘ 𝟙 X) ≫ b = (λ_ X).hom := by
    rw [hu, tensorHom_id]
    exact m₂.one_mul
  have br : (𝟙 X ⊗ₘ u) ≫ b = (ρ_ X).hom := by
    rw [hu, id_tensorHom]
    exact m₂.mul_one
  have idle : tensorμ X (𝟙_ C) (𝟙_ C) X = 𝟙 _ := by
    simp only [tensorμ, braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id,
      id_whiskerRight, whiskerLeft_id]
    monoidal
  have hab : a = b := by
    have H := congrArg
      (fun k => ((𝟙 X ⊗ₘ u) ⊗ₘ (u ⊗ₘ 𝟙 X)) ≫ k) hi
    simp only [Category.assoc, tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc,
      ar, al, br, bl, idle, Category.id_comp] at H
    exact (cancel_epi ((ρ_ X) ⊗ᵢ (λ_ X)).hom).mp H.symm
  have swap :
      tensorμ I X X I ≫ ((λ_ X).hom ⊗ₘ (ρ_ X).hom) =
        ((λ_ X).hom ⊗ₘ (ρ_ X).hom) ≫ (β_ X X).hom := by
    dsimp only [tensorμ, I]
    monoidal
  refine ⟨hab, ?_⟩
  have H := congrArg
    (fun k => ((u ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 X ⊗ₘ u)) ≫ k) hi
  simp only [Category.assoc, tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc,
    ar, al, br, bl] at H
  rw [← Category.assoc (tensorμ I X X I), swap, Category.assoc, ← hab] at H
  exact (cancel_epi ((λ_ X) ⊗ᵢ (ρ_ X)).hom).mp H.symm

end OMA.P_mo_403014

open OMA.P_mo_403014

theorem OMA.solution : type_of% @OMA.S_mo_403014.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C _ _ _ X Y f g
    simp only [biprod.lift_desc, Category.comp_id, true_and]
    exact add_comm g f
  · intro C _ _ _ _ R _ f g h
    refine ⟨globalAssoc R f g h, ?_, ?_, ?_, ?_⟩
    · exact leftUnitor_inv_one_tensor_mul f
    · simpa only [globalMul, unitors_inv_equal] using rightUnitor_inv_tensor_one_mul f
    · simp only [globalMul, add_tensor, Preadditive.add_comp, Preadditive.comp_add]
    · simp only [globalMul, tensor_add, Preadditive.add_comp, Preadditive.comp_add]
  · intro C _ _ _ _ _ R X Y _ f g h
    simp only [biprod.lift_desc, Category.comp_id, add_tensor, tensor_add, Preadditive.add_comp,
      and_self]
  · exact fun C _ _ _ X m₁ m₂ => interchange X m₁ m₂
