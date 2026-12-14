import OMAStatements.S_mo_289038

open OMA.S_mo_289038
open CategoryTheory MonoidalCategory BraidedCategory

theorem OMA.solution : type_of% @OMA.S_mo_289038.main := by
  intro R _ C _ _ _ _ _ h cancel t ht
  refine ⟨?_, ?_, ?_⟩
  · intro t' ht' X Y
    apply cancel
    rw [ht' X Y, ht X Y]
  · intro X X' Y Y' f g
    apply cancel
    rw [← Linear.comp_smul, ← Linear.smul_comp, ht X' Y', ht X Y]
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id,
      Category.id_comp, Category.assoc]
    rw [← Category.assoc (f ⊗ₘ g), braiding_naturality f g,
      Category.assoc, braiding_naturality g f]
  · intro X Y
    apply cancel
    rw [← Linear.smul_comp, ← Linear.comp_smul, ht X Y, ht Y X]
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id,
      Category.id_comp, Category.assoc]
