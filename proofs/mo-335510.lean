import OMAStatements.S_mo_335510

open OMA.S_mo_335510 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_335510.main := by
  intro C D _ _ L
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y f hf
    infer_instance
  · intro X Y Z f g hf hg
    rw [L.map_comp]
    infer_instance
  · intro X Y Z f g hfg hf
    rw [L.map_comp] at hfg
    exact IsIso.of_isIso_comp_left (L.map f) (L.map g)
  · intro X Y Z f g hfg hg
    rw [L.map_comp] at hfg
    exact IsIso.of_isIso_comp_right (L.map f) (L.map g)
  · intro W X Y Z f g h hfg hgh
    rw [L.map_comp] at hfg hgh
    let a := L.map f
    let b := L.map g
    let c := L.map h
    letI : IsIso (a ≫ b) := hfg
    letI : IsIso (b ≫ c) := hgh
    let l := inv (a ≫ b) ≫ a
    let r := c ≫ inv (b ≫ c)
    have hl : l ≫ b = 𝟙 _ := by
      simp [l, Category.assoc]
    have hr : b ≫ r = 𝟙 _ := by
      unfold r
      rw [← Category.assoc, IsIso.hom_inv_id]
    have hlr : l = r := by
      calc
        l = l ≫ (b ≫ r) := by rw [hr, Category.comp_id]
        _ = (l ≫ b) ≫ r := (Category.assoc l b r).symm
        _ = r := by rw [hl, Category.id_comp]
    letI : IsIso (L.map g) := ⟨l, by simpa only [hlr] using hr, hl⟩
    letI : IsIso (L.map f) := IsIso.of_isIso_comp_right (L.map f) (L.map g)
    letI : IsIso (L.map h) := IsIso.of_isIso_comp_left (L.map g) (L.map h)
    refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
    simp only [Functor.map_comp]
    infer_instance
