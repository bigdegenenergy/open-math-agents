import OMAStatements.S_mo_386702

open OMA.S_mo_386702

namespace OMA.P_mo_386702
open CategoryTheory CategoryTheory.Limits
universe v u

theorem part1 {C : Type u} [Category.{v} C] [HasPullbacks C] {O A : C}
    (dom cod : A ⟶ O) {W : C} (f g h : W ⟶ A) (hfg : f ≫ cod = g ≫ dom)
    (hgh : g ≫ cod = h ≫ dom) :
    tripleL dom cod f g h hfg hgh ≫ (pullbackAssoc cod dom cod dom).hom =
      tripleR dom cod f g h hfg hgh := by
  unfold tripleL tripleR
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackAssoc_hom_fst]
    erw [pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst]
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullbackAssoc_hom_snd_fst]
      erw [pullback.lift_fst_assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_fst]
    · rw [Category.assoc, Category.assoc, pullbackAssoc_hom_snd_snd]
      erw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]

theorem hid {C : Type u} [Category.{v} C] [HasPullbacks C] {O A : C}
    (dom cod : A ⟶ O) (hfg hgh) :
    tripleL dom cod (l12 dom cod ≫ pullback.fst _ _) (l12 dom cod ≫ pullback.snd _ _)
      (l3 dom cod) hfg hgh = 𝟙 _ := by
  unfold tripleL
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · rw [Category.id_comp]
      erw [pullback.lift_fst, pullback.lift_fst]
    · rw [Category.id_comp]
      erw [pullback.lift_fst, pullback.lift_snd]
  · rw [Category.id_comp]
    erw [pullback.lift_snd]

end OMA.P_mo_386702

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_386702.main := by
  intro C _ _ O A dom cod m hd hc
  dsimp only
  have h1 := fun W f g h hfg hgh => OMA.P_mo_386702.part1 dom cod (W := W) f g h hfg hgh
  refine ⟨h1, ?_, ?_⟩
  · constructor
    · intro e
      rw [e, Iso.inv_hom_id_assoc]
    · intro e
      rw [← e, Iso.hom_inv_id_assoc]
  · constructor
    · intro e W f g h hfg hgh
      rw [e, ← Category.assoc, h1]
    · intro H
      have hfg : (l12 dom cod ≫ pullback.fst cod dom) ≫ cod =
          (l12 dom cod ≫ pullback.snd cod dom) ≫ dom := by
        simp only [Category.assoc]
        rw [pullback.condition]
      have hgh : (l12 dom cod ≫ pullback.snd cod dom) ≫ cod = l3 dom cod ≫ dom := by
        simp only [Category.assoc]
        exact pullback.condition
      have e := H _ _ _ _ hfg hgh
      have e2 := h1 _ _ _ _ hfg hgh
      rw [OMA.P_mo_386702.hid] at e e2
      rw [Category.id_comp] at e e2
      rw [e, ← e2]
