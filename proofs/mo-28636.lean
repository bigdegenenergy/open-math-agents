import OMAStatements.S_mo_28636

open OMA.S_mo_28636
open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_28636.main := by
  intro D _ d
  let F : (yoneda.obj d).Elementsᵒᵖ ⥤ Over d :=
    { obj := fun X => Over.mk X.unop.snd
      map := fun f => Over.homMk f.unop.val.unop f.unop.property
      map_id := fun X => Over.OverMorphism.ext rfl
      map_comp := fun f g => Over.OverMorphism.ext rfl }
  letI : F.Faithful :=
    ⟨fun h => Quiver.Hom.unop_inj (Subtype.ext
      (Quiver.Hom.unop_inj (congrArg Over.Hom.left h)))⟩
  letI : F.Full :=
    ⟨fun {X Y} f => ⟨(CategoryOfElements.homMk Y.unop X.unop f.left.op
      (Over.w f)).op, Over.OverMorphism.ext rfl⟩⟩
  letI : F.EssSurj :=
    ⟨fun Y => ⟨op ((yoneda.obj d).elementsMk (op Y.left) Y.hom),
      ⟨Over.isoMk (Iso.refl _) (Category.id_comp _)⟩⟩⟩
  letI : F.IsEquivalence := {}
  exact ⟨F.asEquivalence, ⟨Iso.refl (F ⋙ Over.forget d)⟩⟩
