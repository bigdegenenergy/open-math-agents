import OMAStatements.S_mo_347312

open OMA.S_mo_347312 CategoryTheory

namespace OMA.P_mo_347312

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]

theorem pa_eq {X Y : PAObj k A} (f g : PAHom X Y) (h : f.hom = g.hom) :
    f = g := by
  cases f
  cases g
  cases h
  rfl

theorem cu_eq {X Y : CUObj k A} (f g : CUHom X Y) (h : f.toPA = g.toPA) :
    f = g := by
  cases f
  cases g
  cases h
  rfl

noncomputable def paId (X : PAObj k A) : PAHom X X :=
  ⟨AlgHom.id k _, rfl⟩

noncomputable def paComp {X Y Z : PAObj k A} (f : PAHom X Y) (g : PAHom Y Z) : PAHom X Z :=
  ⟨g.hom.comp f.hom, by
    apply AlgHom.ext
    intro x
    exact (congrArg (fun h => h (f.hom x)) g.comm).trans
      (congrArg (fun h => h x) f.comm)⟩

noncomputable def paCategory : SmallCategory (PAObj k A) where
  Hom := PAHom
  id := paId
  comp := paComp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

noncomputable def cuCategory : SmallCategory (CUObj k A) where
  Hom := CUHom
  id X := ⟨paId X.base, rfl⟩
  comp f g := ⟨paComp f.toPA g.toPA, by
    change g.toPA.hom (f.toPA.hom _) = _
    rw [f.map_elem, g.map_elem]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end OMA.P_mo_347312

open OMA.P_mo_347312

theorem OMA.solution : type_of% @OMA.S_mo_347312.main := by
  intro k _ A _ _
  constructor
  · letI pa : SmallCategory (PAObj k A) := paCategory
    letI cu : SmallCategory (CUObj k A) := cuCategory
    refine ⟨pa, cu, ?_⟩
    let F : CUObj k A ⥤ PAObj k A :=
      { obj := CUObj.base
        map := fun f => f.toPA
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    exact ⟨F, fun _ => rfl, fun _ _ f g h => cu_eq f g h⟩
  · intro X Y f
    exact (congrArg Y.base.alg f.map_elem).symm.trans
      (congrArg (fun h => h X.elem) f.toPA.comm)
