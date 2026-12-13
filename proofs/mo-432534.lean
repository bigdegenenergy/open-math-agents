import OMAStatements.S_mo_432534

open CategoryTheory OMA.S_mo_432534

namespace OMA.P_mo_432534

lemma mk_eq_of_comp {C : Type} [SmallCategory C] {a b d : C}
    (g : a ⟶ d) (k : b ⟶ d) (e : a = b) (h : g = eqToHom e ≫ k) :
    Over.mk g = Over.mk k := by
  cases e
  simpa using congrArg Over.mk (show g = k by simpa using h)

end OMA.P_mo_432534

theorem OMA.solution : type_of% @OMA.S_mo_432534.main := by
  intro C _ c d
  let I : Over c := Over.mk (𝟙 c)
  constructor
  · intro f g h
    have e : (Over.map f).obj I = (Over.map g).obj I :=
      Functor.congr_obj (congrArg Subtype.val h) I
    have w := Over.w (eqToHom e)
    simpa [I, Over.eqToHom_left] using w.symm
  · rintro ⟨H, h⟩
    have e (X : Over c) : (H.obj X).left = X.left := Functor.congr_obj h X
    let f : c ⟶ d := eqToHom (e I).symm ≫ (H.obj I).hom
    have objEq (X : Over c) : H.obj X = (Over.map f).obj X := by
      let g : X ⟶ I := Over.homMk X.hom (by simp [I])
      have m : (H.map g).left =
          eqToHom (e X) ≫ X.hom ≫ eqToHom (e I).symm := Functor.congr_hom h g
      have w := (Over.w (H.map g)).symm
      rw [m] at w
      exact OMA.P_mo_432534.mk_eq_of_comp _ _ (e X) (by
        change (H.obj X).hom = eqToHom (e X) ≫ (X.hom ≫ f)
        simpa only [f, Category.assoc] using w)
    refine ⟨f, Subtype.ext (Eq.symm (Functor.ext objEq ?_))⟩
    intro X Y g
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, Over.eqToHom_left, Over.map_map_left]
    exact Functor.congr_hom h g
