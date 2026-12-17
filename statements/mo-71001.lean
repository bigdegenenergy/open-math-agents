import Mathlib

/-!
# Pullbacks of Abelian Categories and their Ext-Groups

Source: https://mathoverflow.net/questions/71001/pullbacks-of-abelian-categories-and-their-ext-groups

Let exact functors `F : A ⥤ C` and `G : B ⥤ C` have abelian isomorphism
pullback `D`. Assume that all four abelian categories have enough injectives.
Can the usual sequence starting with Hom in the pullback be extended to a
long exact sequence by homomorphisms
`Ext^n_C(F A, G B') → Ext^(n+1)_D((A,B,f), (A',B',f'))`?

Exactness of F and G follows the author's clarification in the comments.
The categories are taken locally small in the base universe. The pullback is
presented up to equivalence, with its exact projections and the gluing
isomorphism. In degree n the first map is the pair of projection maps.
The second map is the difference of the maps along F and G, with the gluing
isomorphism used at the target and the source, respectively.
-/

namespace OMA.S_mo_71001

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

/-- A presentation of the category of triples and commuting pairs in the question. -/
def PresentsIsoPullback {A B C D : Type 1}
    [Category.{0} A] [Category.{0} B] [Category.{0} C] [Category.{0} D]
    {F : A ⥤ C} {G : B ⥤ C} {P : D ⥤ A} {Q : D ⥤ B}
    (e : P ⋙ F ≅ Q ⋙ G) : Prop :=
  (∀ (U : A) (V : B) (i : F.obj U ≅ G.obj V),
    ∃ (Z : D) (a : P.obj Z ≅ U) (b : Q.obj Z ≅ V),
      F.map a.hom ≫ i.hom = (e.app Z).hom ≫ G.map b.hom) ∧
  (∀ (X Y : D) (a : P.obj X ⟶ P.obj Y) (b : Q.obj X ⟶ Q.obj Y),
    F.map a ≫ (e.app Y).hom = (e.app X).hom ≫ G.map b →
      ∃! d : X ⟶ Y, P.map d = a ∧ Q.map d = b)

theorem main : ∀ {A B C D : Type 1}
    [Category.{0} A] [Category.{0} B] [Category.{0} C] [Category.{0} D]
    [Abelian A] [Abelian B] [Abelian C] [Abelian D]
    [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D]
    (F : A ⥤ C) (G : B ⥤ C) (P : D ⥤ A) (Q : D ⥤ B)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    (e : P ⋙ F ≅ Q ⋙ G) (_ : PresentsIsoPullback e) (X Y : D),
    letI : HasExt.{0} A := hasExt_of_enoughInjectives.{0} A
    letI : HasExt.{0} B := hasExt_of_enoughInjectives.{0} B
    letI : HasExt.{0} C := hasExt_of_enoughInjectives.{0} C
    letI : HasExt.{0} D := hasExt_of_enoughInjectives.{0} D
    let L (n : ℕ) (x : Ext X Y n) :=
      (P.mapExtAddHom X Y n x, Q.mapExtAddHom X Y n x)
    let M (n : ℕ)
        (x : Ext (P.obj X) (P.obj Y) n × Ext (Q.obj X) (Q.obj Y) n) :
        Ext (F.obj (P.obj X)) (G.obj (Q.obj Y)) n :=
      let left : Ext (F.obj (P.obj X)) (G.obj (Q.obj Y)) n :=
        (F.mapExtAddHom _ _ n x.1).comp (Ext.mk₀ (e.app Y).hom) (add_zero n)
      let right : Ext (F.obj (P.obj X)) (G.obj (Q.obj Y)) n :=
        (Ext.mk₀ (e.app X).hom).comp (G.mapExtAddHom _ _ n x.2) (zero_add n)
      left - right
    ∃ δ : ∀ n : ℕ, Ext (F.obj (P.obj X)) (G.obj (Q.obj Y)) n →+ Ext X Y (n + 1),
      Function.Injective (L 0) ∧
      ∀ n : ℕ, Function.Exact (L n) (M n) ∧
        Function.Exact (M n) (δ n) ∧ Function.Exact (δ n) (L (n + 1)) := by
  sorry

end OMA.S_mo_71001
