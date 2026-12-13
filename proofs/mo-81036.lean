import OMAStatements.S_mo_81036
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.GroupTheory.Congruence.Hom

open CategoryTheory OMA.S_mo_81036

namespace OMA.P_mo_81036

variable {C : Type} [Category.{0} C]

abbrev MorphismGenerator (C : Type) [Category.{0} C] := Σ X : C, Σ Y : C, X ⟶ Y

def gen {X Y : C} (f : X ⟶ Y) : FreeMonoid (MorphismGenerator C) :=
  FreeMonoid.of ⟨X, Y, f⟩

inductive Rel : FreeMonoid (MorphismGenerator C) → FreeMonoid (MorphismGenerator C) → Prop
  | identity (X : C) : Rel (gen (𝟙 X)) 1
  | composition {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
      Rel (gen (f ≫ g)) (gen g * gen f)

def congruence (C : Type) [Category.{0} C] : Con (FreeMonoid (MorphismGenerator C)) :=
  conGen Rel

def unitFunctor (C : Type) [Category.{0} C] : C ⥤ SingleObj (congruence C).Quotient where
  obj _ := SingleObj.star _
  map f := (congruence C).mk' (gen f)
  map_id X := by
    change (congruence C).mk' (gen (𝟙 X)) = 1
    rw [← (congruence C).mk'.map_one]
    exact (congruence C).eq.2 (ConGen.Rel.of _ _ (Rel.identity X))
  map_comp f g := by
    change (congruence C).mk' (gen (f ≫ g)) =
      (congruence C).mk' (gen g) * (congruence C).mk' (gen f)
    rw [← (congruence C).mk'.map_mul]
    exact (congruence C).eq.2 (ConGen.Rel.of _ _ (Rel.composition f g))

end OMA.P_mo_81036

open OMA.P_mo_81036

theorem OMA.solution : type_of% @OMA.S_mo_81036.main := by
  intro C instC
  refine ⟨(congruence C).Quotient, inferInstance, unitFunctor C, ?_⟩
  intro M instM F
  let eval : FreeMonoid (MorphismGenerator C) →* M := FreeMonoid.lift fun a => F.map a.2.2
  have eval_gen {X Y : C} (f : X ⟶ Y) : eval (gen f) = F.map f := rfl
  have h : congruence C ≤ Con.ker eval := by
    apply Con.conGen_le.2
    intro a b hab
    change eval a = eval b
    cases hab with
    | identity X =>
      rw [eval_gen, map_one]
      exact F.map_id X
    | composition f g =>
      rw [map_mul, eval_gen, eval_gen, eval_gen]
      exact F.map_comp f g
  refine ⟨(congruence C).lift eval h, ?_, ?_⟩
  · intro X Y f
    exact (Con.lift_mk' h (gen f)).trans (eval_gen f)
  · intro φ hφ
    apply Con.lift_unique h
    apply FreeMonoid.hom_eq
    rintro ⟨X, Y, f⟩
    exact hφ f
