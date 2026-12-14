import OMAStatements.S_mo_431009
import Mathlib.CategoryTheory.Bicategory.Basic

open OMA.S_mo_431009
open CategoryTheory CategoryTheory.Category CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory

namespace OMA.P_mo_431009

abbrev homCat {O : Type} (B : BicatOn O) (a b : O) : Category (B.Hom b a) where
  Hom f g := B.TwoMor f g
  id := B.id₂
  comp x y := B.vcomp y x
  id_comp := B.vcomp_id_right
  comp_id := B.vcomp_id_left
  assoc x y z := (B.vcomp_assoc z y x).symm

abbrev iso {O : Type} (B : BicatOn O) {a b : O} {f g : B.Hom b a}
    (i : TwoIso B.TwoMor B.id₂ B.vcomp f g) : @Iso _ (homCat B a b) f g := by
  letI := homCat B a b
  exact ⟨i.to, i.inv, i.inv_to, i.to_inv⟩

abbrev bicat {O : Type} (B : BicatOn O) : Bicategory O where
  Hom a b := B.Hom b a
  id := B.id₁
  comp := B.hcomp
  homCategory := homCat B
  whiskerLeft := fun {_ _ _} f {_ _} η => B.hcomp₂ (B.id₂ f) η
  whiskerRight := fun {_ _ _ _ _} η g => B.hcomp₂ η (B.id₂ g)
  associator f g h := iso B (B.assoc f g h)
  leftUnitor f := iso B (B.lunit f)
  rightUnitor f := iso B (B.runit f)
  whiskerLeft_id := B.hcomp₂_id
  id_whiskerRight := B.hcomp₂_id
  whiskerLeft_comp := by
    intro a b c f g h i η θ
    change B.hcomp₂ (B.id₂ f) (B.vcomp θ η) =
      B.vcomp (B.hcomp₂ (B.id₂ f) θ) (B.hcomp₂ (B.id₂ f) η)
    rw [← B.interchange, B.vcomp_id_left]
  comp_whiskerRight := by
    intro a b c f g h η θ i
    change B.hcomp₂ (B.vcomp θ η) (B.id₂ i) =
      B.vcomp (B.hcomp₂ θ (B.id₂ i)) (B.hcomp₂ η (B.id₂ i))
    rw [← B.interchange, B.vcomp_id_left]
  id_whiskerLeft := by
    intro a b f g η
    change B.hcomp₂ (B.id₂ (B.id₁ a)) η =
      B.vcomp (B.vcomp (B.lunit g).inv η) (B.lunit f).to
    rw [B.vcomp_assoc, ← B.lunit_nat, ← B.vcomp_assoc, (B.lunit g).inv_to, B.vcomp_id_left]
  whiskerRight_id := by
    intro a b f g η
    change B.hcomp₂ η (B.id₂ (B.id₁ b)) =
      B.vcomp (B.vcomp (B.runit g).inv η) (B.runit f).to
    rw [B.vcomp_assoc, ← B.runit_nat, ← B.vcomp_assoc, (B.runit g).inv_to, B.vcomp_id_left]
  comp_whiskerLeft := by
    intro a b c d f g h h' η
    change B.hcomp₂ (B.id₂ (B.hcomp f g)) η =
      B.vcomp (B.vcomp (B.assoc f g h').inv (B.hcomp₂ (B.id₂ f) (B.hcomp₂ (B.id₂ g) η)))
        (B.assoc f g h).to
    rw [B.vcomp_assoc, ← B.assoc_nat, ← B.vcomp_assoc, (B.assoc f g h').inv_to,
      B.vcomp_id_left, B.hcomp₂_id]
  whiskerRight_comp := by
    intro a b c d f f' η g h
    change B.hcomp₂ η (B.id₂ (B.hcomp g h)) =
      B.vcomp (B.vcomp (B.assoc f' g h).to (B.hcomp₂ (B.hcomp₂ η (B.id₂ g)) (B.id₂ h)))
        (B.assoc f g h).inv
    rw [B.assoc_nat, B.vcomp_assoc, (B.assoc f g h).to_inv, B.vcomp_id_right, B.hcomp₂_id]
  whisker_assoc := by
    intro a b c d f g g' η h
    change B.hcomp₂ (B.hcomp₂ (B.id₂ f) η) (B.id₂ h) =
      B.vcomp (B.vcomp (B.assoc f g' h).inv (B.hcomp₂ (B.id₂ f) (B.hcomp₂ η (B.id₂ h))))
        (B.assoc f g h).to
    rw [B.vcomp_assoc, ← B.assoc_nat, ← B.vcomp_assoc, (B.assoc f g' h).inv_to, B.vcomp_id_left]
  whisker_exchange := by
    intro a b c f g h i η θ
    change B.vcomp (B.hcomp₂ η (B.id₂ i)) (B.hcomp₂ (B.id₂ f) θ) =
      B.vcomp (B.hcomp₂ (B.id₂ g) θ) (B.hcomp₂ η (B.id₂ h))
    simp only [← B.interchange, B.vcomp_id_left, B.vcomp_id_right]
  pentagon := by
    intro a b c d e f g h i
    exact (B.vcomp_assoc _ _ _).trans (B.pentagon f g h i)
  triangle := fun {_ _ _} f g => B.triangle f g

theorem alt {O : Type} (B : BicatOn O) (A : O) (U : AltUnit B A) :
      ∃ (φ : TwoIso B.TwoMor B.id₂ B.vcomp (B.id₁ A) U.e),
        (∀ {X : O} (f : B.Hom X A),
          B.vcomp (U.lunit' f).to (B.hcomp₂ φ.to (B.id₂ f)) = (B.lunit f).to) ∧
        (∀ {Y : O} (g : B.Hom A Y),
          B.vcomp (U.runit' g).to (B.hcomp₂ (B.id₂ g) φ.to) = (B.runit g).to) ∧
        (∀ (ψ : B.TwoMor (B.id₁ A) U.e),
          B.vcomp (U.lunit' (B.id₁ A)).to (B.hcomp₂ ψ (B.id₂ (B.id₁ A))) =
            (B.lunit (B.id₁ A)).to → ψ = φ.to) := by
  letI : Bicategory O := bicat B
  let i : A ⟶ A := 𝟙 A
  let e : A ⟶ A := U.e
  let L {X : O} (f : A ⟶ X) : e ≫ f ≅ f := iso B (U.lunit' f)
  let R {Y : O} (g : Y ⟶ A) : g ≫ e ≅ g := iso B (U.runit' g)
  let p : i ≅ e := (R i).symm.trans (λ_ e)
  have tr {X Y : O} (g : Y ⟶ A) (f : A ⟶ X) :
      (α_ g e f).hom ≫ g ◁ (L f).hom = (R g).hom ▷ f := U.triangle' g f
  have left {X : O} (f : A ⟶ X) : p.hom ▷ f ≫ (L f).hom = (λ_ f).hom := by
    rw [← cancel_epi (whiskerRightIso (R i) f).hom]
    change (R i).hom ▷ f ≫ p.hom ▷ f ≫ (L f).hom = (R i).hom ▷ f ≫ (λ_ f).hom
    rw [← Category.assoc, ← comp_whiskerRight]
    have hp : (R i).hom ≫ p.hom = (λ_ e).hom := by simp [p]
    rw [hp, leftUnitor_whiskerRight, Category.assoc, ← leftUnitor_naturality, ← Category.assoc, tr]
  refine ⟨⟨p.hom, p.inv, p.inv_hom_id, p.hom_inv_id⟩, fun {_} f => left f, ?_, ?_⟩
  · intro Y g
    change g ◁ p.hom ≫ (R g).hom = (rightUnitor (a := Y) (b := A) g).hom
    apply (whiskerRight_iff (a := Y) (b := A) _ _).mp
    rw [comp_whiskerRight, ← tr g i, ← Category.assoc, associator_naturality_middle,
      Category.assoc, ← whiskerLeft_comp, left, triangle]
  · intro ψ hψ
    change (ψ ▷ i) ≫ (L i).hom = (λ_ i).hom at hψ
    change ψ = p.hom
    apply (whiskerRight_iff (a := A) (b := A) ψ p.hom).mp
    have eq := congrArg (fun x => x ≫ (L i).inv) (hψ.trans (left i).symm)
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using eq

def weak : BicatOn Unit where
  Hom _ _ := Bool
  TwoMor := fun {_ _} _ _ => Unit
  id₂ _ := ()
  vcomp _ _ := ()
  vcomp_id_left := by intros; rfl
  vcomp_id_right := by intros; rfl
  vcomp_assoc := by intros; rfl
  id₁ _ := true
  hcomp _ _ := false
  hcomp₂ _ _ := ()
  hcomp₂_id := by intros; rfl
  interchange := by intros; rfl
  assoc _ _ _ := ⟨(), (), rfl, rfl⟩
  assoc_nat := by intros; rfl
  pentagon := by intros; rfl
  lunit _ := ⟨(), (), rfl, rfl⟩
  runit _ := ⟨(), (), rfl, rfl⟩
  lunit_nat := by intros; rfl
  runit_nat := by intros; rfl
  triangle := by intros; rfl

def doubleWeak : DoubleBicat :=
  ⟨Unit, weak, weak, fun {_ _ _ _} _ _ _ _ => Unit, by intros; exact (),
    by intros; exact (), by intros; exact (), by intros; exact (),
    by intros; exact (), by intros; rfl, by intros; rfl, by intros; rfl,
    by intros; rfl, by intros; rfl, by intros; rfl, by intros; rfl, by intros; rfl⟩

end OMA.P_mo_431009

open OMA.P_mo_431009

theorem OMA.solution : type_of% @OMA.S_mo_431009.main := by
  refine ⟨?_, fun _ B A U => alt B A U, ?_, ⟨doubleWeak, (), (), true, true, by change false ≠ true; decide, by change false ≠ true; decide⟩⟩
  · intro O B
    letI : Bicategory O := bicat B
    refine ⟨?_, ?_, ?_⟩
    · intro A B' C g f
      exact (@leftUnitor_whiskerRight O (bicat B) C B' A g f).symm
    · intro A B' C g f
      exact (@rightUnitor_comp O (bicat B) C B' A g f).symm
    · intro A
      exact @unitors_equal O (bicat B) A
  · intro D
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro A B C D' h₁ h₂ v₁ v₂ σ
      constructor
      · rw [D.hSq_lunit, D.act_comp]
        simp only [TwoIso.to_inv, D.V.vcomp_id_left, D.act_id]
      constructor
      · rw [D.hSq_runit, D.act_comp]
        simp only [TwoIso.to_inv, D.V.vcomp_id_left, D.act_id]
      constructor
      · rw [D.vSq_lunit, D.act_comp]
        simp only [TwoIso.to_inv, D.H.vcomp_id_left, D.act_id]
      · rw [D.vSq_runit, D.act_comp]
        simp only [TwoIso.to_inv, D.H.vcomp_id_left, D.act_id]
    · intro A
      rw [D.id_sq_compat]
    · intro A B h
      exact D.act_id _
    · intro A B h h' h'' β α
      simp only [embedH, D.act_comp, D.H.vcomp_id_left, D.V.vcomp_id_left]
    · intros
      apply D.sq_interchange
