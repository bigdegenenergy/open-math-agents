import OMAStatements.S_mo_54278

open OMA.S_mo_54278
open AlgebraicTopology CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff

namespace OMA.P_mo_54278

universe u

lemma push_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (k : ℕ) (x : Chain X k) :
    pushChain (f ≫ g) k x = pushChain g k (pushChain f k x) := by
  change ((singularChains.map (f ≫ g)).f k) x =
    (((singularChains.map f).f k) ≫ ((singularChains.map g).f k)) x
  rw [Functor.map_comp]
  rfl

lemma boundary_push {X Y : TopCat.{u}} (f : X ⟶ Y)
    (k : ℕ) (x : Chain X (k + 1)) :
    chainBoundary Y k (pushChain f (k + 1) x) =
      pushChain f k (chainBoundary X k x) := by
  change (((singularChains.map f).f (k + 1)) ≫ (singularChains.obj Y).d (k + 1) k) x =
    (((singularChains.obj X).d (k + 1) k) ≫ (singularChains.map f).f k) x
  rw [HomologicalComplex.Hom.comm]

lemma boundary_boundary (X : TopCat.{u}) (k : ℕ) (x : Chain X (k + 1 + 1)) :
    chainBoundary X k (chainBoundary X (k + 1) x) = 0 := by
  change (((singularChains.obj X).d (k + 1 + 1) (k + 1)) ≫
    ((singularChains.obj X).d (k + 1) k)) x = 0
  rw [HomologicalComplex.d_comp_d]
  rfl

lemma push_inj {X Y : TopCat.{u}} (f : X ⟶ Y) [Mono f] (k : ℕ) :
    Function.Injective (pushChain f k) := by
  have : Mono (singularChains.map f) := inferInstance
  have : Mono ((singularChains.map f).f k) := inferInstance
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

lemma mono_inr_top {A B C : TopCat.{u}} (f : A ⟶ B) (g : A ⟶ C)
    (hf : Function.Injective f) : Mono (pushout.inr f g) := by
  let s := IsPushout.of_hasPushout f g
  have hs := Functor.map_isPushout (forget TopCat) s
  apply (TopCat.mono_iff_injective _).mpr
  exact Types.pushoutCocone_inr_injective_of_isColimit hs.isColimit hf

end OMA.P_mo_54278

open OMA.P_mo_54278

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_54278.main := by
  intro k M N tM tN t2M t2N scM scN chM chN manM manN chBM chBN manBM manBN
    hM hN hMImm hNImm φ iM iN f jM jN c m n bM bN hc hm hn _ _ _ hrel
  obtain ⟨v, a, h⟩ := hrel
  have hiM : Function.Injective iM := Subtype.val_injective
  have : Mono iN := (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  have : Mono jN := mono_inr_top iM (f ≫ iN) hiM
  have hj := push_inj (iN ≫ jN) k
  have hglue : iM ≫ jM = f ≫ (iN ≫ jN) := by
    rw [← Category.assoc]
    exact pushout.condition
  have hd := congrArg (chainBoundary (Glued φ) k) h
  simp only [map_sub, map_add, boundary_boundary, boundary_push, hc, hm, hn,
    zero_sub, zero_add] at hd
  rw [← push_comp iM jM, hglue, push_comp f (iN ≫ jN), ← push_comp iN jN,
    ← map_add] at hd
  refine ⟨-a, hj ?_⟩
  rw [map_neg, map_neg, ← hd, neg_neg]
