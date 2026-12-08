import OMAStatements.S_mo_390611

open OMA.S_mo_390611
open CategoryTheory

namespace OMA.P_mo_390611

universe u
variable (F : CommRingCat.{u} ⥤ Type u)

def sections : Subring (∀ R : CommRingCat.{u}, F.obj R → R) where
  carrier := {a | ∀ (R T : CommRingCat.{u}) (g : R ⟶ T) (x : F.obj R),
    a T (F.map g x) = g (a R x)}
  zero_mem' := by
    intro R T g x
    exact (map_zero g.hom).symm
  one_mem' := by
    intro R T g x
    exact (map_one g.hom).symm
  add_mem' := by
    intro a b ha hb R T g x
    change a T (F.map g x) + b T (F.map g x) = g (a R x + b R x)
    rw [ha R T g x, hb R T g x]
    exact (map_add g.hom _ _).symm
  mul_mem' := by
    intro a b ha hb R T g x
    change a T (F.map g x) * b T (F.map g x) = g (a R x * b R x)
    rw [ha R T g x, hb R T g x]
    exact (map_mul g.hom _ _).symm
  neg_mem' := by
    intro a ha R T g x
    change -a T (F.map g x) = g (-a R x)
    rw [ha R T g x]
    exact (map_neg g.hom _).symm

def sectionEquiv : (F ⟶ forget CommRingCat.{u}) ≃ sections F where
  toFun a := ⟨fun R x => a.app R x, fun R T g x => a.naturality_apply g x⟩
  invFun a := {
    app := fun R => ↾fun x => a.val R x
    naturality := by
      intro R T g
      apply ConcreteCategory.ext_apply
      intro x
      exact a.property R T g x }
  left_inv := by
    intro a
    apply NatTrans.ext
    funext R
    apply ConcreteCategory.ext_apply
    intro x
    rfl
  right_inv := by intro a; rfl

def evalSection (R : CommRingCat.{u}) (x : F.obj R) : sections F →+* R :=
  (Pi.evalRingHom (fun _ : F.obj R => R) x).comp
    ((Pi.evalRingHom (fun T : CommRingCat.{u} => F.obj T → T) R).comp (sections F).subtype)

def sectionMap (S : CommRingCat.{u}) (α : F ⟶ coyoneda.obj (Opposite.op S)) :
    S →+* sections F where
  toFun s := ⟨fun R x => (show CommRingCat.Hom S R from α.app R x).hom s, by
    intro R T g x
    have h := α.naturality_apply g x
    exact congrArg (fun k : S ⟶ T => k s) h⟩
  map_zero' := by
    apply Subtype.ext
    funext R x
    exact map_zero (α.app R x : S ⟶ R).hom
  map_one' := by
    apply Subtype.ext
    funext R x
    exact map_one (α.app R x : S ⟶ R).hom
  map_add' a b := by
    apply Subtype.ext
    funext R x
    exact map_add (α.app R x : S ⟶ R).hom a b
  map_mul' a b := by
    apply Subtype.ext
    funext R x
    exact map_mul (α.app R x : S ⟶ R).hom a b

theorem fromSmall (h : HasSmallGlobalSections F) :
    ∃ (A : CommRingCat.{u}) (η : F ⟶ coyoneda.obj (Opposite.op A)),
      ∀ (S : CommRingCat.{u}) (α : F ⟶ coyoneda.obj (Opposite.op S)),
        ∃! f : S ⟶ A, η ≫ coyoneda.map (Quiver.Hom.op f) = α := by
  letI : Small.{u} (F ⟶ forget CommRingCat.{u}) := h
  letI : Small.{u} (sections F) := small_map (sectionEquiv F).symm
  let A := CommRingCat.of (Shrink.{u} (sections F))
  let e : A ≃+* sections F := Shrink.ringEquiv _
  let η : F ⟶ coyoneda.obj (Opposite.op A) := {
    app := fun R => ↾fun x => CommRingCat.ofHom ((evalSection F R x).comp e.toRingHom)
    naturality := by
      intro R T g
      apply ConcreteCategory.ext_apply
      intro x
      apply ConcreteCategory.ext_apply
      intro a
      exact (e a).property R T g x }
  refine ⟨A, η, ?_⟩
  intro S α
  let f : S ⟶ A := CommRingCat.ofHom (e.symm.toRingHom.comp (sectionMap F S α))
  refine ⟨f, ?_, ?_⟩
  · apply NatTrans.ext
    funext R
    apply ConcreteCategory.ext_apply
    intro x
    apply ConcreteCategory.ext_apply
    intro s
    change evalSection F R x (e (e.symm (sectionMap F S α s))) = (show CommRingCat.Hom S R from α.app R x).hom s
    rw [e.apply_symm_apply]
    rfl
  · intro g hg
    apply ConcreteCategory.ext_apply
    intro s
    apply e.injective
    change e (g s) = e (e.symm (sectionMap F S α s))
    rw [e.apply_symm_apply]
    apply Subtype.ext
    funext R x
    exact congrArg (fun t : F ⟶ coyoneda.obj (Opposite.op S) => (show CommRingCat.Hom S R from t.app R x).hom s) hg

theorem toSmall (A : CommRingCat.{u}) (η : F ⟶ coyoneda.obj (Opposite.op A))
    (h : ∀ (S : CommRingCat.{u}) (α : F ⟶ coyoneda.obj (Opposite.op S)),
      ∃! f : S ⟶ A, η ≫ coyoneda.map (Quiver.Hom.op f) = α) : HasSmallGlobalSections F := by
  let P := CommRingCat.free.obj (PUnit : Type u)
  let adj := CommRingCat.adj.{u}
  let τ : coyoneda.obj (Opposite.op P) ⟶ forget CommRingCat.{u} := {
    app := fun R => ↾fun k => (adj.homEquiv PUnit R k) PUnit.unit
    naturality := by
      intro R T g
      apply ConcreteCategory.ext_apply
      intro k
      exact congrArg (fun m : (PUnit : Type u) ⟶ (forget CommRingCat).obj T => m PUnit.unit)
        (adj.homEquiv_naturality_right k g) }
  letI : Small.{u} (P ⟶ A) := small_self _
  apply small_of_surjective.{u} (f := fun f : P ⟶ A => (η ≫ coyoneda.map (Quiver.Hom.op f)) ≫ τ)
  intro β
  let α : F ⟶ coyoneda.obj (Opposite.op P) := {
    app := fun R => ↾fun x => (adj.homEquiv PUnit R).symm (↾fun _ => β.app R x)
    naturality := by
      intro R T g
      apply ConcreteCategory.ext_apply
      intro x
      change (adj.homEquiv PUnit T).symm (↾fun _ => β.app T (F.map g x)) =
        (adj.homEquiv PUnit R).symm (↾fun _ => β.app R x) ≫ g
      rw [← adj.homEquiv_naturality_right_symm]
      congr 1
      apply ConcreteCategory.ext_apply
      intro y
      exact β.naturality_apply g x }
  obtain ⟨f, hf, _⟩ := h P α
  refine ⟨f, ?_⟩
  change (η ≫ coyoneda.map (Quiver.Hom.op f)) ≫ τ = β
  rw [hf]
  apply NatTrans.ext
  funext R
  apply ConcreteCategory.ext_apply
  intro x
  change (adj.homEquiv PUnit R ((adj.homEquiv PUnit R).symm
    (↾fun _ => β.app R x))) PUnit.unit = β.app R x
  rw [Equiv.apply_symm_apply]
  rfl

end OMA.P_mo_390611

theorem OMA.solution : type_of% @OMA.S_mo_390611.main := by
  intro F
  constructor
  · exact OMA.P_mo_390611.fromSmall F
  · rintro ⟨A, η, h⟩
    exact OMA.P_mo_390611.toSmall F A η h
