import OMAStatements.S_mo_390379

open CategoryTheory OMA.S_mo_390379

namespace OMA.P_mo_390379

universe v₁ u₁ v₂ u₂

variable {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [Category.{v₂} C]
variable {p : C ⥤ B} {S T U : B} {s : p.Fiber S} {t : p.Fiber T}

def fiberAut (a : Aut s.1) (ha : p.IsHomLift (𝟙 S) a.hom) : Aut s where
  hom := ⟨a.hom, ha⟩
  inv := ⟨a.inv, IsHomLift.lift_id_inv p S a⟩
  hom_inv_id := Subtype.ext a.hom_inv_id
  inv_hom_id := Subtype.ext a.inv_hom_id

def act (g : StackAut p S s) (pt : FiberProdPt p s t U) : FiberProdPt p s t U :=
  ⟨pt.1, pt.2.1 ≫ g.1.2.hom, pt.2.2⟩

lemma act_one (pt : FiberProdPt p s t U) : act (1 : StackAut p S s) pt = pt := by
  rcases pt with ⟨x, a, b⟩
  change (⟨x, a ≫ 𝟙 s.1, b⟩ : FiberProdPt p s t U) = ⟨x, a, b⟩
  rw [Category.comp_id]

lemma act_mul (g h : StackAut p S s) (pt : FiberProdPt p s t U) :
    act (g * h) pt = act g (act h pt) := by
  change (⟨pt.1, pt.2.1 ≫ (h.1.2.hom ≫ g.1.2.hom), pt.2.2⟩ : FiberProdPt p s t U) =
    ⟨pt.1, (pt.2.1 ≫ h.1.2.hom) ≫ g.1.2.hom, pt.2.2⟩
  rw [Category.assoc]

lemma act_rel (g : StackAut p S s) {x y : FiberProdPt p s t U}
    (h : fiberProdRel p s t U x y) : fiberProdRel p s t U (act g x) (act g y) := by
  rcases h with ⟨i, ha, hb⟩
  exact ⟨i, by change i.hom.1 ≫ (y.2.1 ≫ g.1.2.hom) = x.2.1 ≫ g.1.2.hom
               rw [← Category.assoc, ha], hb⟩

def quotAct (g : StackAut p S s) (q : Quotient (fiberProdSetoid p s t U)) :
    Quotient (fiberProdSetoid p s t U) :=
  Quotient.liftOn q (fun x => Quotient.mk _ (act g x))
    (fun _ _ h => Quotient.sound (act_rel g h))

end OMA.P_mo_390379

open OMA.P_mo_390379

theorem OMA.solution : type_of% @OMA.S_mo_390379.main := by
  intro B _ C _ p hiso S s
  let fst : StackAut p S s →* Aut S := { toFun := fun g => g.1.1, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let snd : StackAut p S s →* Aut s.1 := { toFun := fun g => g.1.2, map_one' := rfl, map_mul' := fun _ _ => rfl }
  refine ⟨⟨MulEquiv.ofBijective snd ⟨?_, ?_⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro g h e
    change g.1.2 = h.1.2 at e
    apply Subtype.ext
    refine Prod.ext (Aut.ext ?_) e
    have hg := g.2
    have hh := h.2
    rw [IsHomLift.fac p g.1.1.hom g.1.2.hom,
        IsHomLift.fac p h.1.1.hom h.1.2.hom]
    exact congrArg (fun a : Aut s.1 => eqToHom s.2.symm ≫ p.map a.hom ≫ eqToHom s.2) e
  · intro a
    let e := eqToIso s.2
    let b : Aut S := (e.symm.trans (p.mapIso a)).trans e
    exact ⟨⟨(b, a), IsHomLift.of_fac p b.hom a.hom s.2 s.2 (Category.assoc _ _ _)⟩, rfl⟩
  · let map := (Functor.Fiber.fiberInclusion (p := p) (S := S)).mapAut s
    let incl : VerticalAut p S s →* StackAut p S s :=
      { toFun := fun a => ⟨(1, map a), a.hom.2⟩
        map_one' := Subtype.ext (Prod.ext rfl map.map_one)
        map_mul' := fun a b => Subtype.ext (Prod.ext ((one_mul (1 : Aut S)).symm) (map.map_mul a b)) }
    refine ⟨fst, fun _ => rfl, incl, ?_, ?_⟩
    · intro a b h
      apply Aut.ext
      apply Subtype.ext
      exact congrArg (fun g : StackAut p S s => g.1.2.hom) h
    · intro g
      constructor
      · intro h
        change g.1.1 = 1 at h
        have hg := g.2
        rw [h] at hg
        refine ⟨fiberAut g.1.2 hg, Subtype.ext (Prod.ext h.symm ?_)⟩
        exact Aut.ext rfl
      · rintro ⟨a, rfl⟩
        rfl
  · intro φ ψ
    exact hiso φ ψ.1 ψ.2
  · intro φ ψ₁ ψ₂
    have h₁ : IsIso ψ₁.1 := hiso φ ψ₁.1 ψ₁.2
    have h₂ : IsIso ψ₂.1 := hiso φ ψ₂.1 ψ₂.2
    let a : Aut s.1 := (asIso ψ₂.1).trans (asIso ψ₁.1).symm
    have hl₁ : p.IsHomLift φ.hom (asIso ψ₁.1).hom := ψ₁.2
    have hl₂ : p.IsHomLift φ.hom (asIso ψ₂.1).hom := ψ₂.2
    have hi := IsHomLift.inv_lift_inv p φ (asIso ψ₁.1)
    have hl := IsHomLift.comp p φ.hom φ.inv (asIso ψ₂.1).hom (asIso ψ₁.1).inv
    rw [φ.hom_inv_id] at hl
    let α := fiberAut a hl
    refine ⟨α, ?_, ?_⟩
    · change (ψ₂.1 ≫ (asIso ψ₁.1).inv) ≫ (asIso ψ₁.1).hom = ψ₂.1
      simp
    · intro b hb
      change b.hom.1 ≫ ψ₁.1 = ψ₂.1 at hb
      apply Aut.ext
      apply Subtype.ext
      change b.hom.1 = ψ₂.1 ≫ (asIso ψ₁.1).inv
      rw [← hb]
      simp [Category.assoc]
  · intro T t U
    refine ⟨{ smul := act, one_smul := act_one, mul_smul := act_mul }, ?_, ?_⟩
    · intro g pt
      refine ⟨rfl, ?_⟩
      have hg := g.2
      have hs := (IsHomLift.commSq p g.1.1.hom g.1.2.hom).w
      rw [p.map_comp, Category.assoc, hs, ← Category.assoc]
    · refine ⟨{ smul := quotAct, mul_smul := ?_, one_smul := ?_ }, fun _ _ => rfl⟩
      · intro g h q
        refine Quotient.inductionOn q fun pt => ?_
        change Quotient.mk _ (act (g * h) pt) = Quotient.mk _ (act g (act h pt))
        rw [act_mul]
      · intro q
        refine Quotient.inductionOn q fun pt => ?_
        change Quotient.mk _ (act (1 : StackAut p S s) pt) = Quotient.mk _ pt
        rw [act_one]
