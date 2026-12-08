import OMAStatements.S_mo_435600
import Mathlib.Tactic

open OMA.S_mo_435600

namespace OMA.P_mo_435600

instance : Subsingleton unitCat.Obj := by
  change Subsingleton PUnit
  infer_instance

instance (x y : unitCat.Obj) : Subsingleton (unitCat.Hom x y) := by
  change Subsingleton PUnit
  infer_instance

def toUnit (C : SmallCat) : Functor C unitCat where
  obj := fun _ => PUnit.unit
  map := fun _ => PUnit.unit
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

theorem funUnit (C : SmallCat) (F G : Functor C unitCat) : F = G := by
  cases F with
  | mk fo fm fi fc =>
    cases G with
    | mk go gm gi gc =>
      have h : fo = go := funext fun _ => Subsingleton.elim _ _
      cases h
      have h' : @fm = @gm := by
        funext X Y f
        apply Subsingleton.elim
      cases h'
      rfl

def unitTrans {C : SmallCat} (F G : Functor C unitCat) : NatTrans F G where
  app := fun _ => PUnit.unit
  naturality := fun _ => rfl

theorem transUnit {C : SmallCat} {F G : Functor C unitCat}
    (a b : NatTrans F G) : a = b := by
  cases a with
  | mk aa an =>
    cases b with
    | mk ba bn =>
      have h : aa = ba := funext fun _ => Subsingleton.elim _ _
      cases h
      rfl

def unitIso {C : SmallCat} (F G : Functor C unitCat) : NatIso F G where
  hom := unitTrans F G
  inv := unitTrans G F
  hom_inv := fun _ => rfl
  inv_hom := fun _ => rfl

theorem isoUnit {C : SmallCat} {F G : Functor C unitCat}
    (a b : NatIso F G) : a = b := by
  cases a with
  | mk ah ai _ _ =>
    cases b with
    | mk bh bi _ _ =>
      cases transUnit ah bh
      cases transUnit ai bi
      rfl

def targetNat {C : SmallCat} (P : IndexedCat C) : PseudoNat P (promote (termStrict C)) where
  comp := fun x => toUnit (P.fiber x)
  nat := fun _ => unitIso _ _

theorem targetNatUnique {C : SmallCat} {P : IndexedCat C}
    (a b : PseudoNat P (promote (termStrict C))) : a = b := by
  cases a with
  | mk ac an =>
    cases b with
    | mk bc bn =>
      have h : ac = bc := funext fun _ => funUnit _ _ _
      cases h
      have h' : @an = @bn := by
        funext x y f
        apply isoUnit
      cases h'
      rfl

def targetMod {C : SmallCat} {P : IndexedCat C}
    (a b : PseudoNat P (promote (termStrict C))) : Modification a b where
  app := fun x => unitTrans _ _
  compat := fun _ _ => rfl

theorem targetModUnique {C : SmallCat} {P : IndexedCat C}
    {a b : PseudoNat P (promote (termStrict C))}
    (m n : Modification a b) : m = n := by
  cases m with
  | mk ma mc =>
    cases n with
    | mk na nc =>
      have h : ma = na := funext fun _ => transUnit _ _
      cases h
      rfl

def boolCat : SmallCat where
  Obj := PUnit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun f g => f || g
  id_comp := by intros; rfl
  comp_id := by intros X Y f; cases f <;> rfl
  assoc := by intros W X Y Z f g h; cases f <;> cases g <;> cases h <;> rfl

def constBool : StrictCatFunctor unitCat where
  fiber := fun _ => boolCat
  reidx := fun _ => idFunctor boolCat
  reidx_id := fun _ => rfl
  reidx_comp := fun _ _ => rfl

def boolMod (b : Bool) :
    Modification (promoteNat (idStrictNat constBool)) (promoteNat (idStrictNat constBool)) where
  app := fun _ => {
    app := fun _ => b
    naturality := by
      intro X Y f
      change (f || b) = (b || f)
      cases f <;> cases b <;> rfl }
  compat := by
    intro x y f a
    change (false || b) = (b || false)
    cases b <;> rfl

end OMA.P_mo_435600

open OMA.P_mo_435600

theorem OMA.solution : type_of% @OMA.S_mo_435600.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C F G h
    cases F with
    | mk ff fm fi fc =>
      cases G with
      | mk gf gm gi gc =>
        unfold promote at h
        injection h with hf hm
        cases hf
        have hh : @fm = @gm := eq_of_heq hm
        cases hh
        rfl
  · intro C F G a b h
    cases a
    cases b
    unfold promoteNat at h
    injection h with hc
    cases hc
    rfl
  · intro C P
    constructor
    · exact ⟨targetNat P, trivial, fun _ _ => targetNatUnique _ _⟩
    · intro a b
      exact ⟨targetMod a b, trivial, fun _ _ => targetModUnique _ _⟩
  · refine ⟨unitCat, constBool, boolMod false, boolMod true, ?_⟩
    intro h
    have e := congrArg (fun m => (m.app PUnit.unit).app PUnit.unit) h
    change false = true at e
    cases e
