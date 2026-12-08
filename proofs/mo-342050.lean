import OMAStatements.S_mo_342050
import Mathlib.Tactic

open OMA.S_mo_342050

namespace OMA.P_mo_342050

def canonical {C : SmallCat} (M : MonadOn C) : ComparisonLift M where
  str X :=
    { coalg := M.map (M.eta X)
      alg_comm := (M.mu_nat (M.eta X)).symm
      counit := M.mu_map_eta X
      coassoc := by
        change C.comp (M.map (M.eta X)) (M.map (M.map (M.eta X))) =
          C.comp (M.map (M.eta X)) (M.map (M.eta (M.T X)))
        rw [← M.map_comp, ← M.map_comp, ← M.eta_nat] }
  map f :=
    { hom := M.map f
      alg_comm := (M.mu_nat f).symm
      coalg_comm := by
        change C.comp (M.map _) (M.map (M.map f)) = C.comp (M.map f) (M.map _)
        rw [← M.map_comp, ← M.map_comp, M.eta_nat] }
  map_id := M.map_id
  map_comp := M.map_comp
  forget_map := fun _ => rfl
  unit_compat := fun _ => rfl

theorem str_eq {C : SmallCat} {M : MonadOn C} {A : EMAlg M}
    (s t : CoEMStr M A) (h : s.coalg = t.coalg) : s = t := by
  cases s
  cases t
  cases h
  rfl

theorem hom_eq {C : SmallCat} {M : MonadOn C} {A B : CoEMObj M}
    (s t : CoEMHom A B) (h : s.hom = t.hom) : s = t := by
  cases s
  cases t
  cases h
  rfl

theorem uniqueLift {C : SmallCat} {M : MonadOn C} (L K : ComparisonLift M) : L = K := by
  have hs : L.str = K.str := by
    funext X
    apply str_eq
    rw [L.unit_compat, K.unit_compat, L.forget_map, K.forget_map]
  cases L with
  | mk ls lm li lc lf lu =>
    cases K with
    | mk ks km ki kc kf ku =>
      change ls = ks at hs
      subst ks
      have hm : @lm = @km := by
        funext X Y f
        apply hom_eq
        exact (lf f).trans (kf f).symm
      cases hm
      rfl

theorem alg_eq {C : SmallCat} (A : EMAlg (idMonad C)) :
    freeAlg (idMonad C) A.carrier = A := by
  have h : A.alg = C.id A.carrier := by
    exact (C.id_comp A.alg).symm.trans A.unit
  cases A with
  | mk X a u s =>
    change a = C.id X at h
    subst a
    rfl

theorem obj_eq {C : SmallCat} (L : ComparisonLift (idMonad C))
    (A : CoEMObj (idMonad C)) :
    (⟨freeAlg (idMonad C) A.toAlg.carrier, L.str A.toAlg.carrier⟩ : CoEMObj (idMonad C)) = A := by
  cases A with
  | mk a s =>
    have h := alg_eq a
    cases a with
    | mk X act u asso =>
      have ha : act = C.id X := (C.id_comp act).symm.trans u
      subst act
      congr 1
      apply str_eq
      have hc : s.coalg = C.id X := (C.comp_id s.coalg).symm.trans s.counit
      exact (L.unit_compat X).trans ((L.forget_map ((idMonad C).eta X)).trans hc.symm)

def objTy : Bool → Type
  | false => Bool
  | true => Unit

def testCat : SmallCat where
  Obj := Bool
  Hom X Y := objTy X → objTy Y
  id _ := fun x => x
  comp f g := fun x => g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def testMonad : MonadOn testCat where
  T _ := true
  map _ := fun _ => ()
  map_id _ := rfl
  map_comp _ _ := rfl
  eta _ := fun _ => ()
  eta_nat _ := rfl
  mu _ := fun _ => ()
  mu_nat _ := rfl
  mu_eta _ := rfl
  mu_map_eta _ := rfl
  mu_assoc _ := rfl

end OMA.P_mo_342050

open OMA.P_mo_342050

theorem OMA.solution : type_of% @OMA.S_mo_342050.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C M
    exact ⟨canonical M, trivial, fun L _ => uniqueLift L (canonical M)⟩
  · intro C M L
    constructor
    · intro h X Y f g e
      apply h f g
      apply hom_eq
      exact (L.forget_map f).trans (e.trans (L.forget_map g).symm)
    · intro h X Y f g e
      apply h f g
      exact (L.forget_map f).symm.trans ((congrArg CoEMHom.hom e).trans (L.forget_map g))
  · intro C L
    constructor
    · exact ⟨{
        toFun := fun X => ⟨freeAlg (idMonad C) X, L.str X⟩
        invFun := fun A => A.toAlg.carrier
        left_inv := fun _ => rfl
        right_inv := obj_eq L }⟩
    · intro X Y
      exact ⟨{
        toFun := L.map
        invFun := CoEMHom.hom
        left_inv := L.forget_map
        right_inv := fun f => hom_eq _ _ (L.forget_map f.hom) }⟩
  · refine ⟨testCat, testMonad, ?_⟩
    intro L hf
    let f : testCat.Hom false false := fun _ => false
    let g : testCat.Hom false false := fun _ => true
    have h : f = g := hf f g (hom_eq _ _ ((L.forget_map f).trans ((show testMonad.map f = testMonad.map g from rfl).trans (L.forget_map g).symm)))
    have hh := congrFun h false
    exact Bool.noConfusion hh
