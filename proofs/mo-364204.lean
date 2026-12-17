import OMAStatements.S_mo_364204
import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

open OMA.S_mo_364204

namespace OMA.P_mo_364204

def nsm (M : AbGroup) : Nat → M.G → M.G
  | 0, _ => M.zero
  | n + 1, x => M.add (nsm M n x) x

def zsm (M : AbGroup) : Int → M.G → M.G
  | Int.ofNat n, x => nsm M n x
  | Int.negSucc n, x => M.neg (nsm M (n + 1) x)

instance instACG (M : AbGroup) : AddCommGroup M.G where
  add := M.add
  zero := M.zero
  neg := M.neg
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := M.add_zero
  add_comm := M.add_comm
  neg_add_cancel := fun a => (M.add_comm _ _).trans (M.add_neg a)
  nsmul := nsm M
  zsmul := zsm M

theorem add_def (M : AbGroup) (a b : M.G) : M.add a b = a + b := rfl
theorem neg_def (M : AbGroup) (a : M.G) : M.neg a = -a := rfl
theorem zero_def (M : AbGroup) : M.zero = (0 : M.G) := rfl

theorem hom_add {M N : AbGroup} (φ : AbHom M N) (a b : M.G) :
    φ.toFun (a + b) = φ.toFun a + φ.toFun b := φ.map_add a b
theorem hom_neg {M N : AbGroup} (φ : AbHom M N) (a : M.G) :
    φ.toFun (-a) = -φ.toFun a := φ.map_neg a
theorem hom_zero {M N : AbGroup} (φ : AbHom M N) :
    φ.toFun 0 = 0 := φ.map_zero
theorem hom_sub {M N : AbGroup} (φ : AbHom M N) (a b : M.G) :
    φ.toFun (a - b) = φ.toFun a - φ.toFun b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hom_add, hom_neg]

theorem eq_of_neg_add {M : AbGroup} {a b : M.G} (h : M.add (M.neg a) b = M.zero) : a = b := by
  simp only [add_def, neg_def, zero_def] at h
  calc a = a + (-a + b) := by rw [h]; abel
    _ = b := by abel

theorem eq_add_neg_of_add_eq {M : AbGroup} {a b c : M.G} (h : M.add a b = c) :
    a = M.add c (M.neg b) := by
  simp only [add_def, neg_def] at h ⊢
  rw [← h]; abel

theorem alg1 {M : AbGroup} {a b c d : M.G} (h : M.add (M.add a b) c = d) :
    M.add a c = M.add d (M.neg b) := by
  simp only [add_def, neg_def] at h ⊢
  rw [← h]; abel

theorem add_eq_of_eq_add_neg {M : AbGroup} {a b c : M.G} (h : a = M.add c (M.neg b)) :
    M.add a b = c := by
  simp only [add_def, neg_def] at h ⊢
  rw [h]; abel

theorem alg2 {M : AbGroup} {a b c d : M.G} (h : M.add a c = M.add d (M.neg b)) :
    M.add (M.add a b) c = d := by
  simp only [add_def, neg_def] at h ⊢
  calc a + b + c = (a + c) + b := by abel
    _ = d + -b + b := by rw [h]
    _ = d := by abel

theorem neg_add_eq_zero_of_eq {M : AbGroup} {a b : M.G} (h : a = b) :
    M.add (M.neg a) b = M.zero := by
  simp only [add_def, neg_def, zero_def]
  rw [h]; abel

def zeroHom (M N : AbGroup) : AbHom M N where
  toFun := fun _ => N.zero
  map_zero := rfl
  map_add := fun _ _ => (N.zero_add N.zero).symm
  map_neg := fun _ => by
    show N.zero = N.neg N.zero
    simp only [neg_def, zero_def, neg_zero]

/-! Part 1 -/

def toLift {C : SmallCat} {A B C_ : ChainDiagram C} (u : ChainNatTrans B C_)
    (α : ChainNatTrans A C_)
    (H : FunctorialNullHomotopy (ChainNatTrans.comp (coneIncl u) α)) :
    Σ β : ChainNatTrans A B, FunctorialHomotopy α (ChainNatTrans.comp u β) :=
  ⟨{ app := fun X => {
        f := fun n => {
          toFun := fun x => (((H.atObj X).h n).toFun x).2
          map_zero := congrArg Prod.snd ((H.atObj X).h n).map_zero
          map_add := fun a b => congrArg Prod.snd (((H.atObj X).h n).map_add a b)
          map_neg := fun a => congrArg Prod.snd (((H.atObj X).h n).map_neg a) }
        comm := fun n x => by
          refine eq_of_neg_add ?_
          exact congrArg Prod.snd ((H.atObj X).atSucc n x) }
     nat := fun f n x => congrArg Prod.snd (H.nat f n x) },
   { atObj := fun X => {
        s := fun n => {
          toFun := fun x => (((H.atObj X).h n).toFun x).1
          map_zero := congrArg Prod.fst ((H.atObj X).h n).map_zero
          map_add := fun a b => congrArg Prod.fst (((H.atObj X).h n).map_add a b)
          map_neg := fun a => congrArg Prod.fst (((H.atObj X).h n).map_neg a) }
        at0 := fun x => by
          refine eq_add_neg_of_add_eq ?_
          exact (H.atObj X).at0 x
        atSucc := fun n x => by
          refine alg1 ?_
          exact congrArg Prod.fst ((H.atObj X).atSucc n x) }
     nat := fun f n x => congrArg Prod.fst (H.nat f n x) }⟩

def fromLift {C : SmallCat} {A B C_ : ChainDiagram C} (u : ChainNatTrans B C_)
    (α : ChainNatTrans A C_)
    (p : Σ β : ChainNatTrans A B, FunctorialHomotopy α (ChainNatTrans.comp u β)) :
    FunctorialNullHomotopy (ChainNatTrans.comp (coneIncl u) α) where
  atObj := fun X => {
    h := fun n => {
      toFun := fun x => (((p.2.atObj X).s n).toFun x, ((p.1.app X).f n).toFun x)
      map_zero := Prod.ext ((p.2.atObj X).s n).map_zero ((p.1.app X).f n).map_zero
      map_add := fun a b => Prod.ext (((p.2.atObj X).s n).map_add a b)
        (((p.1.app X).f n).map_add a b)
      map_neg := fun a => Prod.ext (((p.2.atObj X).s n).map_neg a)
        (((p.1.app X).f n).map_neg a) }
    at0 := fun x => add_eq_of_eq_add_neg ((p.2.atObj X).at0 x)
    atSucc := fun n x => Prod.ext (alg2 ((p.2.atObj X).atSucc n x))
      (neg_add_eq_zero_of_eq ((p.1.app X).comm n x)) }
  nat := fun f n x => Prod.ext (p.2.nat f n x) (p.1.nat f n x)

/-! Part 2 -/

def delta {C : SmallCat} {A D : ChainDiagram C} (τ : ChainNatTrans A D)
    (h : ∀ X : C.Obj, ChainNullHomotopy (τ.app X)) {X Y : C.Obj} (f : C.Hom X Y) :
    Shift1Map (A.obj X) (D.obj Y) where
  g := fun n => {
    toFun := fun x => ((D.obj Y).deg (n + 1)).add
      (((D.map f).f (n + 1)).toFun (((h X).h n).toFun x))
      (((D.obj Y).deg (n + 1)).neg (((h Y).h n).toFun (((A.map f).f n).toFun x)))
    map_zero := by
      simp only [add_def, neg_def, zero_def, hom_zero]; abel
    map_add := fun a b => by
      simp only [add_def, neg_def, hom_add]; abel
    map_neg := fun a => by
      simp only [add_def, neg_def, hom_neg]; abel }
  at0 := fun x => by
    have e1 := (D.map f).comm 0 (((h X).h 0).toFun x)
    have e2 := (h X).at0 x
    have e3 := τ.nat f 0 x
    have e4 := (h Y).at0 (((A.map f).f 0).toFun x)
    simp only [add_def, neg_def, zero_def, hom_add, hom_neg]
    rw [e1, e2, e3, e4]; abel
  atSucc := fun n x => by
    have e1 := (D.map f).comm (n + 1) (((h X).h (n + 1)).toFun x)
    have e2 := (A.map f).comm n x
    have e3 := (h X).atSucc n x
    have e4 := (h Y).atSucc n (((A.map f).f (n + 1)).toFun x)
    have e5 := τ.nat f (n + 1) x
    simp only [add_def, neg_def, zero_def, hom_add, hom_neg] at e3 e4 ⊢
    rw [e1, ← e2, eq_sub_of_add_eq e3, eq_sub_of_add_eq e4, hom_sub, e5]
    abel

theorem delta_apply {C : SmallCat} {A D : ChainDiagram C} (τ : ChainNatTrans A D)
    (h : ∀ X : C.Obj, ChainNullHomotopy (τ.app X)) {X Y : C.Obj} (f : C.Hom X Y)
    (n : Nat) (x : ((A.obj X).deg n).G) :
    ((delta τ h f).g n).toFun x =
      ((D.map f).f (n + 1)).toFun (((h X).h n).toFun x) +
        -(((h Y).h n).toFun (((A.map f).f n).toFun x)) := rfl

end OMA.P_mo_364204

open OMA.P_mo_364204 in
theorem OMA.solution : type_of% @OMA.S_mo_364204.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro C A B C_ u α
    exact ⟨toLift u α, fromLift u α, fun H => rfl, fun p => rfl⟩
  · intro C A D τ h
    refine ⟨@fun X Y f => delta τ h f, ?_, ?_, ?_⟩
    · intro X Y f n x
      rfl
    · intro X n x
      simp only [delta_apply, zero_def, D.map_id, A.map_id]
      abel
    · intro X Y Z g f n x
      simp only [delta_apply, D.map_comp, A.map_comp, add_def, hom_add, hom_neg]
      abel
  · intro C A D τ hτ hπ
    let h : ∀ X : C.Obj, ChainNullHomotopy (τ.app X) := fun X => Classical.choice (hτ X)
    exact ⟨{ atObj := h
             coh := fun {X Y} f =>
               let K := Classical.choice (hπ X Y (delta τ h f))
               ⟨K.k, K.at0, K.atSucc⟩ }⟩
  · intro x y φ
    cases x <;> cases y
    · exact ⟨{ h := fun n => zeroHom _ _, at0 := fun _ => rfl, atSucc := fun _ _ => rfl }⟩
    · refine ⟨{ h := fun n => zeroHom _ _, at0 := fun _ => rfl, atSucc := fun n x => ?_ }⟩
      cases n with
      | zero => exact ((φ.f 1).map_zero).symm
      | succ k => rfl
    · exact ⟨{ h := fun n => zeroHom _ _, at0 := fun _ => rfl, atSucc := fun _ _ => rfl }⟩
    · refine ⟨{ h := fun n => match n with
                  | 0 => φ.f 1
                  | _ + 1 => zeroHom _ _,
                at0 := fun _ => rfl, atSucc := fun n x => ?_ }⟩
      cases n with
      | zero => exact Int.zero_add _
      | succ k => rfl
  · rintro ⟨H⟩
    obtain ⟨k, hk0, -⟩ := H.coh (X := false) (Y := true) (PLift.up (Or.inl rfl))
    have e1 : (0 : Int) + (@id Int (((H.atObj true).h 0).toFun (1 : Int))) = 1 :=
      (H.atObj true).atSucc 0 (1 : Int)
    have e2 : (0 : Int) = (0 : Int) + -(@id Int (((H.atObj true).h 0).toFun (1 : Int))) :=
      hk0 (1 : Int)
    omega
  · rintro ⟨H⟩
    have e1 : (0 : Int) + (@id Int (((H.atObj true).h 0).toFun (1 : Int))) = 1 :=
      (H.atObj true).atSucc 0 (1 : Int)
    have e2 : (0 : Int) = (@id Int (((H.atObj true).h 0).toFun (1 : Int))) :=
      H.nat (X := false) (Y := true) (PLift.up (Or.inl rfl)) 0 (1 : Int)
    omega
  · rintro ⟨β, ⟨H⟩⟩
    have e1 : (0 : Int) + (@id Int (((H.atObj true).s 0).toFun (1 : Int))) = 1 + -(0 : Int) :=
      (H.atObj true).atSucc 0 (1 : Int)
    have e2 : (0 : Int) = (@id Int (((H.atObj true).s 0).toFun (1 : Int))) :=
      H.nat (X := false) (Y := true) (PLift.up (Or.inl rfl)) 0 (1 : Int)
    omega
