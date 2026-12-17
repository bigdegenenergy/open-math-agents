import OMAStatements.S_mo_474030

open OMA.S_mo_474030

namespace OMA.P_mo_474030

theorem faExt {G : Grp} (η θ : FiberAut G) (h : ∀ A a, η.app A a = θ.app A a) : η = θ := by
  obtain ⟨app1, inv1, li1, ri1, nat1⟩ := η
  obtain ⟨app2, inv2, li2, ri2, nat2⟩ := θ
  have hA : app1 = app2 := funext fun A => funext fun a => h A a
  subst hA
  have hI : inv1 = inv2 := funext fun A => funext fun a => by
    calc inv1 A a = inv1 A (app1 A (inv2 A a)) := by rw [ri2]
      _ = inv2 A a := li1 _ _
  subst hI
  rfl

def regAct (G : Grp) : GAction G where
  Carrier := G.Carrier
  act := G.mul
  act_one := G.one_mul
  act_mul := G.mul_assoc

def orbHom (G : Grp) (A : GAction G) (a : A.Carrier) : GActionHom (regAct G) A where
  toFun := fun g => A.act g a
  map_act := fun g h => A.act_mul g h a

theorem fniExt {X : Groupoid} {x y : X.Obj} (η θ : FiberNatIso X x y)
    (h : ∀ F a, η.app F a = θ.app F a) : η = θ := by
  obtain ⟨app1, inv1, li1, ri1, nat1⟩ := η
  obtain ⟨app2, inv2, li2, ri2, nat2⟩ := θ
  have hA : app1 = app2 := funext fun F => funext fun a => h F a
  subst hA
  have hI : inv1 = inv2 := funext fun F => funext fun b => by
    calc inv1 F b = inv1 F (app1 F (inv2 F b)) := by rw [ri2]
      _ = inv2 F b := li1 _ _
  subst hI
  rfl

def yon (X : Groupoid) (x : X.Obj) : LocalSys X where
  obj := fun y => X.Hom x y
  map := fun f a => X.comp f a
  map_id := fun _ a => X.id_comp a
  map_comp := fun g f a => X.comp_assoc g f a

def yonHom (X : Groupoid) (x : X.Obj) (F : LocalSys X) (a : F.obj x) :
    LocalSysHom (yon X x) F where
  app := fun _ h => F.map h a
  nat := fun f h => F.map_comp f h a

theorem ab_cancel (A : AbGrp) {c a b : A.Carrier} (h : A.add c a = A.add c b) : a = b := by
  have e : ∀ x, A.add (A.neg c) (A.add c x) = x := fun x => by
    rw [← A.add_assoc, A.add_comm (A.neg c) c, A.add_neg, A.zero_add]
  calc a = A.add (A.neg c) (A.add c a) := (e a).symm
    _ = A.add (A.neg c) (A.add c b) := by rw [h]
    _ = b := e b

theorem ab_neg_add (A : AbGrp) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply ab_cancel A (c := A.add a b)
  rw [A.add_neg (A.add a b), A.add_assoc, A.add_comm (A.neg a) (A.neg b), ← A.add_assoc b,
    A.add_neg b, A.zero_add, A.add_neg a]

theorem ab_neg_neg (A : AbGrp) (a : A.Carrier) : A.neg (A.neg a) = a :=
  ab_cancel A (c := A.neg a) (by rw [A.add_neg (A.neg a), A.add_comm (A.neg a) a, A.add_neg a])

theorem hom_zero {G : Grp} {V W : LinRep G} (f : LinRepHom V W) : f.toFun V.ab.zero = W.ab.zero := by
  have h : W.ab.add (f.toFun V.ab.zero) W.ab.zero =
      W.ab.add (f.toFun V.ab.zero) (f.toFun V.ab.zero) := by
    rw [W.ab.add_zero, ← f.map_add, V.ab.add_zero]
  exact (ab_cancel _ h).symm

theorem hom_neg {G : Grp} {V W : LinRep G} (f : LinRepHom V W) (a : V.ab.Carrier) :
    f.toFun (V.ab.neg a) = W.ab.neg (f.toFun a) := by
  apply ab_cancel W.ab (c := f.toFun a)
  rw [← f.map_add, V.ab.add_neg, W.ab.add_neg, hom_zero]

def idAut : LinFiberAut trivGrp where
  app := fun _ a => a
  inv := fun _ a => a
  map_add := fun _ _ _ => rfl
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl
  nat := fun _ _ => rfl

def negAut : LinFiberAut trivGrp where
  app := fun V a => V.ab.neg a
  inv := fun V a => V.ab.neg a
  map_add := fun V a b => ab_neg_add V.ab a b
  left_inv := fun V a => ab_neg_neg V.ab a
  right_inv := fun V a => ab_neg_neg V.ab a
  nat := fun f a => hom_neg f a

theorem int_additive (e : Int → Int) (hadd : ∀ a b, e (a + b) = e a + e b) (h1 : e 1 = 1) :
    ∀ n, e n = n := by
  have h0 : e 0 = 0 := by
    have := hadd 0 0
    rw [Int.add_zero] at this
    omega
  have hnat : ∀ k : Nat, e (k : Int) = k := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      have h := hadd (k : Int) 1
      have e1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [e1, h, ih, h1]
  have hneg : ∀ m, e (-m) = -(e m) := fun m => by
    have := hadd m (-m)
    rw [Int.add_right_neg, h0] at this
    omega
  intro n
  cases n with
  | ofNat k => exact hnat k
  | negSucc k =>
    have e1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [Int.negSucc_eq, hneg, ← e1, hnat]

def toPtF (F : LocalSys2 k2Z2) : LocalSys2 pt2 where
  obj := F.obj
  map1 := F.map1
  map1_id := F.map1_id
  map1_comp := F.map1_comp
  map2_eq := fun _ _ => rfl

def fromPtF (F : LocalSys2 pt2) : LocalSys2 k2Z2 where
  obj := F.obj
  map1 := F.map1
  map1_id := F.map1_id
  map1_comp := F.map1_comp
  map2_eq := fun _ _ => rfl

def z2Grpd : Groupoid where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun g f => xor g f
  inv := fun f => f
  id_comp := fun f => by cases f <;> rfl
  comp_id := fun f => by cases f <;> rfl
  comp_assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl
  inv_comp := fun f => by cases f <;> rfl
  comp_inv := fun f => by cases f <;> rfl

def z2L : GrpdLocalSys2 k2Z2 where
  fiber := fun _ => z2Grpd
  map2 := fun a _ => a
  map2_id := fun _ _ => rfl
  map2_vcomp := fun _ _ _ _ => rfl

end OMA.P_mo_474030

open OMA.P_mo_474030 in
theorem OMA.solution : type_of% @OMA.S_mo_474030.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro G
    refine ⟨fun η => η.app (regAct G) G.one, ?_, ?_, ?_, ?_⟩
    · exact faExt _ _ (fun A a => A.act_one a)
    · exact fun g h => faExt _ _ (fun A a => A.act_mul g h a)
    · exact fun g => G.mul_one g
    · intro η
      apply faExt
      intro A a
      have h1 := η.nat (orbHom G A a) G.one
      have h2 : η.app A (A.act G.one a) = η.app A a := by rw [A.act_one]
      exact h1.trans h2
  · intro X
    refine ⟨fun x => fniExt _ _ (fun F a => F.map_id x a),
      fun x y z g f => fniExt _ _ (fun F a => F.map_comp g f a), fun x y => ?_⟩
    refine ⟨fun η => η.app (yon X x) (X.id x), fun γ => X.comp_id γ, ?_⟩
    intro η
    apply fniExt
    intro F a
    have h1 := η.nat (yonHom X x F a) (X.id x)
    have h2 : η.app F (F.map (X.id x) a) = η.app F a := by rw [F.map_id]
    exact h1.trans h2
  · refine ⟨idAut, negAut, fun h => ?_⟩
    have := congrArg (fun η : LinFiberAut trivGrp => η.app intUnitRep (1 : Int)) h
    change (1 : Int) = Int.neg 1 at this
    exact absurd this (by decide)
  · intro η h1 n
    exact int_additive (fun n => η.app intUnitRep n) (fun a b => η.map_add intUnitRep a b) h1 n
  · exact ⟨toPtF, fromPtF, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨false, true, z2L, (), fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
