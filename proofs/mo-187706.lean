import OMAStatements.S_mo_187706
import Mathlib.Tactic

open OMA.S_mo_187706

namespace OMA.P_mo_187706

lemma over_iff {S : SmallCat} {a b s : S.Obj} (ha : a = s) (hb : b = s)
    (f : S.Hom a b) :
    S.comp f (eqToHom S ha.symm) = eqToHom S hb.symm ↔
      f = eqToHom S (ha.trans hb.symm) := by
  subst a
  subst b
  exact Iff.of_eq (congrArg (· = S.id s) (S.comp_id f))

lemma transport_cancel {S : SmallCat} {a b s t : S.Obj} (ha : a = s) (hb : b = s)
    (u : S.Hom b t) (v : S.Hom a t)
    (h : S.comp u (eqToHom S hb.symm) = S.comp v (eqToHom S ha.symm)) :
    S.comp u (eqToHom S (ha.trans hb.symm)) = v := by
  subst a
  subst b
  simpa only [eqToHom, S.comp_id] using h

lemma fiber_ext {X S : SmallCat} {p : CatFunctor X S} {s} {a b : FiberObj p s}
    {f g : FiberHom p s a b} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

lemma st_ext {X S : SmallCat} {p : CatFunctor X S} {s} {a b : StObj p s}
    {f g : StHom p s a b} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

lemma unst_ext {S : SmallCat} {P : Presheaf S} {a b : UnStObj P}
    {f g : UnStHom P a b} (h : f.baseHom = g.baseHom) : f = g := by
  cases f; cases g; cases h; rfl

theorem fibers {X S : SmallCat} (rf : RightFib X S) (s : S.Obj) :
    IsGroupoid (FiberCat rf.proj s) := by
  intro a b f
  let p := rf.proj
  let h := eqToHom S (b.over.trans a.over.symm)
  have hc : S.comp (p.map f.hom) h = p.map (X.id b.obj) := by
    rw [f.over_eq, p.map_id]
    exact transport_cancel b.over a.over _ _
      (((over_iff a.over b.over _).2 rfl).trans (S.id_comp _).symm)
  let g := rf.cartHom f.hom (X.id b.obj) h hc
  have hg := rf.cartComp f.hom (X.id b.obj) h hc
  have hm := rf.cartMap f.hom (X.id b.obj) h hc
  have hi : X.comp g f.hom = X.id a.obj := by
    apply rf.cartUniq f.hom
    · rw [← X.comp_assoc, hg, X.id_comp, X.comp_id]
    · rw [p.map_comp, hm, f.over_eq, p.map_id]
      exact transport_cancel a.over b.over _ _
        (((over_iff b.over a.over _).2 rfl).trans (S.id_comp _).symm)
  exact ⟨⟨g, hm⟩, fiber_ext hi, fiber_ext hg⟩

def changeMor {X S : SmallCat} {p : CatFunctor X S} {s t : S.Obj}
    (k : ∀ x, S.Hom t (p.obj x) → S.Hom s (p.obj x))
    (hk : ∀ (a b : StObj p t) (f : StHom p t a b),
      S.comp (p.map f.hom) (k a.obj a.mor) = k b.obj b.mor) :
    CatFunctor (StCat p t) (StCat p s) :=
  ⟨fun a => ⟨a.obj, k a.obj a.mor⟩, fun f => ⟨f.hom, hk _ _ f⟩,
    fun _ => rfl, fun _ _ => rfl⟩

lemma reindex_eq {X S : SmallCat} {p : CatFunctor X S} {s t : S.Obj}
    {k l : ∀ x, S.Hom t (p.obj x) → S.Hom s (p.obj x)} {hk hl}
    (h : k = l) : changeMor k hk = changeMor l hl := by
  subst l
  rfl

theorem retract {C D : SmallCat} (L : CatFunctor C D) (G : IsGroupoid C)
    (r : D.Obj → C.Obj) (e : (y : D.Obj) → D.Hom (L.obj (r y)) y)
    (lift : ∀ {a y}, D.Hom (L.obj a) y → C.Hom a (r y))
    (fac : ∀ {a y} (f : D.Hom (L.obj a) y), D.comp (e y) (L.map (lift f)) = f)
    (uniq : ∀ {a y} (f g : C.Hom a (r y)),
      D.comp (e y) (L.map f) = D.comp (e y) (L.map g) → f = g) :
    ∃ R, Nonempty (CatAdjunction L R) ∧
      Nonempty (NatIso (idFunctor C) (compFunctor R L)) ∧
      (∀ c, pi0Map R (pi0Map L c) = c) ∧ (∀ d, pi0Map L (pi0Map R d) = d) := by
  let R : CatFunctor D C :=
    ⟨r, fun {x y} f => lift (D.comp f (e x)),
      fun x => uniq _ _ (by rw [fac, L.map_id, D.id_comp, D.comp_id]),
      fun {x y z} g f => uniq _ _ (by
        rw [fac, L.map_comp, ← D.comp_assoc (e z), fac, D.comp_assoc g f,
          D.comp_assoc g (e y), fac])⟩
  have cNat {x y : D.Obj} (f : D.Hom x y) :
      D.comp (e y) (L.map (R.map f)) = D.comp f (e x) := fac _
  let u (x : C.Obj) : C.Hom x (r (L.obj x)) := lift (D.id (L.obj x))
  have uFac (x : C.Obj) : D.comp (e (L.obj x)) (L.map (u x)) = D.id (L.obj x) := fac _
  have uNat {x y : C.Obj} (f : C.Hom x y) :
      C.comp (R.map (L.map f)) (u x) = C.comp (u y) f := by
    apply uniq
    simp only [L.map_comp, ← D.comp_assoc, cNat, uFac, D.comp_assoc, D.comp_id, D.id_comp]
  have invEx (x : C.Obj) := G (u x)
  choose v vu uv using invEx
  have vNat {x y : C.Obj} (f : C.Hom x y) :
      C.comp f (v x) = C.comp (v y) (R.map (L.map f)) := by
    calc
      _ = C.comp (C.comp (v y) (u y)) (C.comp f (v x)) := by rw [vu, C.id_comp]
      _ = C.comp (v y) (C.comp (C.comp (u y) f) (v x)) := by
        rw [C.comp_assoc, C.comp_assoc]
      _ = _ := by rw [← uNat, C.comp_assoc, uv, C.comp_id]
  refine ⟨R, ⟨⟨⟨u, uNat⟩, ⟨e, fun f => (cNat f).symm⟩, uFac, ?_⟩⟩,
    ⟨⟨⟨u, uNat⟩, ⟨v, vNat⟩, uv, vu⟩⟩, ?_, ?_⟩
  · intro y
    apply uniq
    change D.comp (e y) (L.map (C.comp (R.map (e y)) (u (r y)))) =
      D.comp (e y) (L.map (C.id (r y)))
    rw [L.map_comp, ← D.comp_assoc, cNat, D.comp_assoc, uFac, D.comp_id, L.map_id, D.comp_id]
  · intro c
    induction c using Quot.ind with
    | _ x => exact (Quot.sound ⟨u x⟩).symm
  · intro d
    induction d using Quot.ind with
    | _ y => exact Quot.sound ⟨e y⟩

theorem straight {X S : SmallCat} (rf : RightFib X S) (s : S.Obj) :
    ∃ R, Nonempty (CatAdjunction (fiberIncl rf.proj s) R) ∧
      Nonempty (NatIso (idFunctor (FiberCat rf.proj s)) (compFunctor R (fiberIncl rf.proj s))) ∧
      (∀ c, pi0Map R (pi0Map (fiberIncl rf.proj s) c) = c) ∧
      (∀ d, pi0Map (fiberIncl rf.proj s) (pi0Map R d) = d) := by
  let p := rf.proj
  let r (y : StObj p s) : FiberObj p s := ⟨rf.liftObj y.obj s y.mor, rf.liftOver y.obj s y.mor⟩
  let e (y : StObj p s) : StHom p s ((fiberIncl p s).obj (r y)) y :=
    ⟨rf.liftHom y.obj s y.mor, rf.liftMap y.obj s y.mor⟩
  refine retract (fiberIncl p s) (fibers rf s) r e (fun {a y} f => ?_) ?_ ?_
  · let h := eqToHom S (a.over.trans (r y).over.symm)
    have hc : S.comp (p.map (e y).hom) h = p.map f.hom := by
      exact transport_cancel a.over (r y).over _ _ ((e y).comm.trans f.comm.symm)
    exact ⟨rf.cartHom (e y).hom f.hom h hc, rf.cartMap (e y).hom f.hom h hc⟩
  · intro a y f
    have hf := rf.cartComp (e y).hom f.hom
      (eqToHom S (a.over.trans (r y).over.symm))
      (transport_cancel a.over (r y).over _ _ ((e y).comm.trans f.comm.symm))
    exact st_ext hf
  · intro a y f g h
    cases f with
    | mk f hf =>
      cases g with
      | mk g hg =>
        congr 1
        exact rf.cartUniq (e y).hom f g (congrArg StHom.hom h) (hf.trans hg.symm)

def elements {S : SmallCat} (P : Presheaf S) : RightFib (UnStCat P) S where
  proj := unstProj P
  liftObj := fun x s g => ⟨s, P.map g x.elem⟩
  liftOver := fun _ _ _ => rfl
  liftHom := fun _ _ g => ⟨g, rfl⟩
  liftMap := fun _ _ _ => S.comp_id _
  cartHom := fun {x y z} u v h hc => ⟨h, by
    change S.Hom z.base y.base at h
    change S.comp u.baseHom h = v.baseHom at hc
    calc
      P.map h y.elem = P.map h (P.map u.baseHom x.elem) := congrArg (P.map h) u.pres.symm
      _ = P.map (S.comp u.baseHom h) x.elem := (P.map_comp _ _ _).symm
      _ = P.map v.baseHom x.elem := congrArg (fun k => P.map k x.elem) hc
      _ = z.elem := v.pres⟩
  cartComp := fun _ _ _ hc => unst_ext hc
  cartMap := fun _ _ _ _ => rfl
  cartUniq := fun _ _ _ _ h => unst_ext h

def group : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun g f => Bool.xor g f
  id_comp := fun f => by cases f <;> rfl
  comp_id := fun f => by cases f <;> rfl
  comp_assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl

def point : SmallCat :=
  ⟨Unit, fun _ _ => Unit, fun _ => (), fun _ _ => (), fun f => by cases f; rfl,
    fun f => by cases f; rfl, fun _ _ _ => rfl⟩

def groupRF : RightFib group point where
  proj := ⟨fun _ => (), fun _ => (), fun _ => rfl, fun _ _ => rfl⟩
  liftObj := fun _ _ _ => ()
  liftOver := fun _ s _ => by cases s; rfl
  liftHom := fun _ _ _ => false
  liftMap := fun _ _ g => by cases g; rfl
  cartHom := fun u v _ _ => Bool.xor u v
  cartComp := fun u v _ _ => by cases u <;> cases v <;> rfl
  cartMap := fun _ _ h _ => by cases h; rfl
  cartUniq := fun u f g h _ => by
    cases u <;> cases f <;> cases g <;> first | rfl | cases h

def arrow : SmallCat where
  Obj := Bool
  Hom := fun a b => PLift (a = true → b = true)
  id := fun _ => ⟨fun h => h⟩
  comp := fun g f => ⟨fun h => g.down (f.down h)⟩
  id_comp := fun _ => Subsingleton.elim _ _
  comp_id := fun _ => Subsingleton.elim _ _
  comp_assoc := fun _ _ _ => Subsingleton.elim _ _

end OMA.P_mo_187706

open OMA.P_mo_187706

theorem OMA.solution : type_of% @OMA.S_mo_187706.main := by
  refine ⟨fun _ _ => fibers, ⟨?_, ?_, fun _ _ => straight⟩, ?_, ?_, ?_⟩
  · intro X S p s
    exact reindex_eq (p := p)
      (k := fun _ m => S.comp m (S.id s)) (l := fun _ m => m)
      (hk := fun a b f => by rw [← S.comp_assoc, f.comm]) (hl := fun _ _ f => f.comm)
      (funext fun _ => funext fun m => S.comp_id m)
  · intro X S p s t u f g
    exact reindex_eq (p := p)
      (k := fun _ m => S.comp m (S.comp g f)) (l := fun _ m => S.comp (S.comp m g) f)
      (hk := fun a b m => by rw [← S.comp_assoc, m.comm])
      (hl := fun a b m => by rw [← S.comp_assoc, ← S.comp_assoc, m.comm])
      (funext fun _ => funext fun m => (S.comp_assoc m g f).symm)
  · intro S P
    refine ⟨elements P, rfl, fun s => ⟨fun a => ⟨⟨s, a⟩, rfl⟩,
      fun b => b.over ▸ b.obj.elem, fun _ => rfl, ?_⟩⟩
    rintro ⟨⟨t, a⟩, h⟩
    change t = s at h
    subst s
    rfl
  · exact ⟨group, point, groupRF, (), (), (), (), (), rfl, rfl, false, true,
      Bool.noConfusion, rfl, rfl⟩
  · let p : CatFunctor point arrow :=
      ⟨fun _ => true, fun _ => ⟨fun h => h⟩, fun _ => rfl, fun _ _ => rfl⟩
    exact ⟨point, arrow, p, false, fun b => Bool.noConfusion b.over, ⟨⟨(), ⟨fun _ => rfl⟩⟩⟩⟩
