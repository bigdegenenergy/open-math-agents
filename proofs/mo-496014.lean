import OMAStatements.S_mo_496014

open OMA.S_mo_496014

namespace OMA.P_mo_496014

theorem isoEq {C : SmallCat} {x y : C.Obj} {i j : CatIso C x y}
    (hf : i.toFun = j.toFun) (hg : i.invFun = j.invFun) : i = j := by
  cases i
  cases j
  cases hf
  cases hg
  rfl

theorem coconeEq {J C : SmallCat} {D : Functor J C} {x : C.Obj}
    {c d : Cocone D x} (h : c.leg = d.leg) : c = d := by
  cases c
  cases d
  cases h
  rfl

theorem yoneda (F : FlaggedCat) (a b : F.G.toCat.Obj)
    (h : Nonempty (RepNatIso F.C (F.flag.obj a) (F.flag.obj b))) : WeakIso F a b := by
  obtain ⟨i⟩ := h
  refine ⟨⟨i.invFun _ (F.C.id _), i.toFun _ (F.C.id _), ?_, ?_⟩⟩
  · rw [← i.nat_inv, F.C.comp_id, i.left_inv]
  · rw [← i.nat_to, F.C.comp_id, i.right_inv]

theorem unique (F : FlaggedCat) (J : SmallCat) (D : Functor J F.C) (a b : F.G.toCat.Obj)
    (ha : IsWeakColimit F D a) (hb : IsWeakColimit F D b) : WeakIso F a b := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  obtain ⟨p, _, hp⟩ := hc (F.flag.obj b)
  obtain ⟨q, _, hq⟩ := hd (F.flag.obj a)
  have hpj j := congrArg (fun e : Cocone D (F.flag.obj b) => e.leg j) (hp d)
  have hqj j := congrArg (fun e : Cocone D (F.flag.obj a) => e.leg j) (hq c)
  change ∀ j, F.C.comp (p d) (c.leg j) = d.leg j at hpj
  change ∀ j, F.C.comp (q c) (d.leg j) = c.leg j at hqj
  refine ⟨⟨p d, q c, ?_, ?_⟩⟩
  · obtain ⟨r, hr, _⟩ := hc (F.flag.obj a)
    refine (Function.LeftInverse.injective hr) (coconeEq (funext fun j => ?_))
    change F.C.comp (F.C.comp (q c) (p d)) (c.leg j) = F.C.comp (F.C.id _) (c.leg j)
    rw [F.C.assoc, hpj, hqj, F.C.id_comp]
  · obtain ⟨r, hr, _⟩ := hd (F.flag.obj b)
    refine (Function.LeftInverse.injective hr) (coconeEq (funext fun j => ?_))
    change F.C.comp (F.C.comp (p d) (q c)) (d.leg j) = F.C.comp (F.C.id _) (d.leg j)
    rw [F.C.assoc, hqj, hpj, F.C.id_comp]

def point (C : SmallCat) (x : C.Obj) : Functor terminalCat C where
  obj := fun _ => x
  map := fun _ => C.id x
  map_id := fun _ => rfl
  map_comp := fun _ _ => (C.id_comp (C.id x)).symm

theorem pointColimit (F : FlaggedCat) (x : F.C.Obj) (b : F.G.toCat.Obj)
    (i : CatIso F.C x (F.flag.obj b)) : IsWeakColimit F (point F.C x) b := by
  refine ⟨⟨fun _ => i.toFun, fun _ => F.C.comp_id _⟩, fun y => ?_⟩
  refine ⟨fun c => F.C.comp (c.leg ()) i.invFun, ?_, ?_⟩
  · intro f
    change F.C.comp (F.C.comp f i.toFun) i.invFun = f
    rw [F.C.assoc, i.right_inv, F.C.comp_id]
  · intro c
    apply coconeEq
    funext j
    cases j
    change F.C.comp (F.C.comp (c.leg ()) i.invFun) i.toFun = c.leg ()
    erw [F.C.assoc, i.left_inv, F.C.comp_id]

theorem strongIff (F : FlaggedCat) :
    HasStrongUniqueColimits F ↔ (∀ a b, WeakIso F a b → StrongIso F a b) := by
  constructor
  · rintro H a b ⟨i⟩
    exact H terminalCat (point F.C (F.flag.obj a)) a b
      (pointColimit F _ a ⟨F.C.id _, F.C.id _, F.C.id_comp _, F.C.id_comp _⟩)
      (pointColimit F _ b i)
  · exact fun H J D a b ha hb => H a b (unique F J D a b ha hb)

theorem completeStrong (F : FlaggedCat) (H : IsComplete F) :
    (∀ a b, StrongIso F a b ↔ WeakIso F a b) ∧ HasStrongUniqueColimits F := by
  have lift (a b) (h : WeakIso F a b) : StrongIso F a b := by
    obtain ⟨i⟩ := h
    obtain ⟨g, _, _⟩ := H a b
    exact ⟨g i⟩
  exact ⟨fun a b => ⟨fun ⟨g⟩ => ⟨flagOnIso F g⟩, lift a b⟩, (strongIff F).2 lift⟩

def reflIso (C : SmallCat) (x : C.Obj) : CatIso C x x :=
  ⟨C.id x, C.id x, C.id_comp _, C.id_comp _⟩

def symmIso {C : SmallCat} {x y : C.Obj} (i : CatIso C x y) : CatIso C y x :=
  ⟨i.invFun, i.toFun, i.right_inv, i.left_inv⟩

def compIso {C : SmallCat} {x y z : C.Obj} (i : CatIso C y z) (j : CatIso C x y) :
    CatIso C x z :=
  ⟨C.comp i.toFun j.toFun, C.comp j.invFun i.invFun,
   by rw [C.assoc, ← C.assoc i.invFun, i.left_inv, C.id_comp, j.left_inv],
   by rw [C.assoc, ← C.assoc j.toFun, j.right_inv, C.id_comp, i.right_inv]⟩

def core (C : SmallCat) : Groupoid where
  toCat :=
    { Obj := C.Obj, Hom := CatIso C, id := reflIso C, comp := compIso
      id_comp := fun _ => isoEq (C.id_comp _) (C.comp_id _)
      comp_id := fun _ => isoEq (C.comp_id _) (C.id_comp _)
      assoc := fun _ _ _ => isoEq (C.assoc _ _ _) (C.assoc _ _ _).symm }
  inv := symmIso
  inv_comp := fun i => isoEq i.left_inv i.left_inv
  comp_inv := fun i => isoEq i.right_inv i.right_inv

def completed (C : SmallCat) : FlaggedCat :=
  ⟨core C, C, ⟨id, fun i => i.toFun, fun _ => rfl, fun _ _ => rfl⟩,
   fun x => ⟨x, ⟨reflIso C x⟩⟩⟩

def completionMap (F : FlaggedCat) : FlaggedMor F (completed F.C) where
  onG :=
    ⟨F.flag.obj, flagOnIso F,
     fun x => isoEq (F.flag.map_id x) (by
       change F.flag.map (F.G.inv (F.G.toCat.id x)) = F.C.id _
       have h := F.G.inv_comp (F.G.toCat.id x)
       rw [F.G.toCat.comp_id] at h
       rw [h, F.flag.map_id]),
     fun g f => isoEq (F.flag.map_comp g f) (by
       change F.flag.map (F.G.inv (F.G.toCat.comp g f)) =
         F.C.comp (F.flag.map (F.G.inv f)) (F.flag.map (F.G.inv g))
       rw [← F.flag.map_comp]
       congr 1
       have h : F.G.toCat.comp (F.G.toCat.comp g f)
           (F.G.toCat.comp (F.G.inv f) (F.G.inv g)) = F.G.toCat.id _ := by
         rw [F.G.toCat.assoc, ← F.G.toCat.assoc f, F.G.comp_inv f,
           F.G.toCat.id_comp, F.G.comp_inv g]
       calc
         F.G.inv (F.G.toCat.comp g f) =
             F.G.toCat.comp (F.G.inv (F.G.toCat.comp g f)) (F.G.toCat.id _) :=
           (F.G.toCat.comp_id _).symm
         _ = F.G.toCat.comp (F.G.inv f) (F.G.inv g) := by
           rw [← h, ← F.G.toCat.assoc, F.G.inv_comp, F.G.toCat.id_comp])⟩
  onC := ⟨id, id, fun _ => rfl, fun _ _ => rfl⟩
  comm_obj := fun _ => rfl
  comm_map := fun _ => rfl

end OMA.P_mo_496014

open OMA.P_mo_496014

theorem OMA.solution : type_of% @OMA.S_mo_496014.main := by
  have hc (C : SmallCat) : IsComplete (completed C) := fun _ _ => by
    refine ⟨id, fun i => ?_, fun i => ?_⟩ <;> exact isoEq rfl rfl
  refine ⟨yoneda, unique, strongIff, completeStrong, ?_, ?_, ?_⟩
  · exact fun F P H S a b ha hab => S a b ha ((H a b hab).1 ha)
  · intro F
    exact ⟨completed F.C, completionMap F, hc F.C,
      ⟨fun x => ⟨x, ⟨reflIso F.C x⟩⟩, fun _ _ => ⟨id, fun _ => rfl, fun _ => rfl⟩⟩,
      completeStrong _ (hc F.C)⟩
  · have w : WeakIso nonCompleteFlagged false true := ⟨reflIso terminalCat ()⟩
    have ns : ¬ StrongIso nonCompleteFlagged false true := fun ⟨h⟩ => Bool.noConfusion h.down
    have nc : ¬ HasStrongUniqueColimits nonCompleteFlagged :=
      fun h => ns ((strongIff _).1 h _ _ w)
    refine ⟨fun h => nc (completeStrong _ h).2, nc, ?_, ?_, w, ns⟩
    all_goals
      refine ⟨⟨fun j => j.elim, fun u => u.elim⟩, fun _ => ⟨fun _ => (), ?_, ?_⟩⟩
      · intro u
        cases u
        rfl
      · intro c
        exact coconeEq (funext fun j => j.elim)
