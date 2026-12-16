import OMAStatements.S_mo_342924

open OMA.S_mo_342924

namespace OMA.P_mo_342924

variable {X : Type} {L : LocGrpd X} {H : Grpd X}

def append {x y z} : LocPath L x y → LocPath L y z → LocPath L x z
  | .nil _, q => q
  | .cons a p, q => .cons a (append p q)

theorem append_left {x y z} {p q : LocPath L x y} (h : MonRel L p q)
    (r : LocPath L y z) : MonRel L (append p r) (append q r) := by
  induction h with
  | refl p => exact .refl _
  | symm _ ih => exact .symm (ih r)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ r) (ih₂ r)
  | cons_congr a _ ih => exact .cons_congr a (ih r)
  | id_step p => exact .id_step _
  | mul_step h p => exact .mul_step h _

theorem append_right {x y z} (p : LocPath L x y) {q r : LocPath L y z}
    (h : MonRel L q r) : MonRel L (append p q) (append p r) := by
  induction p with
  | nil => exact h
  | cons a p ih => exact .cons_congr a (ih h)

theorem append_assoc {w x y z} (p : LocPath L w x) (q : LocPath L x y)
    (r : LocPath L y z) : append (append p q) r = append p (append q r) := by
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg (LocPath.cons a) (ih q)

theorem append_nil {x y} (p : LocPath L x y) : append p (.nil y) = p := by
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg (LocPath.cons a) ih

def reverse {x y} : LocPath L x y → LocPath L y x
  | .nil x => .nil x
  | .cons a p => append (reverse p) (.cons (L.inv a) (.nil _))

theorem reverse_cancel {x y} (p : LocPath L x y) :
    MonRel L (append (reverse p) p) (.nil y) ∧ MonRel L (append p (reverse p)) (.nil x) := by
  induction p with
  | nil => exact ⟨.refl _, .refl _⟩
  | cons a p ih =>
    constructor
    · simp only [reverse, append_assoc, append]
      exact .trans (append_right _ (.trans (.mul_step (L.pmul_inv_left a) _) (.id_step _))) ih.1
    · simp only [reverse, append]
      rw [← append_assoc]
      exact .trans (.cons_congr _ (append_left ih.2 _))
        (.trans (.mul_step (L.pmul_inv_right a) _) (.id_step _))

def monComp {x y z} (p : MonHom L x y) (q : MonHom L y z) : MonHom L x z :=
  Quot.lift (fun a => Quot.lift (fun b => Quot.mk _ (append a b))
    (fun _ _ h => Quot.sound (append_right a h)) q)
    (fun _ _ h => Quot.inductionOn q (fun b => Quot.sound (append_left h b))) p

theorem reverse_rel {x y} {a b : LocPath L x y} (h : MonRel L a b) :
    Quot.mk (@MonRel X L y x) (reverse a) = Quot.mk _ (reverse b) := by
  have e : append (reverse a) (append b (reverse b)) =
      append (append (reverse a) b) (reverse b) := (append_assoc _ _ _).symm
  apply Quot.sound
  rw [← append_nil (reverse a)]
  exact .trans (.symm (append_right _ (reverse_cancel b).2)) (by
    rw [e]
    exact .trans (append_left (append_right _ (.symm h)) _)
      (append_left (reverse_cancel a).1 _))

def mon {X : Type} (L : LocGrpd X) : Grpd X where
  Hom := MonHom L
  id x := Quot.mk _ (.nil x)
  comp := monComp
  inv p := Quot.lift (fun a => Quot.mk _ (reverse a)) (fun _ _ => reverse_rel) p
  id_comp p := Quot.inductionOn p (fun _ => rfl)
  comp_id p := Quot.inductionOn p (fun a => congrArg (Quot.mk _) (append_nil a))
  comp_assoc p q r := Quot.inductionOn p (fun a => Quot.inductionOn q (fun b =>
    Quot.inductionOn r (fun c => congrArg (Quot.mk _) (append_assoc a b c))))
  inv_comp p := Quot.inductionOn p (fun a => Quot.sound (reverse_cancel a).1)
  comp_inv p := Quot.inductionOn p (fun a => Quot.sound (reverse_cancel a).2)

def gen {x y} (a : L.Hom x y) : (mon L).Hom x y := Quot.mk _ (.cons a (.nil y))

theorem eval_rel (f : LocHom L (forgetGrpd H)) {x y} {p q : LocPath L x y}
    (h : MonRel L p q) : evalLocPath f p = evalLocPath f q := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cons_congr a _ ih => exact congrArg (H.comp (f.map a)) ih
  | id_step => simp [evalLocPath, f.map_id, forgetGrpd, H.id_comp]
  | mul_step h p =>
    have e := Option.some.inj (f.map_pmul h)
    exact (H.comp_assoc _ _ _).symm.trans (congrArg (fun u => H.comp u _) e)

theorem eval_append (f : LocHom L (forgetGrpd H)) {x y z}
    (p : LocPath L x y) (q : LocPath L y z) :
    evalLocPath f (append p q) = H.comp (evalLocPath f p) (evalLocPath f q) := by
  induction p with
  | nil => exact (H.id_comp _).symm
  | cons a p ih => exact (congrArg (H.comp (f.map a)) (ih q)).trans (H.comp_assoc _ _ _).symm

def extend (f : LocHom L (forgetGrpd H)) : GrpdHom (mon L) H where
  map := Quot.lift (evalLocPath f) (fun _ _ => eval_rel f)
  map_id _ := rfl
  map_comp p q := Quot.inductionOn p (fun a => Quot.inductionOn q (eval_append f a))

def locGen (L : LocGrpd X) : LocHom L (forgetGrpd (mon L)) where
  map := gen
  map_id _ := Quot.sound (.id_step _)
  map_inv a := by
    change gen (L.inv a) = (mon L).inv (gen a)
    have e : (mon L).comp (gen (L.inv a)) (gen a) = (mon L).id _ :=
      Quot.sound (.trans (.mul_step (L.pmul_inv_left a) _) (.id_step _))
    have h := congrArg (fun b => (mon L).comp b ((mon L).inv (gen a))) e
    rwa [(mon L).comp_assoc, (mon L).comp_inv, (mon L).comp_id, (mon L).id_comp] at h
  map_pmul h := congrArg some (Quot.sound (.mul_step h _))

def restrict (f : GrpdHom (mon L) H) := LocHom.comp (locGen L) (forgetGrpdMap f)

theorem extend_gen (f : LocHom L (forgetGrpd H)) {x y} (a : L.Hom x y) :
    (extend f).map (gen a) = f.map a := H.comp_id _

theorem grp_ext {G K : Grpd X} {f g : GrpdHom G K}
    (h : @GrpdHom.map _ _ _ f = @GrpdHom.map _ _ _ g) : f = g := by
  cases f
  cases g
  cases h
  rfl

theorem loc_ext {A B : LocGrpd X} {f g : LocHom A B}
    (h : @LocHom.map _ _ _ f = @LocHom.map _ _ _ g) : f = g := by
  cases f
  cases g
  cases h
  rfl

theorem eval_restrict (f : GrpdHom (mon L) H) {x y} (a : LocPath L x y) :
    evalLocPath (restrict f) a = f.map (Quot.mk _ a) := by
  induction a with
  | nil x => exact (f.map_id x).symm
  | cons b a ih =>
    exact (congrArg (H.comp (f.map (gen b))) ih).trans (f.map_comp (gen b) (Quot.mk _ a)).symm

theorem extend_restrict (f : GrpdHom (mon L) H) : extend (restrict f) = f := by
  apply grp_ext
  funext x y p
  exact Quot.inductionOn p (eval_restrict f)

theorem loc_part (X : Type) :
    ∃ (Mon : LocGrpd X → Grpd X)
      (MonMap : ∀ {L₁ L₂ : LocGrpd X}, LocHom L₁ L₂ → GrpdHom (Mon L₁) (Mon L₂))
      (toLoc : ∀ (L : LocGrpd X) (H : Grpd X), GrpdHom (Mon L) H → LocHom L (forgetGrpd H))
      (fromLoc : ∀ (L : LocGrpd X) (H : Grpd X), LocHom L (forgetGrpd H) → GrpdHom (Mon L) H),
      (∀ L x y, (Mon L).Hom x y = MonHom L x y) ∧
      (∀ L H Φ, fromLoc L H (toLoc L H Φ) = Φ) ∧
      (∀ L H f, toLoc L H (fromLoc L H f) = f) ∧
      (∀ {L₁ L₂ : LocGrpd X} (u : LocHom L₁ L₂) {H₁ H₂ : Grpd X} (v : GrpdHom H₁ H₂)
         (Φ : GrpdHom (Mon L₂) H₁),
        toLoc L₁ H₂ (GrpdHom.comp (GrpdHom.comp (MonMap u) Φ) v) =
          LocHom.comp (LocHom.comp u (toLoc L₂ H₁ Φ)) (forgetGrpdMap v)) := by
  refine ⟨mon, fun u => extend (LocHom.comp u (locGen _)), fun _ _ => restrict,
    fun _ _ => extend, fun _ _ _ => rfl, fun _ _ => extend_restrict, ?_, ?_⟩
  · intro L H f
    apply loc_ext
    funext x y a
    exact extend_gen f a
  · intro L₁ L₂ u H₁ H₂ v Φ
    apply loc_ext
    funext x y a
    exact congrArg (fun b => v.map (Φ.map b)) (extend_gen (LocHom.comp u (locGen _)) a)

variable {A B C : LocGerm X} {E F : X → Type}

def conj (s : ∀ x, Bij (E x) (F x)) : GrpdHom (isoGrpd E) (isoGrpd F) where
  map {x y} a := Bij.trans (Bij.symm (s x)) (Bij.trans a (s y))
  map_id x := by
    cases s x with
    | mk f g l r =>
      change Bij.mk (fun u => f (g u)) (fun u => f (g u)) _ _ = Bij.id _
      simp only [Bij.id]
      congr 1 <;> exact funext r
  map_comp {x y z} a b := by
    cases s x
    cases s y with
    | mk f g l r =>
      cases s z
      cases a
      cases b
      simp only [isoGrpd, Bij.trans, Bij.symm, l]

theorem reach_iff (A : LocGerm X) {x y} (g : Bij (A.stalk x) (A.stalk y)) :
    HolReach A g ↔ ∃ m : (mon A.loc).Hom x y, (extend A.rep).map m = g :=
  ⟨fun ⟨p, h⟩ => ⟨Quot.mk _ p, h⟩, fun ⟨m, h⟩ =>
    Quot.inductionOn (motive := fun m => (extend A.rep).map m = g → HolReach A g) m
      (fun p h => ⟨p, h⟩) h⟩

theorem reach_id (A : LocGerm X) (x : X) : HolReach A (Bij.id (A.stalk x)) := ⟨.nil x, rfl⟩

theorem reach_comp {x y z} {a : Bij (A.stalk x) (A.stalk y)}
    {b : Bij (A.stalk y) (A.stalk z)} (ha : HolReach A a) (hb : HolReach A b) :
    HolReach A (Bij.trans a b) := by
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  exact ⟨append p q, eval_append A.rep p q⟩

theorem reach_inv {x y} {a : Bij (A.stalk x) (A.stalk y)} (ha : HolReach A a) :
    HolReach A (Bij.symm a) := by
  obtain ⟨m, rfl⟩ := (reach_iff A a).mp ha
  exact (reach_iff A _).mpr ⟨(mon A.loc).inv m, (forgetGrpdMap (extend A.rep)).map_inv m⟩

def hol (A : LocGerm X) : GermGrpd X where
  stalk := A.stalk
  grpd := {
    Hom := fun x y => {a : Bij (A.stalk x) (A.stalk y) // HolReach A a}
    id := fun x => ⟨Bij.id _, reach_id A x⟩
    comp := fun a b => ⟨Bij.trans a.1 b.1, reach_comp a.2 b.2⟩
    inv := fun a => ⟨Bij.symm a.1, reach_inv a.2⟩
    id_comp := fun a => Subtype.ext ((isoGrpd A.stalk).id_comp a.1)
    comp_id := fun a => Subtype.ext ((isoGrpd A.stalk).comp_id a.1)
    comp_assoc := fun a b c => Subtype.ext ((isoGrpd A.stalk).comp_assoc a.1 b.1 c.1)
    inv_comp := fun a => Subtype.ext ((isoGrpd A.stalk).inv_comp a.1)
    comp_inv := fun a => Subtype.ext ((isoGrpd A.stalk).comp_inv a.1)
  }
  act := { map := Subtype.val, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }

theorem push_reach (f : LocGermHom A B) {x y} {g : Bij (A.stalk x) (A.stalk y)}
    (h : HolReach A g) : HolReach B ((conj f.stalkEquiv).map g) := by
  obtain ⟨p, rfl⟩ := h
  induction p with
  | nil x =>
    change HolReach B ((conj f.stalkEquiv).map ((isoGrpd A.stalk).id x))
    rw [(conj f.stalkEquiv).map_id]
    exact reach_id B x
  | cons a p ih =>
    change HolReach B ((conj f.stalkEquiv).map ((isoGrpd A.stalk).comp (A.rep.map a) (evalLocPath A.rep p)))
    exact ((conj f.stalkEquiv).map_comp (A.rep.map a) (evalLocPath A.rep p)).symm ▸
      reach_comp (f.germ_compat a) ih

def germComp (f : LocGermHom A B) (g : LocGermHom B C) : LocGermHom A C where
  stalkEquiv x := Bij.trans (f.stalkEquiv x) (g.stalkEquiv x)
  germ_compat a := by
    have h := push_reach g (f.germ_compat a)
    exact h

def toGerm {G : GermGrpd X} (f : GermGrpdHom G (hol A)) :
    LocGermHom (embedGerm G) A where
  stalkEquiv := f.stalkEquiv
  germ_compat a := f.intertwine a ▸ (f.grpdMap.map a).2

def holLift {G : GermGrpd X} (s : ∀ x, Bij (G.stalk x) (A.stalk x))
    (h : ∀ {x y} (a : G.grpd.Hom x y), HolReach A ((conj s).map (G.act.map a))) :
    GermGrpdHom G (hol A) where
  stalkEquiv := s
  grpdMap := {
    map := fun a => ⟨_, h a⟩
    map_id := fun x => Subtype.ext ((GrpdHom.comp G.act (conj s)).map_id x)
    map_comp := fun a b => Subtype.ext ((GrpdHom.comp G.act (conj s)).map_comp a b)
  }
  intertwine _ := rfl

def fromGerm {G : GermGrpd X} (f : LocGermHom (embedGerm G) A) :
    GermGrpdHom G (hol A) := holLift f.stalkEquiv f.germ_compat

def holMap (f : LocGermHom A B) : GermGrpdHom (hol A) (hol B) :=
  holLift f.stalkEquiv (fun a => push_reach f a.2)

theorem germ_right {G : GermGrpd X} (f : LocGermHom (embedGerm G) A) :
    toGerm (fromGerm f) = f := by cases f; rfl

theorem germ_ext {G K : GermGrpd X} {f g : GermGrpdHom G K}
    (hm : f.grpdMap = g.grpdMap) (hs : f.stalkEquiv = g.stalkEquiv) : f = g := by
  cases f
  cases g
  cases hm
  cases hs
  rfl

theorem germ_left {G : GermGrpd X} (f : GermGrpdHom G (hol A)) :
    fromGerm (toGerm f) = f := by
  apply germ_ext
  · apply grp_ext
    funext x y a
    exact Subtype.ext (f.intertwine a).symm
  · rfl

def compare (A : LocGerm X) : GrpdHom (mon A.loc) (hol A).grpd where
  map a := ⟨(extend A.rep).map a, (reach_iff A _).mpr ⟨a, rfl⟩⟩
  map_id x := Subtype.ext ((extend A.rep).map_id x)
  map_comp a b := Subtype.ext ((extend A.rep).map_comp a b)

theorem compare_surj (A : LocGerm X) {x y} (a : (hol A).grpd.Hom x y) :
    ∃ m : (mon A.loc).Hom x y, (compare A).map m = a := by
  obtain ⟨m, hm⟩ := (reach_iff A a.1).mp a.2
  exact ⟨m, Subtype.ext hm⟩

theorem compare_iff (A : LocGerm X) {x y} (a b : (mon A.loc).Hom x y) :
    (compare A).map a = (compare A).map b ↔ (extend A.rep).map a = (extend A.rep).map b :=
  ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩

def intGrpd (X : Type) : Grpd X where
  Hom _ _ := Int
  id _ := 0
  comp := Int.add
  inv := Int.neg
  id_comp := Int.zero_add
  comp_id := Int.add_zero
  comp_assoc := Int.add_assoc
  inv_comp a := Int.add_left_neg a
  comp_inv a := Int.add_right_neg a

def cycleWeight {x y : Fin 3} : CycleHom x y → Int
  | .step01 => 1
  | .step10 => -1
  | _ => 0

def cycleLocWeight : LocHom cycleLocGrpd (forgetGrpd (intGrpd (Fin 3))) where
  map := cycleWeight
  map_id _ := rfl
  map_inv a := by cases a <;> rfl
  map_pmul := fun {x y z} {a b c} h => by
    change CycleHom.pmul a b = some c at h
    cases a <;> cases b <;> simp [CycleHom.pmul] at h <;>
      try injection h with h <;> subst c
    all_goals
      change some (_ + _) = some (cycleWeight _) <;> simp [cycleWeight]

def cyclePath : LocPath cycleLocGrpd 0 0 :=
  .cons CycleHom.step01 (.cons CycleHom.step12 (.cons CycleHom.step20 (.nil 0)))

theorem cycle_ne : (Quot.mk _ cyclePath : (mon cycleLocGrpd).Hom 0 0) ≠ (mon cycleLocGrpd).id 0 := by
  intro h
  have e := congrArg (fun a => (extend cycleLocWeight).map a) h
  change (1 : Int) = 0 at e
  cases e

theorem unit_bij (a b : Bij Unit Unit) : a = b := by
  cases a
  cases b
  congr 1 <;> funext u <;> exact Subsingleton.elim _ _

end OMA.P_mo_342924

open OMA.P_mo_342924

theorem OMA.solution : type_of% @OMA.S_mo_342924.main := by
  refine ⟨loc_part, ?_, ?_⟩
  · intro X
    refine ⟨hol, holMap, germComp, fun _ _ => toGerm, fun _ _ => fromGerm,
      fun _ _ _ => rfl, fun _ _ => germ_left, fun _ _ => germ_right, ?_, ?_⟩
    · intros
      rfl
    · intro L
      exact ⟨mon L.loc, compare L, extend L.rep, fun _ _ => rfl, compare_surj L,
        compare_iff L, fun h _ _ a b e => h a b ((compare_iff L a b).mp e)⟩
  · exact ⟨mon cycleLocGrpd, hol cycleLocGerm, compare cycleLocGerm, Quot.mk _ cyclePath,
      fun _ _ => rfl, fun _ _ => rfl, cycle_ne, Subtype.ext (unit_bij _ _)⟩
