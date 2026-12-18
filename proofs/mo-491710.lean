import OMAStatements.S_mo_491710

open OMA.S_mo_491710

namespace OMA.P_mo_491710

lemma bij {X Y : Type} {f : X → Y} (hi : Function.Injective f)
    (hs : Function.Surjective f) : IsBijective f := by
  classical
  exact ⟨fun y => (hs y).choose, fun x => hi (hs (f x)).choose_spec,
    fun y => (hs y).choose_spec⟩

lemma injective {X Y : Type} {f : X → Y} (h : IsBijective f) : Function.Injective f := by
  obtain ⟨g, hg, _⟩ := h
  intro a b e
  rw [← hg a, ← hg b, e]

lemma surjective {X Y : Type} {f : X → Y} (h : IsBijective f) : Function.Surjective f := by
  obtain ⟨g, _, hg⟩ := h
  exact fun y => ⟨g y, hg y⟩

lemma square {X X' Y Y' : Type} (f : X → Y) (f' : X' → Y')
    (a : X → X') (b : Y → Y') (ha : IsBijective a) (hb : IsBijective b)
    (h : ∀ x, b (f x) = f' (a x)) : IsBijective f ↔ IsBijective f' := by
  constructor
  · intro hf
    apply bij
    · intro x y e
      obtain ⟨x, rfl⟩ := surjective ha x
      obtain ⟨y, rfl⟩ := surjective ha y
      rw [← h, ← h] at e
      rw [injective hf (injective hb e)]
    · intro y
      obtain ⟨y, rfl⟩ := surjective hb y
      obtain ⟨x, rfl⟩ := surjective hf y
      exact ⟨a x, (h x).symm⟩
  · intro hf
    apply bij
    · intro x y e
      apply injective ha (injective hf ?_)
      rw [← h, ← h, e]
    · intro y
      obtain ⟨x, e⟩ := surjective hf (b y)
      obtain ⟨x, rfl⟩ := surjective ha x
      exact ⟨x, injective hb ((h x).trans e)⟩

abbrev Fiber {S : Cat} (E : LeftFib S) (s : S.Obj) := {e : E.E.Obj // E.proj.obj e = s}

def over {S : Cat} (E : LeftFib S) {s t : S.Obj} (u : S.Hom s t)
    (x : Fiber E s) (y : Fiber E t) :=
  {m : E.E.Hom x.val y.val // castHom x.property y.property (E.proj.map m) = u}

def pushed {S : Cat} (E : LeftFib S) {s t : S.Obj} (u : S.Hom s t)
    (x : Fiber E s) : OpLift E.proj x.val (castHom x.property.symm rfl u) :=
  E.lift x.val (castHom x.property.symm rfl u)

def target {S : Cat} (E : LeftFib S) {s t : S.Obj} (u : S.Hom s t)
    (x : Fiber E s) : Fiber E t := ⟨(pushed E u x).tgt, (pushed E u x).tgt_eq⟩

def lifted {S : Cat} (E : LeftFib S) {s t : S.Obj} (u : S.Hom s t)
    (x : Fiber E s) : over E u x (target E u x) := by
  refine ⟨(pushed E u x).mor, ?_⟩
  obtain ⟨x, hx⟩ := x
  subst s
  exact (pushed E u ⟨x, rfl⟩).mor_eq

lemma opMor {E S : Cat} {π : Functor E S} {x : E.Obj} {t : S.Obj}
    {u : S.Hom (π.obj x) t} {L M : OpLift π x u} (h : L = M) : HEq L.mor M.mor := by
  cases h
  rfl

lemma over_unique {S : Cat} (E : LeftFib S) {s t : S.Obj} (u : S.Hom s t)
    (x : Fiber E s) (y : Fiber E t) (m : over E u x y) :
    y = target E u x ∧ HEq m.val (lifted E u x).val := by
  obtain ⟨x, hx⟩ := x
  subst s
  let L : OpLift E.proj x u := ⟨y.val, y.property, m.val, m.property⟩
  have h := E.lift_uniq x u L
  exact ⟨congrArg (fun l : OpLift E.proj x u => (⟨l.tgt, l.tgt_eq⟩ : Fiber E t)) h,
    opMor h⟩

def overId {S : Cat} (E : LeftFib S) {s : S.Obj} (x : Fiber E s) :
    over E (S.id s) x x := ⟨E.E.id x.val, by
  obtain ⟨x, hx⟩ := x
  subst s
  exact E.proj.map_id x⟩

def overComp {S : Cat} (E : LeftFib S) {s t v : S.Obj} {u : S.Hom s t} {w : S.Hom t v}
    {x : Fiber E s} {y : Fiber E t} {z : Fiber E v}
    (n : over E w y z) (m : over E u x y) : over E (S.comp w u) x z :=
  ⟨E.E.comp n.val m.val, by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨z, hz⟩ := z
  subst s
  subst t
  subst v
  rw [E.proj.map_comp]
  exact congrArg₂ S.comp n.property m.property⟩

lemma overSub {S : Cat} (E : LeftFib S) {s t : S.Obj} {u : S.Hom s t}
    {x : Fiber E s} {y : Fiber E t} (m n : over E u x y) : m.val = n.val :=
  eq_of_heq ((over_unique E u x y m).2.trans (over_unique E u x y n).2.symm)

lemma section_ext {B S : Cat} {g : Functor B S} {E : LeftFib S}
    (σ τ : LiftOver g E) (e : σ.obj = τ.obj) : σ = τ := by
  obtain ⟨a, ha, m, mi, mc, mp⟩ := σ
  obtain ⟨b, hb, n, ni, nc, np⟩ := τ
  change a = b at e
  subst b
  have h : @Eq (∀ {i j : B.Obj}, B.Hom i j → E.E.Hom (a i) (a j)) (@m) (@n) := by
    funext i j u
    exact overSub E (x := ⟨a i, ha i⟩) (y := ⟨a j, ha j⟩)
      (u := g.map u) ⟨m u, mp u⟩ ⟨n u, np u⟩
  subst n
  rfl

lemma overCast {S : Cat} (E : LeftFib S) {s t : S.Obj} {u v : S.Hom s t}
    {x : Fiber E s} {y : Fiber E t} (h : u = v) (m : over E u x y) :
    (h ▸ m : over E v x y).val = m.val := by
  cases h
  rfl

def straighten {S : Cat} (E : LeftFib S) : Diagram S TypeCat where
  obj := Fiber E
  map := target E
  map_id := fun s => funext fun x => (over_unique E (S.id s) x x (overId E x)).1.symm
  map_comp := fun w u => funext fun x =>
    (over_unique E (S.comp w u) x _ (overComp E (lifted E w (target E u x)) (lifted E u x))).1.symm

def toFamily {B S : Cat} (g : Functor B S) (E : LeftFib S) (σ : LiftOver g E) :
    typeLimObj ((straighten E).precomp g) :=
  ⟨fun b => ⟨σ.obj b, σ.obj_eq b⟩, fun u =>
    (over_unique E (g.map u) _ _ ⟨σ.map u, σ.map_proj u⟩).1.symm⟩

def fromFamily {B S : Cat} (g : Functor B S) (E : LeftFib S)
    (x : typeLimObj ((straighten E).precomp g)) : LiftOver g E := by
  let m {i j : B.Obj} (u : B.Hom i j) : over E (g.map u) (x.val i) (x.val j) :=
    x.property u ▸ lifted E (g.map u) (x.val i)
  refine ⟨fun i => (x.val i).val, fun i => (x.val i).property, fun u => (m u).val, ?_, ?_, fun u => (m u).property⟩
  · intro i
    let h : over E (g.map (B.id i)) (x.val i) (x.val i) :=
      (g.map_id i).symm ▸ overId E (x.val i)
    exact (overSub E (m (B.id i)) h).trans (overCast E (g.map_id i).symm (overId E (x.val i)))
  · intro i j k v u
    let h : over E (g.map (B.comp v u)) (x.val i) (x.val k) :=
      (g.map_comp v u).symm ▸ overComp E (m v) (m u)
    exact (overSub E (m (B.comp v u)) h).trans (overCast E (g.map_comp v u).symm (overComp E (m v) (m u)))

lemma family_bij {B S : Cat} (g : Functor B S) (E : LeftFib S) : IsBijective (toFamily g E) := by
  refine ⟨fromFamily g E, ?_, fun x => Subtype.ext rfl⟩
  intro σ
  exact section_ext (fromFamily g E (toFamily g E σ)) σ rfl

def elements {S : Cat} (D : Diagram S TypeCat) : Cat where
  Obj := (s : S.Obj) × D.obj s
  Hom x y := {u : S.Hom x.1 y.1 // D.map u x.2 = y.2}
  id x := ⟨S.id x.1, by rw [D.map_id]; rfl⟩
  comp g f := ⟨S.comp g.val f.val, by
    rw [D.map_comp]
    exact (congrArg (D.map g.val) f.property).trans g.property⟩
  id_comp f := Subtype.ext (S.id_comp f.val)
  comp_id f := Subtype.ext (S.comp_id f.val)
  assoc h g f := Subtype.ext (S.assoc h.val g.val f.val)

def projection {S : Cat} (D : Diagram S TypeCat) : Functor (elements D) S :=
  ⟨Sigma.fst, fun u => u.val, fun _ => rfl, fun _ _ => rfl⟩

def elementFib {S : Cat} (D : Diagram S TypeCat) : LeftFib S where
  E := elements D
  proj := projection D
  lift x {_} u := ⟨⟨_, D.map u x.2⟩, rfl, ⟨u, rfl⟩, rfl⟩
  lift_uniq := by
    intro x s u L
    obtain ⟨⟨t, y⟩, ht, ⟨v, hv⟩, he⟩ := L
    change t = s at ht
    subst s
    change v = u at he
    subst u
    change S.Hom x.1 t at v
    change D.map v x.2 = y at hv
    subst y
    rfl

def elementsSection {B S : Cat} (g : Functor B S) (D : Diagram S TypeCat)
    (x : typeLimObj (D.precomp g)) : LiftOver g (elementFib D) where
  obj b := ⟨g.obj b, x.val b⟩
  obj_eq _ := rfl
  map u := ⟨g.map u, x.property u⟩
  map_id b := Subtype.ext (g.map_id b)
  map_comp v u := Subtype.ext (g.map_comp v u)
  map_proj _ := rfl

def fiberCast {S : Cat} (D : Diagram S TypeCat) {s t : S.Obj}
    (h : s = t) (x : D.obj s) : D.obj t :=
  Eq.rec (motive := fun t _ => D.obj t) x h

lemma elementsCompat {S : Cat} (D : Diagram S TypeCat) {s t s' t' : S.Obj}
    (hs : s = s') (ht : t = t') (x : D.obj s) (y : D.obj t)
    (u : S.Hom s t) (v : S.Hom s' t') (he : castHom hs ht u = v)
    (hm : D.map u x = y) : D.map v (fiberCast D hs x) = fiberCast D ht y := by
  cases hs
  cases ht
  exact he ▸ hm

def elementsFamily {B S : Cat} (g : Functor B S) (D : Diagram S TypeCat)
    (σ : LiftOver g (elementFib D)) : typeLimObj (D.precomp g) :=
  ⟨fun b => fiberCast D (σ.obj_eq b) (σ.obj b).2, fun u =>
    elementsCompat D (σ.obj_eq _) (σ.obj_eq _) _ _ (σ.map u).val
      (g.map u) (σ.map_proj u) (σ.map u).property⟩

lemma elementsObj {S : Cat} (D : Diagram S TypeCat)
    (x : (s : S.Obj) × D.obj s) {t : S.Obj} (h : x.1 = t) :
    (⟨t, fiberCast D h x.2⟩ : (s : S.Obj) × D.obj s) = x := by
  cases h
  cases x
  rfl

lemma elements_bij {B S : Cat} (g : Functor B S) (D : Diagram S TypeCat) :
    IsBijective (elementsSection g D) := by
  refine ⟨elementsFamily g D, fun x => Subtype.ext rfl, ?_⟩
  intro σ
  exact section_ext _ σ (funext fun b => elementsObj D (σ.obj b) (σ.obj_eq b))

abbrev ResProperty {A B S : Cat} (f : Functor A B) (g : Functor B S) :=
  ∀ D : Diagram S TypeCat, IsBijective (typeLimRes f (D.precomp g))

lemma cov_res {A B S : Cat} (f : Functor A B) (g : Functor B S) :
    CovariantEquiv f g ↔ ResProperty f g := by
  constructor
  · intro h D
    exact (square _ _ _ _ (elements_bij g D) (elements_bij (g.comp f) D) (fun _ => rfl)).mpr
      (h (elementFib D))
  · intro h E
    exact (square _ _ _ _ (family_bij g E) (family_bij (g.comp f) E) (fun _ => rfl)).mpr
      (h (straighten E))

def limCone {B : Cat} (D : Diagram B TypeCat) : Cone D (typeLimObj D) where
  leg i x := x.val i
  comm u := funext fun x => x.property u

lemma limCone_limit {B : Cat} (D : Diagram B TypeCat) : IsLimitCone (limCone D) := by
  intro W d
  refine ⟨fun x => ⟨fun i => d.leg i x, fun u => congrFun (d.comm u) x⟩, fun _ => rfl, ?_⟩
  intro v hv
  funext x
  exact Subtype.ext (funext fun i => congrFun (hv i) x)

lemma type_res {A B S : Cat} (f : Functor A B) (g : Functor B S)
    (h : TypeLimitPreserved f g) : ResProperty f g := by
  intro D
  let c := limCone (D.precomp g)
  have hl := h D _ c (limCone_limit _)
  apply bij
  · intro x y e
    let d : Cone ((D.precomp g).precomp f) Unit := ⟨fun i _ => y.val (f.obj i), fun u => funext fun _ => y.property (f.map u)⟩
    obtain ⟨v, _, hv⟩ := hl Unit d
    have hx := hv (fun _ => x) (fun i => funext fun _ => congrFun (congrArg Subtype.val e) i)
    have hy := hv (fun _ => y) (fun _ => rfl)
    exact congrFun (hx.trans hy.symm) ()
  · intro y
    let d : Cone ((D.precomp g).precomp f) Unit := ⟨fun i _ => y.val i, fun u => funext fun _ => y.property u⟩
    obtain ⟨v, hv, _⟩ := hl Unit d
    exact ⟨v (), Subtype.ext (funext fun i => congrFun (hv i) ())⟩

def homDiagram {S : Cat} {C : LocSmallCat} (D : Diagram S C) (W : C.Obj) :
    Diagram S TypeCat where
  obj i := C.Hom W (D.obj i)
  map u v := C.comp (D.map u) v
  map_id i := funext fun v => by rw [D.map_id]; exact C.id_comp v
  map_comp u v := funext fun w => by rw [D.map_comp]; exact C.assoc _ _ _

def coneFamily {B : Cat} {C : LocSmallCat} {D : Diagram B C} {W : C.Obj}
    (d : Cone D W) : typeLimObj (homDiagram D W) := ⟨d.leg, d.comm⟩

def postCone {B : Cat} {C : LocSmallCat} {D : Diagram B C} {W L : C.Obj}
    (c : Cone D L) (v : C.Hom W L) : Cone D W :=
  ⟨fun i => C.comp (c.leg i) v, fun u => by rw [← C.assoc, c.comm u]⟩

lemma res_all {A B S : Cat} (f : Functor A B) (g : Functor B S)
    (h : ResProperty f g) : AllCatLimitPreserved f g := by
  intro C D L c hc W d
  have hr := h (homDiagram D W)
  obtain ⟨x, hx⟩ := surjective hr (coneFamily d)
  let e : Cone (D.precomp g) W := ⟨x.val, x.property⟩
  obtain ⟨v, hv, huniq⟩ := hc W e
  have he : coneFamily (postCone c v) = x := Subtype.ext (funext hv)
  refine ⟨v, fun i => congrFun (congrArg Subtype.val ((congrArg (typeLimRes f _) he).trans hx)) i, ?_⟩
  intro w hw
  apply huniq w
  have hw' : coneFamily (postCone c w) = x := injective hr
    ((Subtype.ext (funext hw) : typeLimRes f _ (coneFamily (postCone c w)) = coneFamily d).trans hx.symm)
  exact fun i => congrFun (congrArg Subtype.val hw') i

def fromInit (b : arrowCat.Obj) : arrowCat.Hom false b := PLift.up (Or.inl rfl)

lemma arrowHom_eq {a b : arrowCat.Obj} (u v : arrowCat.Hom a b) : u = v := by
  cases u
  cases v
  rfl

lemma init_res : ResProperty arrowInit (Functor.id arrowCat) := by
  intro D
  apply bij
  · intro x y h
    have he := congrFun (congrArg Subtype.val h) ()
    apply Subtype.ext
    funext b
    exact (x.property (fromInit b)).symm.trans
      ((congrArg (D.map (fromInit b)) he).trans (y.property (fromInit b)))
  · intro x
    refine ⟨⟨fun b => D.map (fromInit b) (x.val ()), ?_⟩, ?_⟩
    · intro i j u
      change D.map u (D.map (fromInit i) (x.val ())) = D.map (fromInit j) (x.val ())
      exact (congrFun (D.map_comp u (fromInit i)) (x.val ())).symm.trans
        (congrArg (fun v : arrowCat.Hom false j => D.map v (x.val ())) (arrowHom_eq _ _))
    · apply Subtype.ext
      funext i
      cases i
      change D.map (fromInit false) (x.val ()) = x.val ()
      exact (congrArg (fun v : arrowCat.Hom false false => D.map v (x.val ()))
        (arrowHom_eq (fromInit false) (arrowCat.id false))).trans
          (congrFun (D.map_id false) (x.val ()))

def termDiagram : Diagram arrowCat TypeCat where
  obj b := arrowCat.Hom true b
  map u v := arrowCat.comp u v
  map_id _ := funext fun _ => arrowHom_eq _ _
  map_comp _ _ := funext fun _ => arrowHom_eq _ _

lemma term_res : ¬ ResProperty arrowTerm (Functor.id arrowCat) := by
  intro h
  let y : typeLimObj ((termDiagram.precomp (Functor.id arrowCat)).precomp arrowTerm) :=
    ⟨fun _ => arrowCat.id true, fun _ => arrowHom_eq _ _⟩
  obtain ⟨x, _⟩ := surjective (h termDiagram) y
  have hn : true = false ∨ false = true := (x.val false).down
  exact hn.elim Bool.noConfusion Bool.noConfusion

end OMA.P_mo_491710

open OMA.P_mo_491710

theorem OMA.solution : type_of% @OMA.S_mo_491710.main := by
  refine ⟨?_, ?_, (cov_res _ _).mpr init_res, fun h => term_res ((cov_res _ _).mp h)⟩
  · intro A B S f g
    have ht : AllCatLimitPreserved f g → TypeLimitPreserved f g := fun h => h TypeCat
    exact ⟨⟨fun h => res_all f g ((cov_res f g).mp h), fun h => (cov_res f g).mpr (type_res f g (ht h))⟩,
      ⟨ht, fun h => res_all f g (type_res f g h)⟩⟩
  · intro S E
    exact ⟨straighten E, fun f g => ⟨toFamily g E, toFamily (g.comp f) E,
      family_bij g E, family_bij (g.comp f) E, fun _ => rfl⟩⟩
