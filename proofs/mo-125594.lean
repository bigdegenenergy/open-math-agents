import OMAStatements.S_mo_125594

open OMA.S_mo_125594

namespace OMA.P_mo_125594

variable {D : SmallCat} {C : InternalCat D}

def vert {d : D.Obj} (a : C.Mor1 d) {y : C.Obj0 d} (h : C.cod a = y) :
    TotalHom C ⟨d, C.dom a⟩ ⟨d, y⟩ :=
  ⟨D.id d, a, rfl, h.trans (C.actObj_id y).symm⟩

lemma hom_eq {x y : (totalCat C).Obj} {f g : TotalHom C x y}
    (hb : f.base = g.base) (hf : f.fib = g.fib) : f = g := by
  cases f
  cases g
  cases hb
  cases hf
  rfl

lemma map_heq (P : Presheaf (totalCat C)) {d e : D.Obj}
    {x x' : C.Obj0 d} {y y' : C.Obj0 e}
    {f : TotalHom C ⟨d, x⟩ ⟨e, y⟩} {g : TotalHom C ⟨d, x'⟩ ⟨e, y'⟩}
    {a : P.val ⟨e, y⟩} {b : P.val ⟨e, y'⟩}
    (hx : x = x') (hy : y = y') (hb : f.base = g.base) (hf : f.fib = g.fib)
    (ha : HEq a b) : HEq (P.map f a) (P.map g b) := by
  subst x'
  subst y'
  cases hom_eq hb hf
  cases ha
  rfl

lemma fib_comp {x y z : (totalCat C).Obj} (f : TotalHom C x y) (g : TotalHom C y z) :
    ((totalCat C).comp f g).fib =
      C.compMor f.fib (C.actMor f.base g.fib) (by rw [f.cod_eq, C.dom_actMor, g.dom_eq]) := rfl

lemma fib_cart_right {x : (totalCat C).Obj} {d e : D.Obj} (u : D.Hom d e)
    (c : C.Obj0 e) (f : TotalHom C x ⟨d, C.actObj u c⟩) :
    ((totalCat C).comp f (cartesianLift C u c)).fib = f.fib := by
  change C.compMor f.fib (C.actMor f.base (C.idMor (C.actObj u c))) _ = f.fib
  simpa only [C.actMor_idMor, f.cod_eq] using C.compMor_idMor f.fib

lemma fib_cart_left {d e : D.Obj} (u : D.Hom d e) (c : C.Obj0 e)
    {z : (totalCat C).Obj} (g : TotalHom C ⟨e, c⟩ z) :
    ((totalCat C).comp (cartesianLift C u c) g).fib = C.actMor u g.fib := by
  change C.compMor (C.idMor (C.actObj u c)) (C.actMor u g.fib) _ = C.actMor u g.fib
  simpa only [C.dom_actMor, g.dom_eq] using C.idMor_compMor (C.actMor u g.fib)

def toInt (P : Presheaf (totalCat C)) : InternalPresheaf C where
  val d c := P.val ⟨d, c⟩
  resBase u := P.map (cartesianLift C u _)
  resVert a := P.map (verticalMor C a)
  resBase_id := by
    intro d c x
    apply eq_of_heq
    rw [eqRec_heq_iff]
    refine HEq.trans ?_ (heq_of_eq (P.map_id x))
    exact map_heq P (C.actObj_id c) rfl rfl (congrArg C.idMor (C.actObj_id c)) HEq.rfl
  resBase_comp := by
    intro k d e u v c x
    apply eq_of_heq
    rw [eqRec_heq_iff]
    refine HEq.trans ?_ (heq_of_eq (P.map_comp (cartesianLift C u _) (cartesianLift C v c) x))
    refine map_heq P (C.actObj_comp u v c) rfl rfl ?_ HEq.rfl
    exact (congrArg C.idMor (C.actObj_comp u v c)).trans (fib_cart_right v c (cartesianLift C u (C.actObj v c))).symm
  resVert_id := by
    intro d c x
    apply eq_of_heq
    rw [eqRec_heq_iff]
    refine HEq.trans ?_ (heq_of_eq (P.map_id x))
    refine map_heq P (C.dom_idMor c) (C.cod_idMor c) rfl rfl ?_
    exact eqRec_heq (φ := fun z => P.val ⟨d, z⟩) (C.cod_idMor c).symm x
  resVert_comp := by
    intro d a b h x
    apply eq_of_heq
    rw [eqRec_heq_iff]
    let v := vert a h
    have hm : HEq
        (P.map (verticalMor C (C.compMor a b h)) ((C.cod_compMor a b h).symm ▸ x))
        (P.map ((totalCat C).comp v (verticalMor C b)) x) := by
      refine map_heq P (C.dom_compMor a b h) (C.cod_compMor a b h) ?_ ?_ ?_
      · exact (D.id_comp (D.id d)).symm
      · change C.compMor a b h = C.compMor a (C.actMor (D.id d) b) _
        simp only [C.actMor_id]
      · exact eqRec_heq (φ := fun z => P.val ⟨d, z⟩) (C.cod_compMor a b h).symm x
    refine hm.trans ((heq_of_eq (P.map_comp v (verticalMor C b) x)).trans ?_)
    refine map_heq P rfl h.symm rfl rfl ?_
    exact (eqRec_heq (φ := fun z => P.val ⟨d, z⟩) h.symm (P.map (verticalMor C b) x)).symm
  resBase_resVert := by
    intro d e u a x
    apply eq_of_heq
    rw [eqRec_heq_iff]
    let v := vert (C.actMor u a) (C.cod_actMor u a)
    let b := cartesianLift C u (C.cod a)
    let b' := cartesianLift C u (C.dom a)
    refine HEq.trans ?_ (heq_of_eq (P.map_comp b' (verticalMor C a) x))
    have hm : HEq
        (P.map (verticalMor C (C.actMor u a)) ((C.cod_actMor u a).symm ▸ P.map b x))
        (P.map v (P.map b x)) := by
      refine map_heq P rfl (C.cod_actMor u a) rfl rfl ?_
      exact eqRec_heq (φ := fun z => P.val ⟨d, z⟩) (C.cod_actMor u a).symm (P.map b x)
    refine hm.trans ((heq_of_eq (P.map_comp v b x)).symm.trans ?_)
    refine map_heq P (C.dom_actMor u a) rfl ?_ ?_ HEq.rfl
    · exact (D.id_comp u).trans (D.comp_id u).symm
    · exact (fib_cart_right u (C.cod a) v).trans (fib_cart_left u (C.dom a) (verticalMor C a)).symm

def restrict (Q : InternalPresheaf C) {x y : (totalCat C).Obj} (f : TotalHom C x y)
    (a : Q.val y.1 y.2) : Q.val x.1 x.2 :=
  f.dom_eq ▸ Q.resVert f.fib (f.cod_eq.symm ▸ Q.resBase f.base a)

lemma base_heq (Q : InternalPresheaf C) {d e : D.Obj} (u : D.Hom d e)
    {c c' : C.Obj0 e} {a : Q.val e c} {b : Q.val e c'} (h : c = c') (hab : HEq a b) :
    HEq (Q.resBase u a) (Q.resBase u b) := by
  subst c'
  cases hab
  rfl

lemma vert_heq (Q : InternalPresheaf C) {d : D.Obj} {f g : C.Mor1 d}
    {a : Q.val d (C.cod f)} {b : Q.val d (C.cod g)} (h : f = g) (hab : HEq a b) :
    HEq (Q.resVert f a) (Q.resVert g b) := by
  subst g
  cases hab
  rfl

lemma base_id (Q : InternalPresheaf C) {d : D.Obj} {c : C.Obj0 d} (a : Q.val d c) :
    HEq (Q.resBase (D.id d) a) a :=
  eqRec_heq_iff.mp (heq_of_eq (Q.resBase_id a))

lemma vert_id (Q : InternalPresheaf C) {d : D.Obj} (c : C.Obj0 d) (a : Q.val d c) :
    HEq (Q.resVert (C.idMor c) ((C.cod_idMor c).symm ▸ a)) a :=
  eqRec_heq_iff.mp (heq_of_eq (Q.resVert_id c a))

lemma restrict_id (Q : InternalPresheaf C) {x : (totalCat C).Obj} (a : Q.val x.1 x.2) :
    restrict Q ((totalCat C).id x) a = a := by
  apply eq_of_heq
  unfold restrict
  rw [eqRec_heq_iff]
  refine (vert_heq Q rfl ?_).trans (vert_id Q x.2 a)
  exact (eqRec_heq _ _).trans ((base_id Q a).trans (eqRec_heq _ _).symm)

lemma restrict_comp (Q : InternalPresheaf C) {x y z : (totalCat C).Obj}
    (f : TotalHom C x y) (g : TotalHom C y z) (a : Q.val z.1 z.2) :
    restrict Q ((totalCat C).comp f g) a = restrict Q f (restrict Q g a) := by
  let b := g.cod_eq.symm ▸ Q.resBase g.base a
  let h : C.cod f.fib = C.dom (C.actMor f.base g.fib) := by
    rw [f.cod_eq, C.dom_actMor, g.dom_eq]
  have hb : HEq (Q.resBase (D.comp f.base g.base) a) (Q.resBase f.base b) :=
    (eqRec_heq_iff.mp (heq_of_eq (Q.resBase_comp f.base g.base a))).trans
      (base_heq Q f.base g.cod_eq.symm (eqRec_heq _ _).symm)
  have hc := eqRec_heq_iff.mp
    (heq_of_eq (Q.resVert_comp f.fib (C.actMor f.base g.fib) h
      ((C.cod_actMor f.base g.fib).symm ▸ Q.resBase f.base b)))
  have hd := eqRec_heq_iff.mp (heq_of_eq (Q.resBase_resVert f.base g.fib b))
  apply eq_of_heq
  unfold restrict
  rw [eqRec_heq_iff]
  refine ((vert_heq Q (fib_comp f g) ?_).trans hc).trans ?_
  · exact (eqRec_heq _ _).trans (hb.trans
      ((eqRec_heq _ _).trans (eqRec_heq _ _)).symm)
  · refine ((vert_heq Q rfl ?_).trans (eqRec_heq _ _).symm)
    exact (eqRec_heq _ _).trans (hd.trans
      ((base_heq Q f.base g.dom_eq (eqRec_heq _ _).symm).trans (eqRec_heq _ _).symm))

def fromInt (Q : InternalPresheaf C) : Presheaf (totalCat C) where
  val x := Q.val x.1 x.2
  map := restrict Q
  map_id := restrict_id Q
  map_comp := restrict_comp Q

lemma restrict_cart (Q : InternalPresheaf C) {d e : D.Obj} (u : D.Hom d e)
    (c : C.Obj0 e) (a : Q.val e c) :
    restrict Q (cartesianLift C u c) a = Q.resBase u a :=
  Q.resVert_id (C.actObj u c) (Q.resBase u a)

lemma restrict_vert (Q : InternalPresheaf C) {d : D.Obj} (f : C.Mor1 d)
    (a : Q.val d (C.cod f)) : restrict Q (verticalMor C f) a = Q.resVert f a := by
  apply eq_of_heq
  change HEq (Q.resVert f (C.actObj_id (C.cod f) ▸ Q.resBase (D.id d) a)) (Q.resVert f a)
  exact vert_heq Q rfl ((eqRec_heq _ _).trans (base_id Q a))

lemma restrict_toInt (P : Presheaf (totalCat C)) {x y : (totalCat C).Obj}
    (f : TotalHom C x y) (a : P.val y) : restrict (toInt P) f a = P.map f a := by
  rcases x with ⟨d, x⟩
  rcases y with ⟨e, y⟩
  let v := vert f.fib f.cod_eq
  let b := P.map (cartesianLift C f.base y) a
  let b' : P.val ⟨d, C.cod f.fib⟩ :=
    Eq.rec (motive := fun z _ => P.val ⟨d, z⟩) b f.cod_eq.symm
  apply eq_of_heq
  change HEq (Eq.rec (motive := fun z _ => P.val ⟨d, z⟩)
    (P.map (verticalMor C f.fib) b') f.dom_eq) (P.map f a)
  rw [eqRec_heq_iff]
  have h : HEq (P.map (verticalMor C f.fib) b') (P.map v b) :=
    map_heq P rfl f.cod_eq rfl rfl (eqRec_heq (φ := fun z => P.val ⟨d, z⟩) f.cod_eq.symm b)
  refine h.trans ?_
  refine (heq_of_eq (P.map_comp v (cartesianLift C f.base y) a)).symm.trans ?_
  exact map_heq P f.dom_eq rfl (D.id_comp _) (fib_cart_right f.base y v) HEq.rfl

lemma from_to (P : Presheaf (totalCat C)) : fromInt (toInt P) = P := by
  cases P with
  | mk val map hid hcomp =>
    change Presheaf.mk val _ _ _ = _
    congr 1
    funext x y f a
    exact restrict_toInt ⟨val, map, hid, hcomp⟩ f a

lemma to_from (Q : InternalPresheaf C) : toInt (fromInt Q) = Q := by
  cases Q with
  | mk val resBase resVert hid hc hvi hvc hmix =>
    let Q : InternalPresheaf C := ⟨val, resBase, resVert, hid, hc, hvi, hvc, hmix⟩
    change InternalPresheaf.mk val _ _ _ _ _ _ _ = _
    congr 1
    · funext d e u c a
      exact restrict_cart Q u c a
    · funext d f a
      exact restrict_vert Q f a

lemma sieve_eq {E : SmallCat} {x : E.Obj} {S T : Sieve E x}
    (h : ∀ {y} (f : E.Hom y x), S.mem f ↔ T.mem f) : S = T := by
  cases S with
  | mk sm sd =>
    cases T with
    | mk tm td =>
      have hm : @sm = @tm := by
        funext y f
        exact propext (h f)
      cases hm
      rfl

end OMA.P_mo_125594

open OMA.P_mo_125594

theorem OMA.solution : type_of% @OMA.S_mo_125594.main := by
  intro D K C J h
  have cover : ∀ d c S, K.covers d S → J.covers ⟨d, c⟩ (projPullbackSieve C c S) := by
    intro d c S hS
    obtain ⟨R, hR, hsub⟩ := h d c S hS
    refine J.transitive R _ hR ?_
    intro x f hf
    have ht : (projPullbackSieve C c S).pullback f = Sieve.top (totalCat C) x := by
      apply sieve_eq
      intro y g
      exact ⟨fun _ => trivial, fun _ => S.downward g.base f.base (hsub f hf)⟩
    rw [ht]
    exact J.top_mem x
  refine ⟨cover, fun _ _ u c R hR => J.pullback_stable R (cartesianLift C u c) hR,
    fun _ a R hR => J.pullback_stable R (verticalMor C a) hR,
    toInt, fromInt, from_to, to_from, ?_⟩
  intro P
  have hi : IsSheaf J P ↔ IsInternalSheaf J (toInt P) := by
    have he : IsSheaf J P ↔ IsSheaf J (fromInt (toInt P)) := by rw [from_to]
    refine he.trans ?_
    constructor
    · intro hs d c
      exact hs ⟨d, c⟩
    · intro hs x
      rcases x with ⟨d, c⟩
      exact hs d c
  refine ⟨fun hs => ⟨?_, hi.mp hs⟩, fun hs => hi.mpr hs.2⟩
  intro d c S hS
  have hs' : IsSheaf J (fromInt (toInt P)) := by rwa [from_to]
  exact hs' ⟨d, c⟩ (projPullbackSieve C c S) (cover d c S hS)
