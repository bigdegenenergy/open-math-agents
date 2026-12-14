import OMAStatements.S_mo_178429

open OMA.S_mo_178429
namespace OMA.P_mo_178429

variable {D E K : SmallCat} {F : CatFunctor (prodCat D E) K}

theorem limExt {J : SmallCat} {G : CatFunctor J K} (L : LimitCone G)
    {W : K.Obj} {f g : K.Hom W L.apex}
    (h : ∀ j, K.comp (L.proj j) f = K.comp (L.proj j) g) : f = g := by
  have hc : ∀ {i j} (u : J.Hom i j),
      K.comp (G.map u) (K.comp (L.proj i) g) = K.comp (L.proj j) g := by
    intro i j u
    rw [← K.comp_assoc, L.comm]
  exact (L.lift_uniq W _ hc f h).trans (L.lift_uniq W _ hc g (fun _ => rfl)).symm

theorem colExt {J : SmallCat} {G : CatFunctor J K} (C : ColimitCocone G)
    {W : K.Obj} {f g : K.Hom C.apex W}
    (h : ∀ j, K.comp f (C.inj j) = K.comp g (C.inj j)) : f = g := by
  have hc : ∀ {i j} (u : J.Hom i j),
      K.comp (K.comp g (C.inj j)) (G.map u) = K.comp g (C.inj i) := by
    intro i j u
    rw [K.comp_assoc, C.comm]
  exact (C.desc_uniq W _ hc f h).trans (C.desc_uniq W _ hc g (fun _ => rfl)).symm

theorem square {a b : D.Obj} {i j : E.Obj} (u : D.Hom a b) (v : E.Hom i j) :
    K.comp (F.map (X := (a,j)) (Y := (b,j)) (u,E.id j))
      (F.map (X := (a,i)) (Y := (a,j)) (D.id a,v)) =
    K.comp (F.map (X := (b,i)) (Y := (b,j)) (D.id b,v))
      (F.map (X := (a,i)) (Y := (b,i)) (u,E.id i)) := by
  rw [← F.map_comp (X := (a,i)) (Y := (a,j)) (Z := (b,j)) (u,E.id j) (D.id a,v),
    ← F.map_comp (X := (a,i)) (Y := (b,i)) (Z := (b,j)) (D.id b,v) (u,E.id i)]
  dsimp [prodCat]
  rw [D.comp_id, E.id_comp, D.id_comp, E.comp_id]

theorem leftMap (L : ∀ e, LimitCone (sliceLeft F e)) {i j : E.Obj}
    (v : E.Hom i j) (d : D.Obj) :
    K.comp ((L j).proj d) ((limFunctor F L).map v) =
      K.comp (F.map (X := (d,i)) (Y := (d,j)) (D.id d,v)) ((L i).proj d) := by
  dsimp only [limFunctor]
  rw [(L j).lift_proj]
  intro a b u
  erw [← K.comp_assoc, square u v, K.comp_assoc, (L i).comm u]

theorem rightMap (R : ∀ d, LimitCone (sliceRight F d)) {i j : D.Obj}
    (u : D.Hom i j) (e : E.Obj) :
    K.comp ((R j).proj e) ((limRightFunctor F R).map u) =
      K.comp (F.map (X := (i,e)) (Y := (j,e)) (u,E.id e)) ((R i).proj e) := by
  dsimp only [limRightFunctor]
  rw [(R j).lift_proj]
  intro a b v
  erw [← K.comp_assoc, ← square u v, K.comp_assoc, (R i).comm v]

theorem colMap (C : ∀ d, ColimitCocone (sliceRight F d)) {i j : D.Obj}
    (u : D.Hom i j) (e : E.Obj) :
    K.comp ((colimFunctor F C).map u) ((C i).inj e) =
      K.comp ((C j).inj e) (F.map (X := (i,e)) (Y := (j,e)) (u,E.id e)) := by
  dsimp only [colimFunctor]
  rw [(C i).desc_inj]
  intro a b v
  erw [K.comp_assoc, square u v, ← K.comp_assoc, (C j).comm v]

theorem assembly (L : ∀ e, LimitCone (sliceLeft F e)) (CL : ColimitCocone (limFunctor F L))
    (C : ∀ d, ColimitCocone (sliceRight F d)) (LC : LimitCone (colimFunctor F C)) :
    ∃ α : K.Hom CL.apex LC.apex,
      (∀ d e, K.comp (LC.proj d) (K.comp α (CL.inj e)) =
        K.comp ((C d).inj e) ((L e).proj d)) ∧
      (∀ β : K.Hom CL.apex LC.apex,
        (∀ d e, K.comp (LC.proj d) (K.comp β (CL.inj e)) =
          K.comp ((C d).inj e) ((L e).proj d)) → β = α) := by
  let m (e : E.Obj) : K.Hom (L e).apex LC.apex :=
    LC.lift _ (fun d => K.comp ((C d).inj e) ((L e).proj d)) (by
      intro i j u
      erw [← K.comp_assoc, colMap, K.comp_assoc]
      exact congrArg (K.comp ((C j).inj e)) ((L e).comm u))
  have hm (e : E.Obj) (d : D.Obj) :
      K.comp (LC.proj d) (m e) = K.comp ((C d).inj e) ((L e).proj d) :=
    LC.lift_proj _ _ _ d
  let α := CL.desc LC.apex m (by
    intro i j v
    apply limExt LC
    intro d
    erw [← K.comp_assoc, hm, K.comp_assoc, leftMap, ← K.comp_assoc, hm]
    exact congrArg (fun f => K.comp f ((L i).proj d)) ((C d).comm v))
  have ha (d : D.Obj) (e : E.Obj) :
      K.comp (LC.proj d) (K.comp α (CL.inj e)) = K.comp ((C d).inj e) ((L e).proj d) :=
    (congrArg (K.comp (LC.proj d)) (CL.desc_inj _ _ _ e)).trans (hm e d)
  exact ⟨α, ha, fun β hb => colExt CL (fun e => limExt LC (fun d => (hb d e).trans (ha d e).symm))⟩

theorem fubini (L : ∀ e, LimitCone (sliceLeft F e)) (LL : LimitCone (limFunctor F L))
    (R : ∀ d, LimitCone (sliceRight F d)) (RR : LimitCone (limRightFunctor F R)) :
    ∃ φ : K.Hom RR.apex LL.apex, IsIso K φ ∧
      ∀ d e, K.comp ((L e).proj d) (K.comp (LL.proj e) φ) =
        K.comp ((R d).proj e) (RR.proj d) := by
  let m (e : E.Obj) : K.Hom RR.apex (L e).apex :=
    (L e).lift _ (fun d => K.comp ((R d).proj e) (RR.proj d)) (by
      intro i j u
      change K.comp (F.map (X := (i,e)) (Y := (j,e)) (u,E.id e)) _ = _
      erw [← K.comp_assoc, ← rightMap R, K.comp_assoc, RR.comm])
  have hm (e : E.Obj) (d : D.Obj) :
      K.comp ((L e).proj d) (m e) = K.comp ((R d).proj e) (RR.proj d) :=
    (L e).lift_proj _ _ _ d
  let φ := LL.lift RR.apex m (by
    intro i j v
    apply limExt (L j)
    intro d
    erw [← K.comp_assoc, leftMap, K.comp_assoc, hm, hm, ← K.comp_assoc]
    exact congrArg (fun f => K.comp f (RR.proj d)) ((R d).comm v))
  have hf (d : D.Obj) (e : E.Obj) :
      K.comp ((L e).proj d) (K.comp (LL.proj e) φ) = K.comp ((R d).proj e) (RR.proj d) :=
    (congrArg (K.comp ((L e).proj d)) (LL.lift_proj _ _ _ e)).trans (hm e d)
  let n (d : D.Obj) : K.Hom LL.apex (R d).apex :=
    (R d).lift _ (fun e => K.comp ((L e).proj d) (LL.proj e)) (by
      intro i j v
      change K.comp (F.map (X := (d,i)) (Y := (d,j)) (D.id d,v)) _ = _
      erw [← K.comp_assoc, ← leftMap L, K.comp_assoc, LL.comm])
  have hn (d : D.Obj) (e : E.Obj) :
      K.comp ((R d).proj e) (n d) = K.comp ((L e).proj d) (LL.proj e) :=
    (R d).lift_proj _ _ _ e
  let ψ := RR.lift LL.apex n (by
    intro i j u
    apply limExt (R j)
    intro e
    erw [← K.comp_assoc, rightMap, K.comp_assoc, hn, hn, ← K.comp_assoc]
    exact congrArg (fun f => K.comp f (LL.proj e)) ((L e).comm u))
  have hg (d : D.Obj) (e : E.Obj) :
      K.comp ((R d).proj e) (K.comp (RR.proj d) ψ) = K.comp ((L e).proj d) (LL.proj e) :=
    (congrArg (K.comp ((R d).proj e)) (RR.lift_proj _ _ _ d)).trans (hn d e)
  refine ⟨φ, ⟨ψ, ?_, ?_⟩, hf⟩
  · apply limExt RR
    intro d
    apply limExt (R d)
    intro e
    erw [← K.comp_assoc (RR.proj d), ← K.comp_assoc, hg, K.comp_assoc, hf, K.comp_id]
  · apply limExt LL
    intro e
    apply limExt (L e)
    intro d
    erw [← K.comp_assoc (LL.proj e), ← K.comp_assoc, hf, K.comp_assoc, hg, K.comp_id]

theorem limitIso {J : SmallCat} {A B : CatFunctor J K} (L : LimitCone A) (M : LimitCone B)
    (N : NatIso A B) : ∃ f : K.Hom M.apex L.apex, IsIso K f := by
  have invNat {i j : J.Obj} (u : J.Hom i j) :
      K.comp (A.map u) (N.inv i) = K.comp (N.inv j) (B.map u) := by
    calc
      _ = K.comp (K.comp (N.inv j) (N.hom j)) (K.comp (A.map u) (N.inv i)) := by
        rw [N.inv_hom, K.id_comp]
      _ = _ := by
        rw [K.comp_assoc, ← K.comp_assoc (N.hom j), ← N.nat, K.comp_assoc (B.map u),
          N.hom_inv, K.comp_id]
  let f := L.lift M.apex (fun j => K.comp (N.inv j) (M.proj j)) (by
    intro i j u
    rw [← K.comp_assoc, invNat, K.comp_assoc, M.comm])
  let g := M.lift L.apex (fun j => K.comp (N.hom j) (L.proj j)) (by
    intro i j u
    rw [← K.comp_assoc, N.nat, K.comp_assoc, L.comm])
  have hf (j : J.Obj) : K.comp (L.proj j) f = K.comp (N.inv j) (M.proj j) :=
    L.lift_proj _ _ _ j
  have hg (j : J.Obj) : K.comp (M.proj j) g = K.comp (N.hom j) (L.proj j) :=
    M.lift_proj _ _ _ j
  refine ⟨f, g, limExt M (fun j => ?_), limExt L (fun j => ?_)⟩
  · rw [← K.comp_assoc, hg, K.comp_assoc, hf, ← K.comp_assoc, N.hom_inv, K.id_comp, K.comp_id]
  · rw [← K.comp_assoc, hf, K.comp_assoc, hg, ← K.comp_assoc, N.inv_hom, K.id_comp, K.comp_id]

theorem isoComp {a b c : K.Obj} {f : K.Hom a b} {g : K.Hom b c}
    (hf : IsIso K f) (hg : IsIso K g) : IsIso K (K.comp g f) := by
  obtain ⟨fi, hfi, hif⟩ := hf
  obtain ⟨gi, hgi, hig⟩ := hg
  refine ⟨K.comp fi gi, ?_, ?_⟩
  · rw [K.comp_assoc, ← K.comp_assoc gi, hgi, K.id_comp, hfi]
  · rw [K.comp_assoc, ← K.comp_assoc f, hif, K.id_comp, hig]

variable {I : DirectedPoset}

theorem dirExact (X : DirDiagram I) {p q : Sigma X.obj}
    (h : Quot.mk (DirRel X) p = Quot.mk (DirRel X) q) : DirRel X p q := by
  let s : Setoid (Sigma X.obj) := ⟨DirRel X, ⟨fun p => ⟨p.1, I.le_refl _, I.le_refl _, rfl⟩,
    fun ⟨e, hp, hq, he⟩ => ⟨e, hq, hp, he.symm⟩, by
      intro p q r ⟨a, hp, hq, ha⟩ ⟨b, hq', hr, hb⟩
      obtain ⟨c, hac, hbc⟩ := I.directed a b
      refine ⟨c, I.le_trans hp hac, I.le_trans hr hbc, ?_⟩
      rw [X.map_comp hp hac, ha, ← X.map_comp hq hac]
      change X.map (I.le_trans hq' hbc) q.2 = _
      rw [X.map_comp hq' hbc, hb, X.map_comp hr hbc]⟩⟩
  exact @Quotient.exact _ s p q h

abbrev BHom (a b : Bool) := PLift (a = true → b = true)

abbrev boolCat : SmallCat where
  Obj := Bool
  Hom := BHom
  id := fun _ => ⟨fun h => h⟩
  comp := fun g f => ⟨fun h => g.down (f.down h)⟩
  id_comp := fun _ => Subsingleton.elim _ _
  comp_id := fun _ => Subsingleton.elim _ _
  comp_assoc := fun _ _ _ => Subsingleton.elim _ _

def grid (d : Bool) : SpanObj → Bool
  | .mid => false
  | .left => d
  | .right => !d

def exampleFunctor : CatFunctor (prodCat discBoolCat spanCat) boolCat where
  obj := fun p => grid p.1 p.2
  map := fun {p q} m => by
    rcases p with ⟨a, i⟩
    rcases q with ⟨b, j⟩
    rcases m with ⟨h, u⟩
    change PLift (a = b) at h
    obtain rfl := h.down
    change SpanHom i j at u
    cases u with
    | id => exact ⟨fun h => h⟩
    | toLeft => exact ⟨fun h => Bool.noConfusion h⟩
    | toRight => exact ⟨fun h => Bool.noConfusion h⟩
  map_id := fun _ => Subsingleton.elim _ _
  map_comp := fun _ _ => Subsingleton.elim _ _

def exampleL (e : SpanObj) : LimitCone (sliceLeft exampleFunctor e) where
  apex := false
  proj := fun _ => ⟨fun h => Bool.noConfusion h⟩
  comm := fun _ => Subsingleton.elim _ _
  lift := fun _ legs _ => by
    cases e
    · exact legs false
    · exact legs false
    · exact legs true
  lift_proj := fun _ _ _ _ => Subsingleton.elim _ _
  lift_uniq := fun _ _ _ _ _ => Subsingleton.elim _ _

def exampleCL : ColimitCocone (limFunctor exampleFunctor exampleL) where
  apex := false
  inj := fun _ => ⟨fun h => h⟩
  comm := fun _ => Subsingleton.elim _ _
  desc := fun _ legs _ => legs .mid
  desc_inj := fun _ _ _ _ => Subsingleton.elim _ _
  desc_uniq := fun _ _ _ _ _ => Subsingleton.elim _ _

def exampleC (d : Bool) : ColimitCocone (sliceRight exampleFunctor d) where
  apex := true
  inj := fun _ => ⟨fun _ => rfl⟩
  comm := fun _ => Subsingleton.elim _ _
  desc := fun _ legs _ => by
    cases d
    · exact legs .right
    · exact legs .left
  desc_inj := fun _ _ _ _ => Subsingleton.elim _ _
  desc_uniq := fun _ _ _ _ _ => Subsingleton.elim _ _

def exampleLC : LimitCone (colimFunctor exampleFunctor exampleC) where
  apex := true
  proj := fun _ => ⟨fun h => h⟩
  comm := fun _ => Subsingleton.elim _ _
  lift := fun _ legs _ => legs false
  lift_proj := fun _ _ _ _ => Subsingleton.elim _ _
  lift_uniq := fun _ _ _ _ _ => Subsingleton.elim _ _

end OMA.P_mo_178429

open OMA.P_mo_178429

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_178429.main := by
  refine ⟨fun _ _ _ _ => assembly, fun _ _ _ _ => fubini, ?_, ?_, ?_⟩
  · intro D E K F FR L CL C LC LR LLR RR RRR N ⟨ψ, hψ⟩
    obtain ⟨φ, ⟨φ', h1, h2⟩, _⟩ := fubini LR LLR RR RRR
    obtain ⟨f, hf⟩ := limitIso LC RRR N
    exact ⟨_, isoComp (isoComp hψ (show IsIso K φ' from ⟨φ, h2, h1⟩)) hf⟩
  · intro E
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro p q _
      induction p using Quot.ind with
      | _ p =>
        induction q using Quot.ind with
        | _ q =>
          obtain ⟨e, hp, hq⟩ := E.directed p.1 q.1
          exact Quot.sound ⟨e, hp, hq, rfl⟩
    · intro b
      cases b
      exact ⟨dirInj (dirUnit E) E.nonempty (), rfl⟩
    · intro X Y
      constructor
      · intro p q h
        induction p using Quot.ind with
        | _ p =>
          induction q using Quot.ind with
          | _ q =>
            obtain ⟨a, hpa, hqa, ha⟩ := dirExact X (congrArg Prod.fst h)
            obtain ⟨b, hpb, hqb, hb⟩ := dirExact Y (congrArg Prod.snd h)
            obtain ⟨c, hac, hbc⟩ := E.directed a b
            refine Quot.sound ⟨c, E.le_trans hpa hac, E.le_trans hqa hac, Prod.ext ?_ ?_⟩
            · change X.map (E.le_trans hpa hac) p.2.1 = X.map (E.le_trans hqa hac) q.2.1
              rw [X.map_comp hpa hac, X.map_comp hqa hac, ha]
            · change Y.map (E.le_trans hpb hbc) p.2.2 = Y.map (E.le_trans hqb hbc) q.2.2
              rw [Y.map_comp hpb hbc, Y.map_comp hqb hbc, hb]
      · rintro ⟨p, q⟩
        induction p using Quot.ind with
        | _ p =>
          induction q using Quot.ind with
          | _ q =>
            obtain ⟨a, hp, hq⟩ := E.directed p.1 q.1
            refine ⟨dirInj (dirProd X Y) a (X.map hp p.2, Y.map hq q.2), Prod.ext ?_ ?_⟩
            · exact Quot.sound ⟨a, E.le_refl a, hp, X.map_id _ _⟩
            · exact Quot.sound ⟨a, E.le_refl a, hq, Y.map_id _ _⟩
    · intro X Y f g
      constructor
      · intro p q h
        induction p using Quot.ind with
        | _ p =>
          induction q using Quot.ind with
          | _ q =>
            obtain ⟨e, hp, hq, he⟩ := dirExact X (congrArg Subtype.val h)
            exact Quot.sound ⟨e, hp, hq, Subtype.ext he⟩
      · rintro ⟨x, hx⟩
        induction x using Quot.ind with
        | _ p =>
          change dirInj Y p.1 (f.app p.1 p.2) = dirInj Y p.1 (g.app p.1 p.2) at hx
          obtain ⟨e, hp, _, he⟩ := dirExact Y hx
          have he' : f.app e (X.map hp p.2) = g.app e (X.map hp p.2) :=
            (f.nat hp _).trans (he.trans (g.nat hp _).symm)
          refine ⟨dirInj (dirEqDiag f g) e ⟨X.map hp p.2, he'⟩, Subtype.ext ?_⟩
          exact Quot.sound ⟨e, E.le_refl e, hp, X.map_id _ _⟩
  · refine ⟨boolCat, exampleFunctor, exampleL, exampleCL, exampleC, exampleLC,
      fun _ _ => rfl, ?_⟩
    rintro α _ ⟨β, _, _⟩
    exact Bool.noConfusion (β.down rfl)
