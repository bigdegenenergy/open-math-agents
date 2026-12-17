import OMAStatements.S_mo_499650
import Mathlib

open OMA.S_mo_499650

namespace OMA.P_mo_499650

open Classical

theorem pair_comp (C : Cat) (P : HasBinaryProducts C) {W Z X Y : C.Obj} (h : C.Hom W Z)
    (f : C.Hom Z X) (g : C.Hom Z Y) :
    C.comp h (P.pair f g) = P.pair (C.comp h f) (C.comp h g) := by
  apply P.pair_unique
  · rw [C.comp_assoc, P.fst_pair]
  · rw [C.comp_assoc, P.snd_pair]

theorem lawvere (C : Cat) (P : HasBinaryProducts C) (V B Z : C.Obj) (s : C.Hom B B)
    (E : HasExp C P V B) (R : IsRetract C E.exp V) : ∃ b : C.Hom Z B, C.comp b s = b := by
  obtain ⟨g', hg'⟩ : ∃ g' : C.Hom (P.prod V V) B,
      g' = C.comp (P.pair (C.comp (P.fst V V) R.retr) (P.snd V V)) E.ev := ⟨_, rfl⟩
  obtain ⟨diag, hdiag⟩ : ∃ d : C.Hom V (P.prod V V), d = P.pair (C.id V) (C.id V) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : C.Hom (P.prod Z V) B,
      k = C.comp (P.snd Z V) (C.comp diag (C.comp g' s)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : C.Hom Z E.exp, c = E.curry k := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : C.Hom Z V, p = C.comp c R.incl := ⟨_, rfl⟩
  have hdg : C.comp diag g' = C.comp (P.pair R.retr (C.id V)) E.ev := by
    rw [hdiag, hg', ← C.comp_assoc, pair_comp, ← C.comp_assoc, P.fst_pair, P.snd_pair,
      C.id_comp]
  have hpr : C.comp p R.retr = c := by
    rw [hp, C.comp_assoc, R.retr_incl, C.comp_id]
  have hpair : P.pair c p =
      C.comp (P.pair (C.id Z) p) (P.pair (C.comp (P.fst Z V) c) (P.snd Z V)) := by
    rw [pair_comp, ← C.comp_assoc, P.fst_pair, C.id_comp, P.snd_pair]
  have hb : C.comp p (C.comp diag g') = C.comp (P.pair (C.id Z) p) k := by
    rw [hdg, ← C.comp_assoc, pair_comp, C.comp_id, hpr, hpair, C.comp_assoc, hc, E.ev_curry]
  refine ⟨C.comp p (C.comp diag g'), ?_⟩
  symm
  calc C.comp p (C.comp diag g') = C.comp (P.pair (C.id Z) p) k := hb
    _ = C.comp p (C.comp diag (C.comp g' s)) := by rw [hk, ← C.comp_assoc, P.snd_pair]
    _ = C.comp (C.comp p (C.comp diag g')) s := by rw [C.comp_assoc, C.comp_assoc]

/-! Set universes -/

theorem set_mono_inj (U : SetUniverse) {A B : U.Obj} (m : (SetCat U).Hom A B)
    (hm : IsMono (SetCat U) m) : ∀ a a' : U.El A, m a = m a' → a = a' := by
  intro a a' h
  have := @hm U.unitObj (fun _ => a) (fun _ => a') (funext fun _ => h)
  exact congrFun this U.pt

def setTerm (U : SetUniverse) : HasTerminal (SetCat U) where
  term := U.unitObj
  toTerm := fun _ _ => U.pt
  toTerm_unique := fun f => funext fun x => U.unit_uniq _

def setProd (U : SetUniverse) : HasBinaryProducts (SetCat U) where
  prod := U.prodObj
  fst := fun _ _ p => (U.prodTo p).1
  snd := fun _ _ p => (U.prodTo p).2
  pair := fun f g z => U.prodFrom (f z, g z)
  fst_pair := fun f g => funext fun z => by
    exact congrArg Prod.fst (U.prod_right (f z, g z))
  snd_pair := fun f g => funext fun z => by
    exact congrArg Prod.snd (U.prod_right (f z, g z))
  pair_unique := fun f g h h1 h2 => funext fun z => by
    show h z = U.prodFrom (f z, g z)
    calc h z = U.prodFrom (U.prodTo (h z)) := (U.prod_left _).symm
      _ = _ := congrArg U.prodFrom
        (Prod.ext (congrFun h1 z) (congrFun h2 z) : U.prodTo (h z) = (f z, g z))

noncomputable def setEq (U : SetUniverse) : HasEqualizers (SetCat U) where
  eqObj := fun {X} {_} f g => U.sepObj X (fun x => f x = g x)
  eqHom := fun {X} {_} f g => U.sepIncl X (fun x => f x = g x)
  eq_cond := fun {X} {_} f g => funext fun y =>
    (U.sep_mem X (fun x => f x = g x) (U.sepIncl X _ y)).1 ⟨y, rfl⟩
  eqLift := fun {_} {X} {_} f g h hh => fun z =>
    Classical.choose ((U.sep_mem X (fun x => f x = g x) (h z)).2 (congrFun hh z))
  eqLift_fac := fun {_} {X} {_} f g h hh => funext fun z =>
    Classical.choose_spec ((U.sep_mem X (fun x => f x = g x) (h z)).2 (congrFun hh z))
  eqLift_unique := fun {_} {X} {_} f g h hh k hk => funext fun z =>
    U.sep_inj X _ _ _ (by
      rw [Classical.choose_spec ((U.sep_mem X (fun x => f x = g x) (h z)).2 (congrFun hh z))]
      exact congrFun hk z)

def setExp (U : SetUniverse) (A B : U.Obj) : HasExp (SetCat U) (setProd U) A B where
  exp := U.funObj A B
  ev := fun p => U.funApp (U.prodTo p).1 (U.prodTo p).2
  curry := fun f z => U.funAbs (fun a => f (U.prodFrom (z, a)))
  ev_curry := fun f => funext fun p => by
    show U.funApp (U.prodTo (U.prodFrom (U.funAbs (fun a => f (U.prodFrom ((U.prodTo p).1, a))),
      (U.prodTo p).2))).1 (U.prodTo (U.prodFrom (U.funAbs (fun a => f (U.prodFrom
      ((U.prodTo p).1, a))), (U.prodTo p).2))).2 = f p
    erw [U.prod_right, U.fun_beta]
    exact congrArg f (U.prod_left p)
  curry_unique := fun f g hg => funext fun z => by
    show g z = U.funAbs (fun a => f (U.prodFrom (z, a)))
    rw [← U.fun_eta (g z)]
    congr 1
    funext a
    have := congrFun hg (U.prodFrom (z, a))
    change U.funApp (U.prodTo (U.prodFrom (g (U.prodTo (U.prodFrom (z, a))).1,
      (U.prodTo (U.prodFrom (z, a))).2))).1 (U.prodTo (U.prodFrom (g (U.prodTo
      (U.prodFrom (z, a))).1, (U.prodTo (U.prodFrom (z, a))).2))).2 = f (U.prodFrom (z, a))
      at this
    erw [U.prod_right, U.prod_right] at this
    exact this

noncomputable def setSub (U : SetUniverse) : HasSubobjectClassifier (SetCat U) (setTerm U) where
  Ω := U.boolObj
  trueHom := fun _ => U.tt
  char := fun m _ => fun x => if ∃ a, m a = x then U.tt else U.ff
  char_pullback := fun {A} {B} m hm => by
    constructor
    · funext a
      show (if ∃ a', m a' = m a then U.tt else U.ff) = U.tt
      rw [if_pos ⟨a, rfl⟩]
    · intro Z h1 h2 hh
      have hz : ∀ z, ∃ a, m a = h1 z := by
        intro z
        by_contra hne
        have := congrFun hh z
        change (if ∃ a, m a = h1 z then U.tt else U.ff) = U.tt at this
        rw [if_neg hne] at this
        exact U.ff_ne_tt this
      refine ⟨fun z => Classical.choose (hz z),
        ⟨funext fun z => Classical.choose_spec (hz z), funext fun z => (U.unit_uniq _).symm⟩, ?_⟩
      intro u' hu1 _
      funext z
      apply set_mono_inj U m hm
      rw [Classical.choose_spec (hz z)]
      exact congrFun hu1 z
  char_unique := fun {A} {B} m hm χ hχ => by
    funext x
    by_cases hx : ∃ a, m a = x
    · obtain ⟨a, rfl⟩ := hx
      show χ (m a) = if ∃ a', m a' = m a then U.tt else U.ff
      rw [if_pos ⟨a, rfl⟩]
      exact congrFun hχ.1 a
    · show χ x = if ∃ a, m a = x then U.tt else U.ff
      rw [if_neg hx]
      rcases U.bool_elim (χ x) with h | h
      · exact h
      · exfalso
        obtain ⟨u, ⟨hu1, _⟩, _⟩ := hχ.2 (Z := U.unitObj) (fun _ => x) (fun _ => U.pt)
          (funext fun _ => h)
        exact hx ⟨u U.pt, congrFun hu1 U.pt⟩

noncomputable def setTopos (U : SetUniverse) : ElementaryTopos (SetCat U) where
  term := setTerm U
  prod := setProd U
  eq := setEq U
  exp := setExp U
  subobj := setSub U

noncomputable def finU : SetUniverse where
  Obj := ℕ
  El n := Fin n
  unitObj := 1
  pt := 0
  unit_uniq x := Subsingleton.elim _ _
  boolObj := 2
  ff := 0
  tt := 1
  ff_ne_tt := by decide
  bool_elim x := by fin_cases x <;> simp
  prodObj m n := m * n
  prodTo p := finProdFinEquiv.symm p
  prodFrom p := finProdFinEquiv p
  prod_left p := finProdFinEquiv.apply_symm_apply p
  prod_right p := finProdFinEquiv.symm_apply_apply p
  sepObj A P := Nat.card {x : Fin A // P x}
  sepIncl A P y := ((Finite.equivFin {x : Fin A // P x}).symm y).1
  sep_inj A P x y h := (Finite.equivFin _).symm.injective (Subtype.ext h)
  sep_mem A P x := ⟨fun ⟨y, hy⟩ => hy ▸ ((Finite.equivFin {x : Fin A // P x}).symm y).2,
    fun h => ⟨Finite.equivFin {x : Fin A // P x} ⟨x, h⟩, by simp⟩⟩
  funObj m n := n ^ m
  funApp e := finFunctionFinEquiv.symm e
  funAbs f := finFunctionFinEquiv f
  fun_beta f x := congrFun (finFunctionFinEquiv.symm_apply_apply f) x
  fun_eta e := finFunctionFinEquiv.apply_symm_apply e

/-! Class models -/

theorem class_no_exp (M : ClassSetModel) (P : HasBinaryProducts (ClassCat M))
    (E : HasExp (ClassCat M) P ⟨fun _ => True, M.univ_isClass⟩
      ⟨fun x => x = M.v0 ∨ x = M.v1, M.bool_isClass⟩) : False := by
  obtain ⟨neg, hneg, h0, h1⟩ := M.neg_isClassFunc
  let V : (ClassCat M).Obj := ⟨fun _ => True, M.univ_isClass⟩
  let B : (ClassCat M).Obj := ⟨fun x => x = M.v0 ∨ x = M.v1, M.bool_isClass⟩
  let s : (ClassCat M).Hom B B := ⟨neg, hneg⟩
  let f0 : (ClassCat M).Hom (P.prod V V) B :=
    ⟨fun _ => ⟨M.v0, Or.inl rfl⟩, M.const_isClassFunc _ _ _⟩
  let a0 : Subtype E.exp.pred := (E.curry f0).fn ⟨M.v0, trivial⟩
  obtain ⟨r, hr, hri⟩ := M.retr_univ_isClassFunc E.exp.isClass a0
  let R : IsRetract (ClassCat M) E.exp V :=
    { incl := ⟨fun x => ⟨x.1, trivial⟩, M.incl_univ_isClassFunc _⟩
      retr := ⟨r, hr⟩
      retr_incl := by
        show ClassHom.mk _ _ = ClassHom.mk _ _
        congr 1
        funext x
        exact hri x }
  obtain ⟨b, hb⟩ := lawvere (ClassCat M) P V B V s E R
  have := congrArg (fun h => h.fn ⟨M.v0, trivial⟩) hb
  change neg (b.fn ⟨M.v0, trivial⟩) = b.fn ⟨M.v0, trivial⟩ at this
  generalize b.fn ⟨M.v0, trivial⟩ = y at this
  obtain ⟨y, hy⟩ := y
  rcases hy with rfl | rfl
  · exact M.v0_ne_v1 (congrArg Subtype.val (h0.symm.trans this)).symm
  · exact M.v0_ne_v1 (congrArg Subtype.val (h1.symm.trans this))

theorem nf_no_exp (M : UniversalSetModel) (P : HasBinaryProducts (NFSetCat M))
    (E : HasExp (NFSetCat M) P (nfUniv M) (nfBool M)) : False := by
  obtain ⟨neg, hneg, h0, h1⟩ := M.neg_isSetFunc
  let V : (NFSetCat M).Obj := nfUniv M
  let B : (NFSetCat M).Obj := nfBool M
  let s : (NFSetCat M).Hom B B := ⟨neg, hneg⟩
  let f0 : (NFSetCat M).Hom (P.prod V V) B :=
    ⟨fun _ => ⟨M.v0, Or.inl rfl⟩, M.const_isSetFunc _ _ _⟩
  let a0 : Subtype E.exp.pred := (E.curry f0).fn ⟨M.v0, trivial⟩
  obtain ⟨r, hr, hri⟩ := M.retr_univ_isSetFunc E.exp.isSet a0
  let R : IsRetract (NFSetCat M) E.exp V :=
    { incl := ⟨fun x => ⟨x.1, trivial⟩, M.incl_univ_isSetFunc _⟩
      retr := ⟨r, hr⟩
      retr_incl := by
        show NFHom.mk _ _ = NFHom.mk _ _
        congr 1
        funext x
        exact hri x }
  obtain ⟨b, hb⟩ := lawvere (NFSetCat M) P V B V s E R
  have := congrArg (fun h => h.fn ⟨M.v0, trivial⟩) hb
  change neg (b.fn ⟨M.v0, trivial⟩) = b.fn ⟨M.v0, trivial⟩ at this
  generalize b.fn ⟨M.v0, trivial⟩ = y at this
  obtain ⟨y, hy⟩ := y
  rcases hy with rfl | rfl
  · exact M.v0_ne_v1 (congrArg Subtype.val (h0.symm.trans this)).symm
  · exact M.v0_ne_v1 (congrArg Subtype.val (h1.symm.trans this))

noncomputable def classModel : ClassSetModel where
  sets := finU
  SetVal := ℕ
  v0 := 0
  v1 := 1
  v0_ne_v1 := by decide
  opair a b := Nat.pair a b
  ofst n := (Nat.unpair n).1
  osnd n := (Nat.unpair n).2
  ofst_opair a b := by simp
  osnd_opair a b := by simp
  IsClass _ := True
  univ_isClass := trivial
  unit_isClass := trivial
  bool_isClass := trivial
  prod_isClass _ _ := trivial
  IsClassFunc _ _ _ := True
  id_isClassFunc _ := trivial
  comp_isClassFunc _ _ := trivial
  const_isClassFunc _ _ _ := trivial
  incl_univ_isClassFunc _ := trivial
  retr_univ_isClassFunc {A} _ a0 :=
    ⟨fun y => if h : A y.1 then ⟨y.1, h⟩ else a0, trivial, fun x => dif_pos x.2⟩
  neg_isClassFunc :=
    ⟨fun x => if x.1 = 0 then ⟨1, Or.inr rfl⟩ else ⟨0, Or.inl rfl⟩, trivial, by simp, by simp⟩

noncomputable def nfModel : UniversalSetModel where
  SetVal := ℕ
  v0 := 0
  v1 := 1
  v0_ne_v1 := by decide
  IsSet _ := True
  univ_isSet := trivial
  unit_isSet := trivial
  bool_isSet := trivial
  IsSetFunc _ _ _ := True
  id_isSetFunc _ := trivial
  comp_isSetFunc _ _ := trivial
  const_isSetFunc _ _ _ := trivial
  incl_univ_isSetFunc _ := trivial
  retr_univ_isSetFunc {A} _ a0 :=
    ⟨fun y => if h : A y.1 then ⟨y.1, h⟩ else a0, trivial, fun x => dif_pos x.2⟩
  neg_isSetFunc :=
    ⟨fun x => if x.1 = 0 then ⟨1, Or.inr rfl⟩ else ⟨0, Or.inl rfl⟩, trivial, by simp, by simp⟩

end OMA.P_mo_499650

theorem OMA.solution : type_of% @OMA.S_mo_499650.main := by
  refine ⟨?_, ⟨fun U => ⟨OMA.P_mo_499650.setTopos U⟩, ⟨OMA.P_mo_499650.finU⟩⟩,
    ⟨fun M => ⟨⟨OMA.P_mo_499650.setTopos M.sets⟩, ?_, ?_⟩, ⟨OMA.P_mo_499650.classModel⟩⟩,
    ⟨fun M => ⟨?_, ?_, ?_⟩, ⟨OMA.P_mo_499650.nfModel⟩⟩⟩
  · intro C T P V B s hs E R
    obtain ⟨b, hb⟩ := OMA.P_mo_499650.lawvere C P V B T.term s E R
    exact hs b hb
  · rintro ⟨X⟩
    exact OMA.P_mo_499650.class_no_exp M X.prod (X.exp _ _)
  · rintro ⟨X⟩
    exact OMA.P_mo_499650.class_no_exp M X.prod (X.exp _ _)
  · rintro P ⟨E⟩
    exact OMA.P_mo_499650.nf_no_exp M P E
  · rintro ⟨X⟩
    exact OMA.P_mo_499650.nf_no_exp M X.prod (X.exp _ _)
  · rintro ⟨X⟩
    exact OMA.P_mo_499650.nf_no_exp M X.prod (X.exp _ _)
