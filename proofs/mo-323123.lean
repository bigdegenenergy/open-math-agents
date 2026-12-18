import OMAStatements.S_mo_323123
import Mathlib

open OMA.S_mo_323123

namespace OMA.P_mo_323123

universe u

lemma homExt {C : Cat.{u}} {A : Comonad C} {M N : Comod A}
    {f g : ComodHom M N} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

def down {C : Cat.{u}} {A : Comonad C} {M : Comod A} {X : C.Obj}
    (f : ComodHom M (cofreeComod A X)) : C.Hom M.carrier X := C.comp (A.counit X) f.hom

def up {C : Cat.{u}} {A : Comonad C} {M : Comod A} {X : C.Obj}
    (f : C.Hom M.carrier X) : ComodHom M (cofreeComod A X) :=
  ⟨C.comp (A.map f) M.coact, by
    change _ = C.comp (A.comult X) _
    erw [A.map_comp, C.comp_assoc, ← M.coassoc_law, ← C.comp_assoc, A.comult_nat, C.comp_assoc] <;> rfl⟩

@[simp] lemma down_up {C : Cat.{u}} {A : Comonad C} {M : Comod A} {X : C.Obj}
    (f : C.Hom M.carrier X) : down (up f) = f := by
  change C.comp (A.counit X) (C.comp (A.map f) M.coact) = f
  erw [← C.comp_assoc, ← A.counit_nat, C.comp_assoc, M.counit_law, C.comp_id] <;> rfl

@[simp] lemma up_down {C : Cat.{u}} {A : Comonad C} {M : Comod A} {X : C.Obj}
    (f : ComodHom M (cofreeComod A X)) : up (down f) = f := by
  apply homExt
  have hf := f.comm
  change _ = C.comp (A.comult X) f.hom at hf
  change C.comp (A.map (C.comp (A.counit X) f.hom)) M.coact = f.hom
  erw [A.map_comp, C.comp_assoc, hf, ← C.comp_assoc, A.right_counit, C.id_comp] <;> rfl

lemma down_pre {C : Cat.{u}} {A : Comonad C} {L M : Comod A} {X : C.Obj}
    (f : ComodHom M (cofreeComod A X)) (g : ComodHom L M) :
    down ((ComodCat A).comp f g) = C.comp (down f) g.hom := by
  exact (C.comp_assoc _ _ _).symm

lemma down_post {C : Cat.{u}} {A : Comonad C} {M : Comod A} {X Y : C.Obj}
    (k : C.Hom X Y) (f : ComodHom M (cofreeComod A X)) :
    down ((ComodCat A).comp (cofreeMap A k) f) = C.comp k (down f) := by
  unfold down
  change C.comp (A.counit Y) (C.comp (A.map k) f.hom) = _
  erw [← C.comp_assoc, ← A.counit_nat, C.comp_assoc] <;> rfl

def forgetColim {C : Cat.{u}} {A : Comonad C} {I : DirectedPoset.{u}}
    {D : Diagram I (ComodCat A)} {c : Cocone D} (hc : IsColimit D c) :
    IsColimit (forgetDiagram A D) (forgetCocone A c) := by
  let lift (d : Cocone (forgetDiagram A D)) : Cocone D :=
    ⟨cofreeComod A d.pt, fun i => up (d.inj i), by
      intro i j h
      have e := d.compat h
      change C.comp (d.inj j) (D.map h).hom = d.inj i at e
      erw [← up_down ((ComodCat A).comp _ _), down_pre, down_up, e]⟩
  refine ⟨fun d => down (hc.desc (lift d)), ?_, ?_⟩
  · intro d i
    change C.comp _ (c.inj i).hom = d.inj i
    erw [← down_pre, hc.fac, show (lift d).inj i = up (d.inj i) from rfl, down_up]
  · intro d f hf
    have e := hc.uniq (lift d) (up f) (fun i => by
      have hi := hf i
      change C.comp f (c.inj i).hom = d.inj i at hi
      erw [← up_down ((ComodCat A).comp _ _), down_pre, down_up, hi] <;> rfl)
    exact (down_up f).symm.trans (congrArg down e)

lemma joint {C : Cat.{u}} {I : DirectedPoset.{u}} {D : Diagram I C}
    {c : Cocone D} (hc : IsColimit D c) {X : C.Obj} {f g : C.Hom c.pt X}
    (h : ∀ i, C.comp f (c.inj i) = C.comp g (c.inj i)) : f = g := by
  let d : Cocone D := ⟨X, fun i => C.comp g (c.inj i), fun e => by
    rw [C.comp_assoc, c.compat e]⟩
  exact (hc.uniq d f h).trans (hc.uniq d g (fun _ => rfl)).symm

def reflectColim {C : Cat.{u}} {A : Comonad C} {I : DirectedPoset.{u}}
    {D : Diagram I (ComodCat A)} {c : Cocone D}
    (hc : IsColimit (forgetDiagram A D) (forgetCocone A c)) : IsColimit D c := by
  have fac (d : Cocone D) (i : I.Idx) :
      C.comp (hc.desc (forgetCocone A d)) (c.inj i).hom = (d.inj i).hom := hc.fac _ i
  refine ⟨fun d => ⟨hc.desc (forgetCocone A d), joint hc (fun i => ?_)⟩, ?_, ?_⟩
  · change C.comp (C.comp (A.map _) c.pt.coact) (c.inj i).hom =
      C.comp (C.comp d.pt.coact _) (c.inj i).hom
    erw [C.comp_assoc, ← (c.inj i).comm, ← C.comp_assoc, ← A.map_comp, fac,
      (d.inj i).comm, C.comp_assoc, fac]
  · intro d i
    exact homExt (fac d i)
  · intro d f hf
    exact homExt (hc.uniq (forgetCocone A d) f.hom (fun i => congrArg ComodHom.hom (hf i)))

def liftColim {C : Cat.{u}} {A : Comonad C} {I : DirectedPoset.{u}}
    (D : Diagram I (ComodCat A)) (c : Cocone (forgetDiagram A D))
    (hc : IsColimit _ c) :
    ∃ d : Cocone D, d.pt.carrier = c.pt ∧ Nonempty (IsColimit D d) := by
  let d : Cocone (forgetDiagram A D) :=
    ⟨A.obj c.pt, fun i => C.comp (A.map (c.inj i)) (D.obj i).coact, by
      intro i j h
      change C.comp (C.comp _ _) (D.map h).hom = _
      have e := c.compat h
      change C.comp (c.inj j) (D.map h).hom = c.inj i at e
      erw [C.comp_assoc, ← (D.map h).comm, ← C.comp_assoc, ← A.map_comp, e] <;> rfl⟩
  let r := hc.desc d
  have hr (i : I.Idx) : C.comp r (c.inj i) =
      C.comp (A.map (c.inj i)) (D.obj i).coact := hc.fac d i
  let M : Comod A := ⟨c.pt, r, joint hc (fun i => ?_), joint hc (fun i => ?_)⟩
  · let e : Cocone D := ⟨M, fun i => ⟨c.inj i, (hr i).symm⟩,
        fun h => homExt (c.compat h)⟩
    exact ⟨e, rfl, ⟨reflectColim hc⟩⟩
  · change C.comp (C.comp (A.counit c.pt) r) (c.inj i) = _
    erw [C.comp_assoc, hr, ← C.comp_assoc, ← A.counit_nat,
      C.comp_assoc, (D.obj i).counit_law, C.comp_id, C.id_comp]
  · change C.comp (C.comp (A.comult c.pt) r) (c.inj i) =
      C.comp (C.comp (A.map r) r) (c.inj i)
    erw [C.comp_assoc (A.comult _) r, C.comp_assoc (A.map r) r, hr,
      ← C.comp_assoc (A.comult _) (A.map (c.inj i)), ← A.comult_nat,
      C.comp_assoc, (D.obj i).coassoc_law,
      ← C.comp_assoc (A.map r) (A.map (c.inj i)), ← A.map_comp r (c.inj i),
      hr, A.map_comp, C.comp_assoc] <;> rfl

lemma compactUp {C : Cat.{u}} {A : Comonad C} (pres : PreservesDirectedColimits A)
    (M : Comod A) (hm : IsCompact C M.carrier) : IsCompact (ComodCat A) M := by
  intro I D c ⟨hc⟩
  let hu := forgetColim hc
  obtain ⟨fac, eq⟩ := hm ⟨hu⟩
  obtain ⟨_, eqA⟩ := hm (pres (D := forgetDiagram A D) (c := forgetCocone A c) ⟨hu⟩)
  constructor
  · intro f
    obtain ⟨i, g, hg⟩ := fac f.hom
    change C.comp (c.inj i).hom g = f.hom at hg
    have h : C.comp (A.map (c.inj i).hom) (C.comp (A.map g) M.coact) =
        C.comp (A.map (c.inj i).hom) (C.comp (D.obj i).coact g) := by
      erw [← C.comp_assoc, ← A.map_comp, hg, f.comm,
        ← C.comp_assoc, (c.inj i).comm, C.comp_assoc, hg]
    obtain ⟨j, e, he⟩ := eqA i _ _ h
    change C.comp (A.map (D.map e).hom) (C.comp (A.map g) M.coact) =
      C.comp (A.map (D.map e).hom) (C.comp (D.obj i).coact g) at he
    have comm : C.comp (A.map (C.comp (D.map e).hom g)) M.coact =
        C.comp (D.obj j).coact (C.comp (D.map e).hom g) := by
      erw [A.map_comp, C.comp_assoc, he, ← C.comp_assoc, (D.map e).comm, C.comp_assoc]
    exact ⟨j, ⟨_, comm⟩, homExt (by
      change C.comp (c.inj j).hom (C.comp (D.map e).hom g) = _
      have hc' : C.comp (c.inj j).hom (D.map e).hom = (c.inj i).hom :=
        congrArg ComodHom.hom (c.compat e)
      exact (C.comp_assoc _ _ _).symm.trans ((congrArg (fun k => C.comp k g) hc').trans hg))⟩
  · intro i f g h
    obtain ⟨j, e, he⟩ := eq i f.hom g.hom (congrArg ComodHom.hom h)
    exact ⟨j, e, homExt he⟩

lemma cofreeColim {C : Cat.{u}} {A : Comonad C} (pres : PreservesDirectedColimits A)
    {I : DirectedPoset.{u}} {D : Diagram I C} {c : Cocone D}
    (hc : Nonempty (IsColimit D c)) :
    Nonempty (IsColimit (cofreeDiagram A D) (cofreeCocone A c)) := by
  obtain ⟨ha⟩ := pres hc
  exact ⟨reflectColim ha⟩

lemma compactDown {C : Cat.{u}} {A : Comonad C} (pres : PreservesDirectedColimits A)
    (M : Comod A) (hm : IsCompact (ComodCat A) M) : IsCompact C M.carrier := by
  intro I D c hc
  obtain ⟨fac, eq⟩ := hm (cofreeColim pres hc)
  constructor
  · intro f
    obtain ⟨i, g, h⟩ := fac (up f)
    exact ⟨i, down g, (down_post (c.inj i) g).symm.trans
      ((congrArg down h).trans (down_up f))⟩
  · intro i f g h
    have e : (ComodCat A).comp ((cofreeCocone A c).inj i) (up f) =
        (ComodCat A).comp ((cofreeCocone A c).inj i) (up g) := by
      have hd : down ((ComodCat A).comp (cofreeMap A (c.inj i)) (up f)) =
          down ((ComodCat A).comp (cofreeMap A (c.inj i)) (up g)) := by
        simpa only [down_post, down_up] using h
      exact (up_down _).symm.trans ((congrArg (fun k => up (M := M) k) hd).trans (up_down _))
    obtain ⟨j, k, hk⟩ := eq i _ _ e
    have hf := (down_post (D.map k) (up (M := M) f)).trans
      (congrArg (C.comp (D.map k)) (down_up f))
    have hg := (down_post (D.map k) (up (M := M) g)).trans
      (congrArg (C.comp (D.map k)) (down_up g))
    exact ⟨j, k, hf.symm.trans ((congrArg down hk).trans hg)⟩

end OMA.P_mo_323123

namespace OMA.P_mo_323123

lemma prodPres (S : Type) : PreservesDirectedColimits (prodComonad S) := by
  intro I D c ⟨hc⟩
  let slice (d : Cocone (mapDiagramComonad (prodComonad S) D)) (s : S) : Cocone D :=
    ⟨d.pt, fun i x => d.inj i (x, s), fun h => funext fun x => congrFun (d.compat h) (x, s)⟩
  refine ⟨⟨fun d p => hc.desc (slice d p.2) p.1, ?_, ?_⟩⟩
  · intro d i
    exact funext fun p => congrFun (hc.fac (slice d p.2) i) p.1
  · intro d f hf
    exact funext fun ⟨x, s⟩ => congrFun (hc.uniq (slice d s) (fun y => f (y, s))
      (fun i => funext fun y => congrFun (hf i) (y, s))) x

def Stage {I : DirectedPoset.{0}} (D : Diagram I TypeCat) := Σ i, D.obj i

def Rel {I : DirectedPoset.{0}} (D : Diagram I TypeCat) (x y : Stage D) : Prop :=
  ∃ (j : I.Idx) (hx : I.le x.1 j) (hy : I.le y.1 j), D.map hx x.2 = D.map hy y.2

def stages {I : DirectedPoset.{0}} (D : Diagram I TypeCat) : Setoid (Stage D) where
  r := Rel D
  iseqv := ⟨fun x => ⟨x.1, I.refl _, I.refl _, rfl⟩, by
    rintro x y ⟨j, hx, hy, e⟩
    exact ⟨j, hy, hx, e.symm⟩, by
    rintro x y z ⟨j, hx, hy, e⟩ ⟨k, hy', hz, e'⟩
    obtain ⟨l, hj, hk⟩ := I.directed j k
    refine ⟨l, I.trans hx hj, I.trans hz hk, ?_⟩
    have h₁ := congrFun (D.map_trans hx hj) x.2
    have h₂ := congrFun (D.map_trans hy hj) y.2
    have h₃ := congrFun (D.map_trans hy' hk) y.2
    have h₄ := congrFun (D.map_trans hz hk) z.2
    exact h₁.trans ((congrArg (D.map hj) e).trans
      (h₂.symm.trans (h₃.trans ((congrArg (D.map hk) e').trans h₄.symm))))⟩

def quotCocone {I : DirectedPoset.{0}} (D : Diagram I TypeCat) : Cocone D :=
  ⟨Quotient (stages D), fun i x => Quotient.mk _ ⟨i,x⟩, fun {i j} h => funext fun x =>
    Quotient.sound ⟨j, I.refl j, h, congrFun (D.map_refl j) (D.map h x)⟩⟩

def quotColim {I : DirectedPoset.{0}} (D : Diagram I TypeCat) :
    IsColimit D (quotCocone D) := by
  refine ⟨fun d => Quotient.lift (fun x : Stage D => d.inj x.1 x.2) ?_, fun _ _ => rfl, ?_⟩
  · rintro x y ⟨j, hx, hy, e⟩
    exact (congrFun (d.compat hx) x.2).symm.trans
      ((congrArg (d.inj j) e).trans (congrFun (d.compat hy) y.2))
  · intro d f hf
    exact funext fun q => Quotient.inductionOn q (fun x => congrFun (hf x.1) x.2)

lemma injRel {I : DirectedPoset.{0}} {D : Diagram I TypeCat} {c : Cocone D}
    (hc : IsColimit D c) {x y : Stage D} (h : c.inj x.1 x.2 = c.inj y.1 y.2) : Rel D x y := by
  have hx := congrFun (hc.fac (quotCocone D) x.1) x.2
  have hy := congrFun (hc.fac (quotCocone D) y.1) y.2
  exact Quotient.exact (hx.symm.trans ((congrArg (hc.desc (quotCocone D)) h).trans hy))

lemma finiteCompact (X : Type) [Finite X] : IsCompact TypeCat X := by
  classical
  intro I D c ⟨hc⟩
  have ub (k : X → I.Idx) : ∃ j, ∀ x, I.le (k x) j := by
    letI := Fintype.ofFinite X
    have hex (s : Finset X) : ∃ j, ∀ x ∈ s, I.le (k x) j := by
      induction s using Finset.induction with
      | empty => exact ⟨I.base, by simp⟩
      | insert x s _ ih =>
        obtain ⟨j, hj⟩ := ih
        obtain ⟨l, hx, hl⟩ := I.directed (k x) j
        exact ⟨l, fun y hy => (Finset.mem_insert.mp hy).elim
          (fun e => e ▸ hx) (fun e => I.trans (hj y e) hl)⟩
    simpa using hex Finset.univ
  constructor
  · intro f
    have surj : Function.Surjective ((quotColim D).desc c) := by
      intro y
      have e := joint hc (g := TypeCat.id c.pt) (f := TypeCat.comp
        ((quotColim D).desc c) (hc.desc (quotCocone D))) (fun i => by
        rw [TypeCat.comp_assoc, hc.fac, (quotColim D).fac, TypeCat.id_comp])
      exact ⟨hc.desc (quotCocone D) y, congrFun e y⟩
    have h (x : X) : ∃ p : Stage D, c.inj p.1 p.2 = f x := by
      obtain ⟨q, e⟩ := surj (f x)
      refine Quotient.inductionOn q (fun p e => ⟨p, e⟩) e
    choose p hp using h
    obtain ⟨j, hj⟩ := ub (fun x => (p x).1)
    exact ⟨j, fun x => D.map (hj x) (p x).2, funext fun x =>
      (congrFun (c.compat (hj x)) (p x).2).trans (hp x)⟩
  · intro i f g e
    have h (x : X) : ∃ (j : I.Idx) (k : I.le i j), D.map k (f x) = D.map k (g x) := by
      obtain ⟨j, k, _, hk⟩ := injRel hc (x := ⟨i, f x⟩) (y := ⟨i, g x⟩) (congrFun e x)
      exact ⟨j, k, hk⟩
    choose j k hk using h
    obtain ⟨l, hl⟩ := ub j
    obtain ⟨m, hi, hm⟩ := I.directed i l
    exact ⟨m, hi, funext fun x => by
      let he := I.trans (hl x) hm
      change D.map (I.trans (k x) he) (f x) = D.map (I.trans (k x) he) (g x)
      rw [D.map_trans (k x) he]
      exact congrArg (D.map (I.trans (hl x) hm)) (hk x)⟩

abbrev natIdx : DirectedPoset.{0} where
  Idx := Nat
  le := Nat.le
  base := 0
  refl := Nat.le_refl
  trans := Nat.le_trans
  directed i j := ⟨max i j, Nat.le_max_left i j, Nat.le_max_right i j⟩

abbrev boundedNat : Diagram natIdx TypeCat where
  obj n := {x : Nat // x ≤ n}
  map h x := ⟨x.1, Nat.le_trans x.2 h⟩
  map_refl _ := rfl
  map_trans _ _ := rfl

abbrev prefixCocone : Cocone boundedNat := ⟨Nat, fun _ x => x.val, fun _ => rfl⟩

def prefixColim : IsColimit boundedNat prefixCocone := by
  refine ⟨fun d n => d.inj n ⟨n, Nat.le_refl n⟩, ?_, ?_⟩
  · intro d i
    exact funext fun x => (congrFun (d.compat x.2) ⟨x.1, Nat.le_refl _⟩).symm
  · intro d f hf
    exact funext fun n => congrFun (hf n) ⟨n, Nat.le_refl n⟩

lemma natNoncompact : ¬ IsCompact TypeCat ((prodComonad Nat).obj PUnit) := by
  intro hc
  obtain ⟨i, g, hg⟩ := (hc ⟨prefixColim⟩).1 Prod.snd
  have e := congrFun hg (PUnit.unit, i + 1)
  change (g (PUnit.unit, i + 1)).val = i + 1 at e
  have h := (g (PUnit.unit, i + 1)).property
  omega

end OMA.P_mo_323123

open OMA.P_mo_323123

theorem OMA.solution : type_of% @OMA.S_mo_323123.main := by
  refine ⟨⟨fun A => ⟨@down _ A, @up _ A, @up_down _ A, @down_up _ A, @down_post _ A⟩,
    by
      intro C A I D c ⟨h⟩
      exact ⟨forgetColim h⟩⟩, ?_, ?_, ?_⟩
  · intro C A p
    exact ⟨cofreeColim p, by
      intro I D c ⟨hc⟩
      obtain ⟨d, hd, h⟩ := liftColim D c hc
      exact ⟨d.pt, d, hd, h⟩, fun M => ⟨compactDown p M, compactUp p M⟩⟩
  · intro C A p h X hx
    exact compactUp p _ (h _ hx)
  · exact ⟨prodPres Bool, prodPres Nat, finiteCompact PUnit,
      compactUp (prodPres Bool) _ (finiteCompact (PUnit × Bool)),
      fun h => natNoncompact (compactDown (prodPres Nat) _ h)⟩
