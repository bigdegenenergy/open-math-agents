import OMAStatements.S_mo_332759
import Mathlib.Tactic

open OMA.S_mo_332759

namespace OMA.P_mo_332759

def vertex {n : Nat} (i : Fin (n+1)) : SimplexHom 0 n :=
  ⟨fun _ => i, fun _ _ _ => Nat.le_refl _⟩

def edge {n : Nat} (i j : Fin (n+1)) (h : i.val ≤ j.val) : SimplexHom 1 n where
  toFun k := if k.val = 0 then i else j
  mono a b hab := by
    split <;> split
    · exact Nat.le_refl _
    · exact h
    · omega
    · exact Nat.le_refl _

def first (n : Nat) : Fin (n+1) := ⟨0, Nat.zero_lt_succ _⟩
def last (n : Nat) : Fin (n+1) := ⟨n, Nat.lt_succ_self _⟩

theorem vertex_zero {n : Nat} (a : SimplexHom 0 n) :
    vertex (a.toFun (first 0)) = a := by
  cases a with
  | mk f hf =>
    unfold vertex
    congr
    funext i
    have hi : i = first 0 := Fin.ext (by have := i.isLt; omega)
    rw [hi]

theorem legs {C : Cat} {X : SimplicialObj C} {Y : C.Obj}
    (f : TruncatedFork X Y) {n : Nat} (i : Fin (n+1)) :
    C.comp f.leg0 (X.map (vertex i)) = C.comp f.leg0 (X.map (vertex (first n))) := by
  let e := edge (first n) i (Nat.zero_le _)
  change C.comp f.leg0 (X.map (e.comp delta0)) =
    C.comp f.leg0 (X.map (e.comp delta1))
  rw [X.map_comp, X.map_comp, ← C.comp_assoc, ← C.comp_assoc, f.coeq]

def toFork {C : Cat} {X : SimplicialObj C} {Y : C.Obj}
    (c : SimplicialCocone X Y) : TruncatedFork X Y :=
  ⟨c.leg 0, (c.compat delta0).trans (c.compat delta1).symm⟩

def ofFork {C : Cat} {X : SimplicialObj C} {Y : C.Obj}
    (f : TruncatedFork X Y) : SimplicialCocone X Y where
  leg n := C.comp f.leg0 (X.map (vertex (first n)))
  compat := by
    intro m n a
    rw [C.comp_assoc, ← X.map_comp]
    exact legs f (a.toFun (first m))

def toDiag (F : SimplicialSSet) : SSetHom (coendRealization F) (diagSSet F) where
  toFun := Quot.lift (fun r => (F.face r.coord).toFun r.val) (by
    intro a b h
    cases h with
    | step a x b => exact (F.face_comp a b _ x).symm)
  natural := by
    intro m n a q
    induction q using Quot.ind with
    | _ r =>
      change (F.face (r.coord.comp a)).toFun ((F.level r.deg).map a r.val) =
        (F.face a).toFun ((F.level n).map a ((F.face r.coord).toFun r.val))
      rw [F.face_comp, (F.face r.coord).natural]

def ofDiag (F : SimplicialSSet) : SSetHom (diagSSet F) (coendRealization F) where
  toFun := fun {n} x => Quot.mk _ ⟨n, x, SimplexHom.id n⟩
  natural := by
    intro m n a x
    exact Quot.sound (CoendRel.step a ((F.level n).map a x) (SimplexHom.id m))

def toBK (F : SimplicialSSet) :
    SSetHom (truncatedCoeq (bkReplacement F)) (bkHocolim F) where
  toFun := Quot.lift (fun s => ⟨s.nerve, s.val⟩) (by
    intro a b h
    cases h
    rfl)
  natural := by
    intro m n a q
    induction q using Quot.ind
    rfl

theorem anchor_eq (F : SimplicialSSet) {k : Nat} (s : BKRepSimplex F 0 k) :
    Quot.mk (CoeqRel (bkReplacement F) k) s =
      Quot.mk _ ⟨s.nerve, vertex (first (s.nerve.obj (last k))), s.val⟩ := by
  let t : BKRepSimplex F 1 k :=
    ⟨s.nerve, edge (first _) (s.anchor.toFun (first 0)) (Nat.zero_le _), s.val⟩
  have ht : ((bkReplacement F).face delta0).toFun t = s := by
    change BKRepSimplex.mk s.nerve (vertex (s.anchor.toFun (first 0))) s.val = _
    rw [vertex_zero]
  have h := Quot.sound (CoeqRel.step (G := bkReplacement F) (k := k) t)
  rw [ht] at h
  exact h

def bkSection (F : SimplicialSSet) {k : Nat} (s : BKSimplex F k) :
    BKRepSimplex F 0 k :=
  ⟨s.nerve, vertex (first _), s.val⟩

def ofBK (F : SimplicialSSet) :
    SSetHom (bkHocolim F) (truncatedCoeq (bkReplacement F)) where
  toFun s := Quot.mk _ (bkSection F s)
  natural := by
    intro m n a s
    exact (anchor_eq F ((bkReplacement F).level 0 |>.map a (bkSection F s))).symm

def aug (F : SimplicialSSet) : SimplicialSSetHom (bkReplacement F) F where
  comp p :=
    { toFun := fun {k} s =>
        (F.face ((s.nerve.mor (Nat.zero_le k)).comp s.anchor)).toFun s.val
      natural := by
        intro m k a s
        change BKRepSimplex F p k at s
        let i := a.toFun (first m)
        let j := a.toFun (last m)
        have hij : i.val ≤ j.val := a.mono _ _ (Nat.zero_le m)
        have hj : j.val ≤ k := Nat.le_of_lt_succ j.isLt
        let u := s.nerve.mor (i := first k) (j := i) (Nat.zero_le i.val)
        let v := s.nerve.mor hij
        let w := s.nerve.mor (i := j) (j := last k) hj
        have hcomp : ((u.comp v).comp w).comp s.anchor =
            (s.nerve.mor (Nat.zero_le k)).comp s.anchor := by
          have h₁ := s.nerve.mor_comp (i := first k) (j := i) (l := j)
            (Nat.zero_le i.val) hij
          have h₂ := s.nerve.mor_comp (i := first k) (j := j) (l := last k)
            (Nat.zero_le j.val) hj
          exact congrArg (fun t => (t.comp w).comp s.anchor) h₁.symm |>.trans
            (congrArg (fun t => t.comp s.anchor) h₂.symm)
        let b := v.comp (w.comp s.anchor)
        change (F.face b).toFun ((F.level _).map a ((F.face u).toFun s.val)) =
          (F.level p).map a ((F.face ((s.nerve.mor (Nat.zero_le k)).comp s.anchor)).toFun s.val)
        calc
          _ = (F.face b).toFun ((F.face u).toFun ((F.level _).map a s.val)) :=
            congrArg (F.face b).toFun ((F.face u).natural a s.val).symm
          _ = (F.face (((u.comp v).comp w).comp s.anchor)).toFun
                ((F.level _).map a s.val) := (F.face_comp u b _ _).symm
          _ = _ := by
            rw [hcomp]
            exact (F.face _).natural a s.val }
  comm := by
    intro p q a k s
    exact F.face_comp ((s.nerve.mor (Nat.zero_le k)).comp s.anchor) a k s.val

def cmp (F : SimplicialSSet) : SSetHom (bkHocolim F) (truncatedCoeq F) where
  toFun s := Quot.mk _ ((aug F).comp 0 |>.toFun (bkSection F s))
  natural := by
    intro m n a s
    change Quot.mk (CoeqRel F m) ((aug F).comp 0 |>.toFun (bkSection F ((bkHocolim F).map a s))) =
      Quot.mk _ ((F.level 0).map a ((aug F).comp 0 |>.toFun (bkSection F s)))
    have he := ((aug F).comp 0).natural a (bkSection F s)
    rw [← he]
    have lift : ∀ x y, CoeqRel (bkReplacement F) m x y →
        Quot.mk (CoeqRel F m) ((aug F).comp 0 |>.toFun x) =
          Quot.mk _ ((aug F).comp 0 |>.toFun y) := by
      intro x y h
      cases h with
      | step t =>
        rw [(aug F).comm delta0, (aug F).comm delta1]
        exact Quot.sound (CoeqRel.step _)
    exact congrArg (Quot.lift _ lift) ((ofBK F).natural a s)

def exampleF : SimplicialSSet where
  level p := ⟨fun _ => SimplexHom p 1, fun _ x => x, fun _ _ => rfl, fun _ _ _ => rfl⟩
  face a := ⟨fun x => x.comp a, fun _ _ => rfl⟩
  face_id _ _ _ := rfl
  face_comp _ _ _ _ := rfl

def constantNerve (n k : Nat) : NerveSimplex k :=
  ⟨fun _ => n, fun _ => SimplexHom.id n, fun _ => rfl, fun _ _ => rfl⟩

end OMA.P_mo_332759

open OMA.P_mo_332759

theorem OMA.solution : type_of% @OMA.S_mo_332759.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C X Y
    refine ⟨toFork, ofFork, fun _ => rfl, ?_, ?_⟩
    · intro c
      cases c with
      | mk leg compat =>
        unfold ofFork toFork
        congr
        funext n
        exact compat (vertex (first n))
    · intro f
      cases f with
      | mk leg0 coeq =>
        unfold ofFork toFork
        congr
        change C.comp leg0 (X.map (vertex (first 0))) = leg0
        rw [show vertex (first 0) = SimplexHom.id 0 from vertex_zero (SimplexHom.id 0),
          X.map_id, C.comp_id]
  · intro F
    refine ⟨toDiag F, ofDiag F, ?_, ?_⟩
    · intro k x
      exact F.face_id k k x
    · intro k q
      induction q using Quot.ind with
      | _ r => exact Quot.sound (CoendRel.step r.coord r.val (SimplexHom.id k))
  · intro F
    refine ⟨aug F, toBK F, ofBK F, cmp F, ?_, ?_, ?_⟩
    · intro k x
      cases x
      rfl
    · intro k q
      induction q using Quot.ind with
      | _ s => exact (anchor_eq F s).symm
    · intro k s
      have h : ∀ x y, CoeqRel (bkReplacement F) k x y →
          Quot.mk (CoeqRel F k) ((aug F).comp 0 |>.toFun x) =
            Quot.mk _ ((aug F).comp 0 |>.toFun y) := by
        intro x y h
        cases h with
        | step t =>
          rw [(aug F).comm delta0, (aug F).comm delta1]
          exact Quot.sound (CoeqRel.step _)
      exact congrArg (Quot.lift _ h) (anchor_eq F s).symm
  · refine ⟨exampleF, ?_, ?_, ?_⟩
    · have h (x : SimplexHom 0 1) : Quot.mk (CoeqRel exampleF 1) x = Quot.mk _ delta1 := by
        have hx := (x.toFun (first 0)).isLt
        by_cases h0 : (x.toFun (first 0)).val = 0
        · have he : x.toFun (first 0) = delta1.toFun (first 0) := Fin.ext h0
          rw [← vertex_zero x, he]
          rfl
        · have he : x.toFun (first 0) = delta0.toFun (first 0) := Fin.ext (by
            change (x.toFun (first 0)).val = 1
            omega)
          rw [← vertex_zero x, he]
          exact Quot.sound (CoeqRel.step (G := exampleF) (k := 1) (SimplexHom.id 1))
      intro x y
      induction x using Quot.ind with
      | _ a =>
        induction y using Quot.ind with
        | _ b => exact (h a).trans (h b).symm
    · refine ⟨(ofDiag exampleF).toFun (SimplexHom.id 1),
        (ofDiag exampleF).toFun (edge (first 1) (first 1) (Nat.le_refl _)),
        ?_⟩
      intro h
      have he := congrArg ((toDiag exampleF).toFun (n := 1)) h
      have hf := congrArg (fun a : SimplexHom 1 1 => (a.toFun (last 1)).val) he
      exact (by decide : ¬ (1 : Nat) = 0) hf
    · let x : BKSimplex exampleF 1 := ⟨constantNerve 0 1, delta1⟩
      let y : BKSimplex exampleF 1 := ⟨constantNerve 1 1, SimplexHom.id 1⟩
      refine ⟨(ofBK exampleF).toFun x, (ofBK exampleF).toFun y, ?_⟩
      intro h
      have he := congrArg ((toBK exampleF).toFun (n := 1)) h
      exact (by decide : ¬ (0 : Nat) = 1)
        (congrArg (fun s : BKSimplex exampleF 1 => s.nerve.obj (first 1)) he)
