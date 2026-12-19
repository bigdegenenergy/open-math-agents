import OMAStatements.S_mo_160482
import Mathlib

namespace OMA.S_mo_160482

open F

def synAct (a : F) : Frame → F
  | Frame.n => neg a
  | Frame.b => box a
  | Frame.u x => univ x a
  | Frame.left q => arr a q
  | Frame.right q => arr q a

def synRun : List Frame → F → F
  | [], a => a
  | f :: fs, a => synRun fs (synAct a f)

def ctxSetoid (s4 : Bool) : Setoid F where
  r := fun p q =>
    ∀ fs : List Frame, Der s4 (synRun fs p) ↔ Der s4 (synRun fs q)
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro p fs
      exact Iff.rfl
    · intro p q h fs
      exact (h fs).symm
    · intro p q z hpq hqz fs
      exact (hpq fs).trans (hqz fs)

abbrev Canon (s4 : Bool) := Quotient (ctxSetoid s4)

lemma ctx_neg (s4 : Bool) {p q : F}
    (h : (ctxSetoid s4).r p q) :
    (ctxSetoid s4).r (neg p) (neg q) := by
  intro fs
  exact h (Frame.n :: fs)

lemma ctx_box (s4 : Bool) {p q : F}
    (h : (ctxSetoid s4).r p q) :
    (ctxSetoid s4).r (box p) (box q) := by
  intro fs
  exact h (Frame.b :: fs)

lemma ctx_univ (s4 : Bool) (x : Nat) {p q : F}
    (h : (ctxSetoid s4).r p q) :
    (ctxSetoid s4).r (univ x p) (univ x q) := by
  intro fs
  exact h (Frame.u x :: fs)

lemma ctx_arr_left (s4 : Bool) {p q : F}
    (h : (ctxSetoid s4).r p q) (z : F) :
    (ctxSetoid s4).r (arr p z) (arr q z) := by
  intro fs
  exact h (Frame.left z :: fs)

lemma ctx_arr_right (s4 : Bool) {p q : F}
    (h : (ctxSetoid s4).r p q) (z : F) :
    (ctxSetoid s4).r (arr z p) (arr z q) := by
  intro fs
  exact h (Frame.right z :: fs)

lemma ctx_arr (s4 : Bool) {p p' q q' : F}
    (hp : (ctxSetoid s4).r p p')
    (hq : (ctxSetoid s4).r q q') :
    (ctxSetoid s4).r (arr p q) (arr p' q') := by
  have h1 : (ctxSetoid s4).r (arr p q) (arr p' q) :=
    ctx_arr_left s4 hp q
  have h2 : (ctxSetoid s4).r (arr p' q) (arr p' q') :=
    ctx_arr_right s4 hq p'
  intro fs
  exact (h1 fs).trans (h2 fs)

def qNeg (s4 : Bool) : Canon s4 → Canon s4 :=
  Quotient.lift
    (fun p => Quotient.mk (ctxSetoid s4) (neg p))
    (by
      intro p q h
      exact Quotient.sound (ctx_neg s4 h))

def qBox (s4 : Bool) : Canon s4 → Canon s4 :=
  Quotient.lift
    (fun p => Quotient.mk (ctxSetoid s4) (box p))
    (by
      intro p q h
      exact Quotient.sound (ctx_box s4 h))

def qUniv (s4 : Bool) (x : Nat) : Canon s4 → Canon s4 :=
  Quotient.lift
    (fun p => Quotient.mk (ctxSetoid s4) (univ x p))
    (by
      intro p q h
      exact Quotient.sound (ctx_univ s4 x h))

def qArr (s4 : Bool) : Canon s4 → Canon s4 → Canon s4 :=
  fun a b =>
    Quotient.lift
      (fun p : F =>
        Quotient.lift
          (fun q : F => Quotient.mk (ctxSetoid s4) (arr p q))
          (by
            intro q q' hqq'
            exact Quotient.sound (ctx_arr_right s4 hqq' p)))
      (by
        intro p p' hpp'
        funext b
        refine Quotient.inductionOn b ?_
        intro q
        exact Quotient.sound (ctx_arr_left s4 hpp' q))
      a b

def canonModel (s4 : Bool) : MatrixModel where
  A := Canon s4
  pred := fun k l => Quotient.mk (ctxSetoid s4) (atom k l)
  N := qNeg s4
  I := qArr s4
  B := qBox s4
  U := fun x => qUniv s4 x
  D := Quotient.lift
    (fun p : F => Der s4 p)
    (by
      intro p q h
      exact propext (h []))

lemma canon_val (s4 : Bool) (p : F) :
    val (canonModel s4) p = Quotient.mk (ctxSetoid s4) p := by
  induction p with
  | atom k l => rfl
  | neg p ih =>
      change qNeg s4 (val (canonModel s4) p) =
        Quotient.mk (ctxSetoid s4) (neg p)
      rw [ih]
      rfl
  | arr p q ihp ihq =>
      change qArr s4 (val (canonModel s4) p) (val (canonModel s4) q) =
        Quotient.mk (ctxSetoid s4) (arr p q)
      rw [ihp, ihq]
      rfl
  | box p ih =>
      change qBox s4 (val (canonModel s4) p) =
        Quotient.mk (ctxSetoid s4) (box p)
      rw [ih]
      rfl
  | univ x p ih =>
      change qUniv s4 x (val (canonModel s4) p) =
        Quotient.mk (ctxSetoid s4) (univ x p)
      rw [ih]
      rfl

lemma canon_D_mk (s4 : Bool) (p : F) :
    (canonModel s4).D (Quotient.mk (ctxSetoid s4) p) = Der s4 p :=
  rfl

lemma canon_admissible (s4 : Bool) :
    admissible s4 (canonModel s4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [canon_val s4 p, canon_D_mk s4 p]
    exact Der.ax hp
  · intro a b hab ha
    revert hab ha
    refine Quotient.inductionOn a ?_
    intro p
    refine Quotient.inductionOn b ?_
    intro q
    intro hab ha
    change Der s4 (arr p q) at hab
    change Der s4 p at ha
    change Der s4 q
    exact Der.mp hab ha
  · intro a ha
    revert ha
    refine Quotient.inductionOn a ?_
    intro p
    intro hp
    change Der s4 p at hp
    change Der s4 (box p)
    exact Der.nec hp
  · intro x a ha
    revert ha
    refine Quotient.inductionOn a ?_
    intro p
    intro hp
    change Der s4 p at hp
    change Der s4 (univ x p)
    exact Der.gen x hp

lemma canon_run (s4 : Bool) (fs : List Frame) (p : F) :
    run (canonModel s4) fs (Quotient.mk (ctxSetoid s4) p) =
      Quotient.mk (ctxSetoid s4) (synRun fs p) := by
  induction fs generalizing p with
  | nil => rfl
  | cons f fs ih =>
      change run (canonModel s4) fs
          (act (canonModel s4) (Quotient.mk (ctxSetoid s4) p) f)
        = Quotient.mk (ctxSetoid s4) (synRun fs (synAct p f))
      have hf :
          act (canonModel s4) (Quotient.mk (ctxSetoid s4) p) f =
            Quotient.mk (ctxSetoid s4) (synAct p f) := by
        cases f with
        | n => rfl
        | b => rfl
        | u x => rfl
        | left z =>
            change qArr s4 (Quotient.mk (ctxSetoid s4) p)
                (val (canonModel s4) z) =
              Quotient.mk (ctxSetoid s4) (arr p z)
            rw [canon_val s4 z]
            rfl
        | right z =>
            change qArr s4 (val (canonModel s4) z)
                (Quotient.mk (ctxSetoid s4) p) =
              Quotient.mk (ctxSetoid s4) (arr z p)
            rw [canon_val s4 z]
            rfl
      rw [hf]
      exact ih (synAct p f)

lemma canon_reduced (s4 : Bool) :
    reduced (canonModel s4) := by
  intro a b h
  revert h
  refine Quotient.inductionOn a ?_
  intro p
  refine Quotient.inductionOn b ?_
  intro q
  intro h
  apply Quotient.sound
  intro fs
  have hfs := h fs
  rw [canon_run s4 fs p, canon_run s4 fs q] at hfs
  change Der s4 (synRun fs p) ↔ Der s4 (synRun fs q) at hfs
  exact hfs

lemma sound_der (s4 : Bool) {p : F} (h : Der s4 p) :
    ∀ M : MatrixModel, admissible s4 M → M.D (val M p) := by
  induction h with
  | ax hp =>
      intro M hM
      exact hM.1 _ hp
  | mp hpq hp ihpq ihp =>
      intro M hM
      exact hM.2.1 _ _ (ihpq M hM) (ihp M hM)
  | nec hp ihp =>
      intro M hM
      exact hM.2.2.1 _ (ihp M hM)
  | gen x hp ihp =>
      intro M hM
      exact hM.2.2.2 x _ (ihp M hM)

end OMA.S_mo_160482

theorem OMA.solution : type_of% @OMA.S_mo_160482.main := by
  intro s4 p
  constructor
  · intro hd M hM hred
    exact OMA.S_mo_160482.sound_der s4 hd M hM
  · intro hsem
    have hD := hsem (OMA.S_mo_160482.canonModel s4)
      (OMA.S_mo_160482.canon_admissible s4)
      (OMA.S_mo_160482.canon_reduced s4)
    rw [OMA.S_mo_160482.canon_val s4 p,
      OMA.S_mo_160482.canon_D_mk s4 p] at hD
    exact hD
