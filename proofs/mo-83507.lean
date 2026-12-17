import OMAStatements.S_mo_83507
import Mathlib.Tactic

open OMA.S_mo_83507

namespace OMA.P_mo_83507

variable {E : CellularExtensionEnv} {X Y : E.Obj}

abbrev atStage (P : RelPolygraph E X) (n : Nat) : E.Hom (P.obj n) P.realize :=
  (E.seqColim P.obj P.inc).colimIn n

lemma onComp {A B C : E.Obj} (f : E.Hom A B) (g : E.Hom B C)
    (n : Nat) (x : (E.glob A).cell n) :
    (E.globHom (E.comp f g)).onCell n x =
      (E.globHom g).onCell n ((E.globHom f).onCell n x) := by
  rw [E.globHom_comp]
  rfl

lemma step (P : RelPolygraph E X) (n : Nat) :
    E.comp (P.inc n) (atStage P (n+1)) = atStage P n :=
  (E.seqColim P.obj P.inc).colimComm n

lemma extLim (P : RelPolygraph E X) (u v : E.Hom P.realize Y)
    (h : ∀ n, E.comp (atStage P n) u = E.comp (atStage P n) v) : u = v := by
  let C := E.seqColim P.obj P.inc
  have hc n : E.comp (P.inc n) (E.comp (atStage P (n+1)) v) =
      E.comp (atStage P n) v := by rw [← E.comp_assoc, step]
  exact (C.desc_uniq Y _ hc u h).trans (C.desc_uniq Y _ hc v (fun _ => rfl)).symm

lemma stageReal {P Q : RelPolygraph E X} (a : RelPolyHom P Q) (n : Nat) :
    E.comp (atStage P n) a.realizeHom = E.comp (a.stageHom n) (atStage Q n) :=
  (E.seqColim P.obj P.inc).desc_comp _ _ _ n

def Labels (n : Nat) (A : E.Obj) (p : E.Hom A Y) :=
  Σ u : (E.glob A).cell n, Σ v : (E.glob A).cell n,
    {y : (E.glob Y).cell (n+1) // Parallel (E.glob A) u v ∧
      (E.glob Y).src y = (E.globHom p).onCell n u ∧
      (E.glob Y).tgt y = (E.globHom p).onCell n v}

lemma labelEq {n : Nat} {A : E.Obj} {p : E.Hom A Y} (a b : Labels n A p)
    (hu : a.1 = b.1) (hv : a.2.1 = b.2.1) (hy : a.2.2.val = b.2.2.val) :
    a = b := by
  rcases a with ⟨u,v,y,ha⟩
  rcases b with ⟨u',v',y',hb⟩
  dsimp at hu hv hy
  subst u' v' y'
  rfl

variable (f : E.Hom X Y)

def base (_ : E.Hom X Y) := E.ext0Data X ((E.glob Y).cell 0)

def stages (f : E.Hom X Y) : (n : Nat) → Σ A : E.Obj, E.Hom A Y
  | 0 => ⟨_, (base f).extend Y f id⟩
  | n+1 =>
    let q := stages f n
    let d := E.extSuccData q.1 n (Labels n q.1 q.2)
      (fun a => a.1) (fun a => a.2.1) (fun a => a.2.2.property.1)
    ⟨_, d.extend Y q.2 (fun a => a.2.2.val)
      (fun a => a.2.2.property.2.1) (fun a => a.2.2.property.2.2)⟩

abbrev poly : RelPolygraph E X where
  gen0 := (E.glob Y).cell 0
  obj n := (stages f n).1
  inc n := E.extSuccInc _ n (Labels n _ (stages f n).2) _ _ _
  gen n := Labels n _ (stages f n).2
  srcGen _ a := a.1
  tgtGen _ a := a.2.1
  parGen _ a := a.2.2.property.1
  ext0 := base f
  extSucc n := E.extSuccData _ n _ _ _ _

lemma stageInc (n : Nat) :
    E.comp ((poly f).inc n) (stages f (n+1)).2 = (stages f n).2 :=
  ((poly f).extSucc n).extend_inc _ _ _ _ _

abbrev res : RelPolyFactorization f where
  poly := poly f
  proj := (E.seqColim (poly f).obj (poly f).inc).desc Y
    (fun n => (stages f n).2) (stageInc f)
  factors := by
    let P := poly f
    let C := E.seqColim P.obj P.inc
    let p : E.Hom P.realize Y := C.desc Y (fun n => (stages f n).2) (stageInc f)
    exact (E.comp_assoc P.ext0.incl (atStage P 0) p).trans
      ((congrArg (E.comp P.ext0.incl) (C.desc_comp Y _ (stageInc f) 0)).trans
        ((base f).extend_incl _ _ _))

lemma resStage (n : Nat) : E.comp (atStage (poly f) n) (res f).proj = (stages f n).2 :=
  (E.seqColim (poly f).obj (poly f).inc).desc_comp _ _ _ n

lemma genZero (y : (E.glob Y).cell 0) :
    (E.globHom (stages f 0).2).onCell 0 ((poly f).ext0.genMap y) = y :=
  (base f).extend_gen _ _ _ _

lemma genSucc (n : Nat) (a : (poly f).gen n) :
    (E.globHom (stages f (n+1)).2).onCell (n+1) ((poly f).extSucc n |>.genMap a) =
      a.2.2.val :=
  ((poly f).extSucc n).extend_gen _ _ _ _ _ _

lemma fib : IsTrivialFibration (E.globHom (res f).proj) := by
  let P := poly f
  let C := E.seqColim P.obj P.inc
  have sur := E.colim_cell_surj P.obj P.inc P.gen P.srcGen P.tgtGen P.parGen P.extSucc
  have inj := E.colim_cell_inj P.obj P.inc P.gen P.srcGen P.tgtGen P.parGen P.extSucc
  constructor
  · intro y
    refine ⟨(E.globHom (atStage P 0)).onCell 0 (P.ext0.genMap y), ?_⟩
    rw [← onComp, resStage, genZero]
  · intro n u v hp y hs ht
    obtain ⟨a, ha⟩ := sur n n (Nat.le_refl _) u
    obtain ⟨b, hb⟩ := sur n n (Nat.le_refl _) v
    change (E.globHom (atStage P n)).onCell n a = u at ha
    change (E.globHom (atStage P n)).onCell n b = v at hb
    subst u v
    have par : Parallel (E.glob (P.obj n)) a b := by
      cases n with
      | zero => trivial
      | succ n =>
        change _ ∧ _ at hp ⊢
        rw [(E.globHom (atStage P (n+1))).map_src,
          (E.globHom (atStage P (n+1))).map_src,
          (E.globHom (atStage P (n+1))).map_tgt,
          (E.globHom (atStage P (n+1))).map_tgt] at hp
        exact ⟨inj n (n+1) (Nat.le_succ _) _ _ hp.1,
          inj n (n+1) (Nat.le_succ _) _ _ hp.2⟩
    rw [← onComp, resStage] at hs ht
    let l : P.gen n := ⟨a,b,y,par,hs,ht⟩
    let d := P.extSucc n
    refine ⟨(E.globHom (atStage P (n+1))).onCell (n+1) (d.genMap l), ?_, ?_, ?_⟩
    · rw [(E.globHom (atStage P (n+1))).map_src, d.genMap_src, ← onComp, step]
    · rw [(E.globHom (atStage P (n+1))).map_tgt, d.genMap_tgt, ← onComp, step]
    · rw [← onComp, resStage, genSucc]

variable {f} (F : RelPolyFactorization f)

def projStage (n : Nat) := E.comp (atStage F.poly n) F.proj

lemma projInc (n : Nat) : E.comp (F.poly.inc n) (projStage F (n+1)) = projStage F n := by
  unfold projStage
  rw [← E.comp_assoc, step]

def StageHom (n : Nat) :=
  {h : E.Hom (F.poly.obj n) ((poly f).obj n) //
    E.comp h (stages f n).2 = projStage F n}

def zeroMap (a : F.poly.gen0) :=
  (E.globHom (projStage F 0)).onCell 0 (F.poly.ext0.genMap a)

def zeroHom : StageHom F 0 := by
  let d := F.poly.ext0
  let h := d.extend _ (poly f).ext0.incl (fun a => (poly f).ext0.genMap (zeroMap F a))
  refine ⟨h, d.extend_uniq _ f (zeroMap F) _ ?_ ?_ |>.trans ?_⟩
  · rw [← E.comp_assoc, d.extend_incl]
    exact (base f).extend_incl _ _ _
  · intro a
    rw [onComp, d.extend_gen, genZero]
  · symm
    apply d.extend_uniq
    · exact (E.comp_assoc d.incl (atStage F.poly 0) F.proj).symm.trans F.factors
    · intro a
      rfl

def nextMap (n : Nat) (h : StageHom F n) (a : F.poly.gen n) : (poly f).gen n := by
  let x := (F.poly.extSucc n).genMap a
  let q := E.globHom h.val
  let p := E.globHom (projStage F (n+1))
  refine ⟨q.onCell n (F.poly.srcGen n a), q.onCell n (F.poly.tgtGen n a),
    p.onCell (n+1) x, ?_, ?_, ?_⟩
  · have par := F.poly.parGen n a
    cases n with
    | zero => trivial
    | succ n =>
      change _ ∧ _ at par ⊢
      rw [q.map_src, q.map_src, q.map_tgt, q.map_tgt, par.1, par.2]
      exact ⟨rfl,rfl⟩
  · rw [p.map_src, (F.poly.extSucc n).genMap_src, ← onComp, projInc,
      ← onComp, h.property]
  · rw [p.map_tgt, (F.poly.extSucc n).genMap_tgt, ← onComp, projInc,
      ← onComp, h.property]

def nextHom (n : Nat) (h : StageHom F n) : StageHom F (n+1) := by
  let d := F.poly.extSucc n
  let Q := poly f
  let g := fun a => (Q.extSucc n).genMap (nextMap F n h a)
  have hs a : (E.glob (Q.obj (n+1))).src (g a) =
      (E.globHom (E.comp h.val (Q.inc n))).onCell n (F.poly.srcGen n a) := by
    rw [(Q.extSucc n).genMap_src, onComp]
    rfl
  have ht a : (E.glob (Q.obj (n+1))).tgt (g a) =
      (E.globHom (E.comp h.val (Q.inc n))).onCell n (F.poly.tgtGen n a) := by
    rw [(Q.extSucc n).genMap_tgt, onComp]
    rfl
  let u := d.extend _ (E.comp h.val (Q.inc n)) g hs ht
  let y := fun a => (nextMap F n h a).2.2.val
  have hys a : (E.glob Y).src (y a) = (E.globHom (projStage F n)).onCell n (F.poly.srcGen n a) := by
    rw [← h.property, onComp]
    exact (nextMap F n h a).2.2.property.2.1
  have hyt a : (E.glob Y).tgt (y a) = (E.globHom (projStage F n)).onCell n (F.poly.tgtGen n a) := by
    rw [← h.property, onComp]
    exact (nextMap F n h a).2.2.property.2.2
  refine ⟨u, (d.extend_uniq _ (projStage F n) y hys hyt _ ?_ ?_).trans ?_⟩
  · rw [← E.comp_assoc, d.extend_inc, E.comp_assoc, stageInc, h.property]
  · intro a
    rw [onComp, d.extend_gen, genSucc]
  · symm
    exact d.extend_uniq _ _ _ _ _ _ (projInc F n) (fun _ => rfl)

def lifts : (n : Nat) → StageHom F n
  | 0 => zeroHom F
  | n+1 => nextHom F n (lifts n)

def liftHom : RelPolyHom F.poly (poly f) where
  mapGen0 := zeroMap F
  mapGen n := nextMap F n (lifts F n)
  stageHom n := (lifts F n).val
  stage0_incl := F.poly.ext0.extend_incl _ _ _
  stage0_gen := F.poly.ext0.extend_gen _ _ _
  stage_comm n := (F.poly.extSucc n).extend_inc _ _ _ _ _
  stage_src _ _ := rfl
  stage_tgt _ _ := rfl
  stage_gen n := (F.poly.extSucc n).extend_gen _ _ _ _ _

lemma lift_ok : E.comp (liftHom F).realizeHom (res f).proj = F.proj := by
  apply extLim
  intro n
  rw [← E.comp_assoc, stageReal, E.comp_assoc, resStage]
  exact (lifts F n).property

lemma lift_unique (b : RelPolyHom F.poly (poly f))
    (hb : E.comp b.realizeHom (res f).proj = F.proj) : b = liftHom F := by
  let a := liftHom F
  have hproj n : E.comp (b.stageHom n) (stages f n).2 = projStage F n := by
    rw [← resStage, ← E.comp_assoc, ← stageReal, E.comp_assoc, hb]
    rfl
  have hzero (z : F.poly.gen0) : b.mapGen0 z = a.mapGen0 z := by
    change _ = zeroMap F z
    rw [← genZero f (b.mapGen0 z), ← b.stage0_gen, ← onComp, hproj]
    rfl
  have hgen (n : Nat) (h : b.stageHom n = a.stageHom n) (z : F.poly.gen n) :
      b.mapGen n z = a.mapGen n z := by
    apply labelEq
    · exact (b.stage_src n z).trans (h ▸ (a.stage_src n z).symm)
    · exact (b.stage_tgt n z).trans (h ▸ (a.stage_tgt n z).symm)
    · change _ = (nextMap F n (lifts F n) z).2.2.val
      rw [← genSucc f n (b.mapGen n z), ← b.stage_gen, ← onComp, hproj]
      rfl
  have hstage (n : Nat) : b.stageHom n = a.stageHom n := by
    induction n with
    | zero =>
      apply F.poly.ext0.extend_uniq
      · exact b.stage0_incl
      · intro z
        rw [b.stage0_gen, hzero] <;> rfl
    | succ n ih =>
      apply (F.poly.extSucc n).extend_uniq
      · rw [b.stage_comm, ih] <;> rfl
      · intro z
        rw [b.stage_gen, hgen n ih] <;> rfl
  have h₀ := funext hzero
  have h₁ := funext (fun n => funext (hgen n (hstage n)))
  have h₂ := funext hstage
  cases b
  dsimp at h₀ h₁ h₂
  cases h₀
  cases h₁
  cases h₂
  rfl

abbrev post {Y' : E.Obj} {f' : E.Hom X Y'} (g : E.Hom Y Y')
    (hg : E.comp f g = f') : RelPolyFactorization f' where
  poly := F.poly
  proj := E.comp F.proj g
  factors := by rw [← E.comp_assoc, F.factors, hg]

lemma realId (P : RelPolygraph E X) : (relPolyId P).realizeHom = E.id P.realize := by
  apply extLim
  intro n
  rw [stageReal, E.comp_id]
  exact E.id_comp _

lemma realComp {P Q R : RelPolygraph E X} (a : RelPolyHom P Q) (b : RelPolyHom Q R) :
    (relPolyComp a b).realizeHom = E.comp a.realizeHom b.realizeHom := by
  apply extLim
  intro n
  rw [stageReal, ← E.comp_assoc, stageReal, E.comp_assoc, stageReal, ← E.comp_assoc]
  rfl

def oneGlob : GlobSet where
  cell _ := Unit
  src _ := ()
  tgt _ := ()
  src_src _ := rfl
  tgt_src _ := rfl

instance (n : Nat) : Subsingleton (oneGlob.cell n) := inferInstanceAs (Subsingleton Unit)

def oneEnv : CellularExtensionEnv where
  Obj := ULift.{1} Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp := by intros; apply Subsingleton.elim
  comp_id := by intros; apply Subsingleton.elim
  comp_assoc := by intros; rfl
  glob _ := oneGlob
  globHom _ := globId oneGlob
  globHom_id _ := rfl
  globHom_comp _ _ := rfl
  ext0Obj X _ := X
  ext0Data _ _ := {
    incl := ()
    genMap := fun _ => ()
    extend := fun _ _ _ => ()
    extend_incl := by intros; apply Subsingleton.elim
    extend_gen := by intros; apply Subsingleton.elim
    extend_uniq := by intros; apply Subsingleton.elim }
  extSuccObj X _ _ _ _ _ := X
  extSuccInc _ _ _ _ _ _ := ()
  extSuccData _ _ _ _ _ _ := {
    genMap := fun _ => ()
    genMap_src := by intros; apply Subsingleton.elim
    genMap_tgt := by intros; apply Subsingleton.elim
    extend := fun _ _ _ _ _ => ()
    extend_inc := by intros; apply Subsingleton.elim
    extend_gen := by intros; apply Subsingleton.elim
    extend_uniq := by intros; apply Subsingleton.elim }
  seqColim Z _ := {
    colimObj := Z 0
    colimIn := fun _ => ()
    colimComm := by intros; rfl
    desc := fun _ _ _ => ()
    desc_comp := by intros; apply Subsingleton.elim
    desc_uniq := by intros; apply Subsingleton.elim }
  colim_cell_surj := by intros; exact ⟨(), Subsingleton.elim _ _⟩
  colim_cell_inj := by intros; apply Subsingleton.elim

end OMA.P_mo_83507

open OMA.P_mo_83507

theorem OMA.solution : type_of% @OMA.S_mo_83507.main := by
  refine ⟨?_, ⟨oneEnv, ⟨()⟩, fun _ => ⟨()⟩⟩⟩
  intro E X
  refine ⟨fun f => res f, fun f => fib f, fun f F => ⟨liftHom F, lift_ok F, lift_unique F⟩, ?_⟩
  refine ⟨fun {_ _ f _} g hg => liftHom (post (res f) g hg), ?_, ?_, ?_⟩
  · intros
    apply lift_ok
  · intro Y f
    symm
    refine lift_unique (post (res f) (E.id Y) (E.comp_id f)) _ ?_
    change E.comp (relPolyId (poly f)).realizeHom (res f).proj = E.comp (res f).proj (E.id Y)
    rw [realId, E.id_comp, E.comp_id]
  · intro Y₁ Y₂ Y₃ f₁ f₂ f₃ g₁ g₂ h₁ h₂
    symm
    have hc : E.comp f₁ (E.comp g₁ g₂) = f₃ := by rw [← E.comp_assoc, h₁, h₂]
    let F₁ := post (res f₁) g₁ h₁
    let F₂ := post (res f₂) g₂ h₂
    refine lift_unique (post (res f₁) (E.comp g₁ g₂) hc)
      (relPolyComp (liftHom F₁) (liftHom F₂)) ?_
    change E.comp (relPolyComp (liftHom F₁) (liftHom F₂)).realizeHom (res f₃).proj =
      E.comp (res f₁).proj (E.comp g₁ g₂)
    rw [realComp]
    calc
      E.comp (E.comp (liftHom F₁).realizeHom (liftHom F₂).realizeHom) (res f₃).proj =
          E.comp (liftHom F₁).realizeHom F₂.proj := by rw [E.comp_assoc, lift_ok F₂]
      _ = E.comp F₁.proj g₂ := by
        change E.comp (liftHom F₁).realizeHom (E.comp (res f₂).proj g₂) = _
        rw [← E.comp_assoc, lift_ok F₁]
      _ = _ := E.comp_assoc _ _ _
