import OMAStatements.S_mo_489994
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Logic.Relation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_489994

namespace OMA.P_mo_489994

def acg {A : Type} (aA : AbGroup A) : AddCommGroup A :=
  { add := aA.add, zero := aA.zero, neg := aA.neg,
    add_assoc := aA.add_assoc, zero_add := aA.zero_add, add_zero := aA.add_zero,
    neg_add_cancel := aA.neg_add_cancel, add_comm := aA.add_comm,
    nsmul := @nsmulRec A ⟨aA.zero⟩ ⟨aA.add⟩,
    zsmul := @zsmulRec A ⟨aA.zero⟩ ⟨aA.add⟩ ⟨aA.neg⟩ (@nsmulRec A ⟨aA.zero⟩ ⟨aA.add⟩),
    nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl,
    zsmul_zero' := fun _ => rfl, zsmul_succ' := fun _ _ => rfl, zsmul_neg' := fun _ _ => rfl }

theorem ab_add {A : Type} (aA : AbGroup A) (a b : A) :
    aA.add a b = (letI := acg aA; a + b) := rfl
theorem ab_neg {A : Type} (aA : AbGroup A) (a : A) :
    aA.neg a = (letI := acg aA; -a) := rfl
theorem ab_zero {A : Type} (aA : AbGroup A) :
    aA.zero = (letI := acg aA; (0 : A)) := rfl

section Gen
variable {G : Type} {gG : GroupData G}

theorem act_zero {A : Type} {aA : AbGroup A} (m : GMod gG aA) (g : G) :
    m.act g aA.zero = aA.zero := by
  letI := acg aA
  exact (AddMonoidHom.mk' (m.act g) (m.act_add g)).map_zero

theorem act_neg {A : Type} {aA : AbGroup A} (m : GMod gG aA) (g : G) (a : A) :
    m.act g (aA.neg a) = aA.neg (m.act g a) := by
  letI := acg aA
  exact (AddMonoidHom.mk' (m.act g) (m.act_add g)).map_neg a

variable {A B D : Type} {aA : AbGroup A} {aB : AbGroup B} {aD : AbGroup D}
  {mA : GMod gG aA} {mB : GMod gG aB} {mD : GMod gG aD}

theorem gh_zero (f : GHom mA mB) : f.toFun aA.zero = aB.zero := by
  letI := acg aA; letI := acg aB
  exact (AddMonoidHom.mk' f.toFun f.map_add).map_zero

theorem gh_neg (f : GHom mA mB) (x : A) : f.toFun (aA.neg x) = aB.neg (f.toFun x) := by
  letI := acg aA; letI := acg aB
  exact (AddMonoidHom.mk' f.toFun f.map_add).map_neg x

theorem gh_ext {f g : GHom mA mB} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

def ghZero (mA : GMod gG aA) (mB : GMod gG aB) : GHom mA mB where
  toFun _ := aB.zero
  map_add _ _ := (aB.zero_add aB.zero).symm
  map_act g _ := (act_zero mB g).symm

def ghComp (f : GHom mB mD) (g : GHom mA mB) : GHom mA mD where
  toFun x := f.toFun (g.toFun x)
  map_add x y := by rw [g.map_add, f.map_add]
  map_act h x := by rw [g.map_act, f.map_act]

def ghAdd (f g : GHom mA mB) : GHom mA mB where
  toFun x := aB.add (f.toFun x) (g.toFun x)
  map_add x y := by
    rw [f.map_add, g.map_add]; letI := acg aB; simp only [ab_add]; abel
  map_act h x := by rw [f.map_act, g.map_act, mB.act_add]

def ghNeg (f : GHom mA mB) : GHom mA mB where
  toFun x := aB.neg (f.toFun x)
  map_add x y := by
    rw [f.map_add]; letI := acg aB; simp only [ab_add, ab_neg]; abel
  map_act h x := by rw [f.map_act, act_neg]

theorem ghZero_apply (x : A) : (ghZero mA mB).toFun x = aB.zero := rfl
theorem ghComp_apply (f : GHom mB mD) (g : GHom mA mB) (x : A) :
    (ghComp f g).toFun x = f.toFun (g.toFun x) := rfl
theorem ghAdd_apply (f g : GHom mA mB) (x : A) :
    (ghAdd f g).toFun x = aB.add (f.toFun x) (g.toFun x) := rfl
theorem ghNeg_apply (f : GHom mA mB) (x : A) :
    (ghNeg f).toFun x = aB.neg (f.toFun x) := rfl

end Gen

section Coh
variable {G : Type} {gG : GroupData G} {A : Type} {aA : AbGroup A}

theorem cr_zero {C : GChainComplex gG} {mA : GMod gG aA}
    {f1 f2 : {f : GHom (C.mod 0) mA // isCocycle C mA 0 f}} :
    cohomRel C mA 0 f1 f2 ↔ ∀ x, f1.1.toFun x = f2.1.toFun x := Iff.rfl

theorem cr_succ {C : GChainComplex gG} {mA : GMod gG aA} {m : Nat}
    {f1 f2 : {f : GHom (C.mod (m + 1)) mA // isCocycle C mA (m + 1) f}} :
    cohomRel C mA (m + 1) f1 f2 ↔ ∃ g : GHom (C.mod m) mA,
      ∀ x, aA.add (f1.1.toFun x) (aA.neg (f2.1.toFun x)) = g.toFun ((C.d m).toFun x) := Iff.rfl

theorem cr_refl {C : GChainComplex gG} {mA : GMod gG aA} {n : Nat}
    (f : {f : GHom (C.mod n) mA // isCocycle C mA n f}) : cohomRel C mA n f f := by
  cases n with
  | zero => exact cr_zero.mpr fun _ => rfl
  | succ m =>
    refine cr_succ.mpr ⟨ghZero _ _, fun x => ?_⟩
    rw [ghZero_apply]; letI := acg aA; simp only [ab_add, ab_neg, ab_zero]; abel

theorem cr_symm {C : GChainComplex gG} {mA : GMod gG aA} {n : Nat}
    {f1 f2 : {f : GHom (C.mod n) mA // isCocycle C mA n f}}
    (h : cohomRel C mA n f1 f2) : cohomRel C mA n f2 f1 := by
  cases n with
  | zero => exact cr_zero.mpr fun x => (cr_zero.mp h x).symm
  | succ m =>
    obtain ⟨g, hg⟩ := cr_succ.mp h
    refine cr_succ.mpr ⟨ghNeg g, fun x => ?_⟩
    rw [ghNeg_apply, ← hg x]; letI := acg aA; simp only [ab_add, ab_neg, ab_zero]; abel

theorem cr_trans {C : GChainComplex gG} {mA : GMod gG aA} {n : Nat}
    {f1 f2 f3 : {f : GHom (C.mod n) mA // isCocycle C mA n f}}
    (h : cohomRel C mA n f1 f2) (h' : cohomRel C mA n f2 f3) : cohomRel C mA n f1 f3 := by
  cases n with
  | zero => exact cr_zero.mpr fun x => (cr_zero.mp h x).trans (cr_zero.mp h' x)
  | succ m =>
    obtain ⟨g, hg⟩ := cr_succ.mp h
    obtain ⟨g', hg'⟩ := cr_succ.mp h'
    refine cr_succ.mpr ⟨ghAdd g g', fun x => ?_⟩
    rw [ghAdd_apply, ← hg x, ← hg' x]; letI := acg aA; simp only [ab_add, ab_neg, ab_zero]; abel

theorem mk_eq_iff {C : GChainComplex gG} {mA : GMod gG aA} {n : Nat}
    {f1 f2 : {f : GHom (C.mod n) mA // isCocycle C mA n f}} :
    Quot.mk (cohomRel C mA n) f1 = Quot.mk (cohomRel C mA n) f2 ↔ cohomRel C mA n f1 f2 := by
  constructor
  · intro h
    have e := Quot.eqvGen_exact h
    clear h
    induction e with
    | rel _ _ h => exact h
    | refl x => exact cr_refl x
    | symm _ _ _ ih => exact cr_symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact cr_trans ih1 ih2
  · exact Quot.sound

end Coh

/-! Part 1 -/
section P1
variable {G : Type} {gG : GroupData G} {A : Type} {aA : AbGroup A}

def emMap {C : GChainComplex gG} (mA : GMod gG aA) (n : Nat) (f : GHom (C.mod n) mA) (k : Nat) :
    GHom (C.mod k) ((emComplex mA n).mod k) where
  toFun x h := f.toFun (cast (congrArg C.obj h) x)
  map_add x y := funext fun h => by subst h; exact f.map_add x y
  map_act g x := funext fun h => by subst h; exact f.map_act g x

def toChain (C : GChainComplex gG) (mA : GMod gG aA) (n : Nat)
    (f : {f : GHom (C.mod n) mA // isCocycle C mA n f}) : GChainMap C (emComplex mA n) where
  f k := emMap mA n f.1 k
  comm k x := funext fun h => by subst h; exact (f.2 x).symm

def fromChain {C : GChainComplex gG} {mA : GMod gG aA} {n : Nat}
    (φ : GChainMap C (emComplex mA n)) : {f : GHom (C.mod n) mA // isCocycle C mA n f} :=
  ⟨{ toFun := fun x => (φ.f n).toFun x rfl
     map_add := fun x y => congrFun ((φ.f n).map_add x y) rfl
     map_act := fun g x => congrFun ((φ.f n).map_act g x) rfl },
   fun x => (congrFun (φ.comm n x) rfl).symm⟩

theorem from_to (C : GChainComplex gG) (mA : GMod gG aA) (n : Nat)
    (f : {f : GHom (C.mod n) mA // isCocycle C mA n f}) : fromChain (toChain C mA n f) = f :=
  Subtype.ext (gh_ext fun _ => rfl)

theorem chain_ext {C D : GChainComplex gG} {φ ψ : GChainMap C D}
    (h : ∀ k x, (φ.f k).toFun x = (ψ.f k).toFun x) : φ = ψ := by
  cases φ; cases ψ; congr; funext k; exact gh_ext (h k)

theorem to_from (C : GChainComplex gG) (mA : GMod gG aA) (n : Nat)
    (φ : GChainMap C (emComplex mA n)) : toChain C mA n (fromChain φ) = φ :=
  chain_ext fun k x => funext fun h => by subst h; rfl

def shiftMap {C : GChainComplex gG} {mA : GMod gG aA} {m : Nat} (g : GHom (C.mod m) mA)
    (k : Nat) : GHom (C.mod k) ((emComplex mA (m + 1)).mod (k + 1)) where
  toFun x h := g.toFun (cast (congrArg C.obj (Nat.add_right_cancel h)) x)
  map_add x y := funext fun h => by
    obtain rfl : k = m := Nat.add_right_cancel h
    exact g.map_add x y
  map_act g' x := funext fun h => by
    obtain rfl : k = m := Nat.add_right_cancel h
    exact g.map_act g' x

theorem rel_to (C : GChainComplex gG) (mA : GMod gG aA) (n : Nat)
    (f1 f2 : {f : GHom (C.mod n) mA // isCocycle C mA n f}) (h : cohomRel C mA n f1 f2) :
    GChainHomotopic (toChain C mA n f1) (toChain C mA n f2) := by
  cases n with
  | zero =>
    refine ⟨fun k => ghZero _ _, ?_, ?_⟩
    · intro x; funext hh
      show aA.add (f1.1.toFun x) (aA.neg (f2.1.toFun x)) = aA.zero
      rw [cr_zero.mp h x, aA.add_comm]; exact aA.neg_add_cancel _
    · intro k x; funext hh; exact absurd hh (Nat.succ_ne_zero k)
  | succ m =>
    obtain ⟨g, hg⟩ := cr_succ.mp h
    refine ⟨fun k => shiftMap g k, ?_, ?_⟩
    · intro x; funext hh; exact absurd hh.symm (Nat.succ_ne_zero m)
    · intro k x; funext hh
      obtain rfl : k = m := Nat.add_right_cancel hh
      show aA.add (f1.1.toFun x) (aA.neg (f2.1.toFun x)) =
        aA.add aA.zero (g.toFun ((C.d k).toFun x))
      rw [aA.zero_add]; exact hg x

theorem rel_from (C : GChainComplex gG) (mA : GMod gG aA) (n : Nat)
    (φ ψ : GChainMap C (emComplex mA n)) (h : GChainHomotopic φ ψ) :
    cohomRel C mA n (fromChain φ) (fromChain ψ) := by
  obtain ⟨hh, h0, hs⟩ := h
  cases n with
  | zero =>
    refine cr_zero.mpr fun x => ?_
    have e : aA.add ((φ.f 0).toFun x rfl) (aA.neg ((ψ.f 0).toFun x rfl)) = aA.zero :=
      congrFun (h0 x) rfl
    show (φ.f 0).toFun x rfl = (ψ.f 0).toFun x rfl
    letI := acg aA
    simp only [ab_add, ab_neg, ab_zero] at e
    calc (φ.f 0).toFun x rfl = ((φ.f 0).toFun x rfl + -((ψ.f 0).toFun x rfl)) + (ψ.f 0).toFun x rfl := by abel
      _ = 0 + (ψ.f 0).toFun x rfl := by rw [e]
      _ = (ψ.f 0).toFun x rfl := by abel
  | succ m =>
    refine cr_succ.mpr ⟨⟨fun x => (hh m).toFun x rfl, fun x y => congrFun ((hh m).map_add x y) rfl,
      fun g x => congrFun ((hh m).map_act g x) rfl⟩, fun x => ?_⟩
    have e : aA.add ((φ.f (m + 1)).toFun x rfl) (aA.neg ((ψ.f (m + 1)).toFun x rfl)) =
        aA.add aA.zero ((hh m).toFun ((C.d m).toFun x) rfl) := congrFun (hs m x) rfl
    show aA.add ((φ.f (m + 1)).toFun x rfl) (aA.neg ((ψ.f (m + 1)).toFun x rfl)) =
      (hh m).toFun ((C.d m).toFun x) rfl
    rw [e, aA.zero_add]

theorem part1 (C : GChainComplex gG) (mA : GMod gG aA) (n : Nat) :
    ∃ Φ : TwistedCohom C mA n → TwistedHomotopy C mA n,
        IsBijection Φ ∧
        ∀ (f : {f : GHom (C.mod n) mA // isCocycle C mA n f}),
          ∃ φ : GChainMap C (emComplex mA n),
            Φ (Quot.mk _ f) = Quot.mk _ φ ∧
            ∀ x, (φ.f n).toFun x rfl = f.1.toFun x := by
  let Φ : TwistedCohom C mA n → TwistedHomotopy C mA n :=
    Quot.lift (fun f => Quot.mk _ (toChain C mA n f)) (fun a b h => Quot.sound (rel_to C mA n a b h))
  let Ψ : TwistedHomotopy C mA n → TwistedCohom C mA n :=
    Quot.lift (fun φ => Quot.mk _ (fromChain φ)) (fun a b h => Quot.sound (rel_from C mA n a b h))
  have h1 : ∀ x, Ψ (Φ x) = x := by
    intro x
    induction x using Quot.ind with
    | mk f => exact congrArg (Quot.mk _) (from_to C mA n f)
  have h2 : ∀ y, Φ (Ψ y) = y := by
    intro y
    induction y using Quot.ind with
    | mk φ => exact congrArg (Quot.mk _) (to_from C mA n φ)
  refine ⟨Φ, ⟨fun x y hxy => ?_, fun y => ⟨Ψ y, h2 y⟩⟩, fun f => ⟨toChain C mA n f, rfl, fun x => rfl⟩⟩
  rw [← h1 x, ← h1 y, hxy]

end P1

/-! Part 2 -/
section P2
variable {G : Type} {gG : GroupData G} {A : Type} {aA : AbGroup A}

theorem inv_one' (gG : GroupData G) : gG.inv gG.one = gG.one := by
  have h := gG.inv_mul_cancel gG.one; rwa [gG.mul_one] at h

def secOf (mA : GMod gG aA) (c : {c : G → A // isCrossedHom mA c}) : SemidirectSection mA where
  toFun g := (c.1 g, g)
  is_section _ := rfl
  map_mul g1 g2 := Prod.ext (c.2 g1 g2) rfl

def chOf {mA : GMod gG aA} (s : SemidirectSection mA) : {c : G → A // isCrossedHom mA c} :=
  ⟨fun g => (s.toFun g).1, fun g1 g2 => by
    show (s.toFun (gG.mul g1 g2)).1 = aA.add (s.toFun g1).1 (mA.act g1 (s.toFun g2).1)
    have h := congrArg Prod.fst (s.map_mul g1 g2)
    rw [h]
    show aA.add (s.toFun g1).1 (mA.act (s.toFun g1).2 (s.toFun g2).1) = _
    rw [s.is_section]⟩

theorem sec_ext {mA : GMod gG aA} {s t : SemidirectSection mA} (h : s.toFun = t.toFun) : s = t := by
  cases s; cases t; cases h; rfl

theorem rel_sec (mA : GMod gG aA) (c1 c2 : {c : G → A // isCrossedHom mA c})
    (h : cohom1Rel mA c1 c2) : sectionConjRel mA (secOf mA c1) (secOf mA c2) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun g => ?_⟩
  show (c2.1 g, g) = semidirectMul mA (semidirectMul mA (a, gG.one) (c1.1 g, g))
    (semidirectInv mA (a, gG.one))
  simp only [semidirectMul, semidirectInv, inv_one', mA.act_one, gG.one_mul, gG.mul_one, act_neg]
  refine Prod.ext ?_ rfl
  have h' := ha g
  letI := acg aA
  simp only [ab_add, ab_neg] at h' ⊢
  calc c2.1 g = c1.1 g - (c1.1 g + -c2.1 g) := by abel
    _ = c1.1 g - (mA.act g a + -a) := by rw [h']
    _ = a + c1.1 g + -mA.act g a := by abel

theorem rel_ch (mA : GMod gG aA) (s1 s2 : SemidirectSection mA)
    (h : sectionConjRel mA s1 s2) : cohom1Rel mA (chOf s1) (chOf s2) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun g => ?_⟩
  have h2 := congrArg Prod.fst (ha g)
  simp only [semidirectMul, semidirectInv, inv_one', mA.act_one, gG.one_mul, gG.mul_one, act_neg,
    s1.is_section] at h2
  show aA.add (s1.toFun g).1 (aA.neg (s2.toFun g).1) = aA.add (mA.act g a) (aA.neg a)
  rw [h2]; letI := acg aA; simp only [ab_add, ab_neg]; abel

theorem part2 (mA : GMod gG aA) :
    ∃ Ψ : GroupH1 mA → SemidirectSectionClasses mA,
        IsBijection Ψ ∧
        ∀ (c : {c : G → A // isCrossedHom mA c}),
          ∃ s : SemidirectSection mA,
            Ψ (Quot.mk _ c) = Quot.mk _ s ∧
            ∀ g, s.toFun g = (c.1 g, g) := by
  let Φ : GroupH1 mA → SemidirectSectionClasses mA :=
    Quot.lift (fun c => Quot.mk _ (secOf mA c)) (fun a b h => Quot.sound (rel_sec mA a b h))
  let Ψ : SemidirectSectionClasses mA → GroupH1 mA :=
    Quot.lift (fun s => Quot.mk _ (chOf s)) (fun a b h => Quot.sound (rel_ch mA a b h))
  have h1 : ∀ x, Ψ (Φ x) = x := by
    intro x
    induction x using Quot.ind with
    | mk c => exact congrArg (Quot.mk _) (Subtype.ext rfl)
  have h2 : ∀ y, Φ (Ψ y) = y := by
    intro y
    induction y using Quot.ind with
    | mk s => exact congrArg (Quot.mk _) (sec_ext (funext fun g => Prod.ext rfl (s.is_section g).symm))
  refine ⟨Φ, ⟨fun x y hxy => ?_, fun y => ⟨Ψ y, h2 y⟩⟩, fun c => ⟨secOf mA c, rfl, fun g => rfl⟩⟩
  rw [← h1 x, ← h1 y, hxy]

end P2

/-! Part 3 -/
section P3
variable {G : Type} {gG : GroupData G}
  {A E B : Type} {aA : AbGroup A} {aE : AbGroup E} {aB : AbGroup B}
  {mA : GMod gG aA} {mE : GMod gG aE} {mB : GMod gG aB}

theorem q_iota (ses : ShortExactGMod mA mE mB) (a : A) :
    ses.q.toFun (ses.ι.toFun a) = aB.zero := (ses.exact _).mpr ⟨a, rfl⟩

noncomputable def preF (ses : ShortExactGMod mA mE mB) {X : Type} {aX : AbGroup X}
    {mX : GMod gG aX} (w : GHom mX mE) (hw : ∀ x, ses.q.toFun (w.toFun x) = aB.zero) (x : X) : A :=
  Classical.choose ((ses.exact (w.toFun x)).mp (hw x))

theorem preF_spec (ses : ShortExactGMod mA mE mB) {X : Type} {aX : AbGroup X}
    {mX : GMod gG aX} (w : GHom mX mE) (hw : ∀ x, ses.q.toFun (w.toFun x) = aB.zero) (x : X) :
    ses.ι.toFun (preF ses w hw x) = w.toFun x :=
  Classical.choose_spec ((ses.exact (w.toFun x)).mp (hw x))

noncomputable def pre (ses : ShortExactGMod mA mE mB) {X : Type} {aX : AbGroup X}
    {mX : GMod gG aX} (w : GHom mX mE) (hw : ∀ x, ses.q.toFun (w.toFun x) = aB.zero) :
    GHom mX mA where
  toFun := preF ses w hw
  map_add x y := ses.ι_inj _ _ (by rw [ses.ι.map_add, preF_spec, preF_spec, preF_spec, w.map_add])
  map_act g x := ses.ι_inj _ _ (by rw [ses.ι.map_act, preF_spec, preF_spec, w.map_act])

theorem pre_spec (ses : ShortExactGMod mA mE mB) {X : Type} {aX : AbGroup X}
    {mX : GMod gG aX} (w : GHom mX mE) (hw : ∀ x, ses.q.toFun (w.toFun x) = aB.zero) (x : X) :
    ses.ι.toFun ((pre ses w hw).toFun x) = w.toFun x := preF_spec ses w hw x

abbrev LiftP (ses : ShortExactGMod mA mE mB) (C : GChainComplex gG) : Prop :=
  ∀ k (f : GHom (C.mod k) mB), ∃ g : GHom (C.mod k) mE, ∀ x, ses.q.toFun (g.toFun x) = f.toFun x

variable (ses : ShortExactGMod mA mE mB) {C : GChainComplex gG} (hlift : LiftP ses C)

noncomputable def liftE (k : Nat) (f : GHom (C.mod k) mB) : GHom (C.mod k) mE :=
  Classical.choose (hlift k f)

theorem liftE_spec (k : Nat) (f : GHom (C.mod k) mB) (x : C.obj k) :
    ses.q.toFun ((liftE ses hlift k f).toFun x) = f.toFun x :=
  Classical.choose_spec (hlift k f) x

noncomputable def aSub {n : Nat} (b : {f : GHom (C.mod n) mB // isCocycle C mB n f}) :
    {f : GHom (C.mod (n + 1)) mA // isCocycle C mA (n + 1) f} :=
  ⟨pre ses (ghComp (liftE ses hlift n b.1) (C.d n)) (fun y => by
      rw [ghComp_apply, liftE_spec]; exact b.2 y),
   fun z => ses.ι_inj _ _ (by
      rw [pre_spec, ghComp_apply, C.d_comp_d, gh_zero, gh_zero])⟩

theorem aSub_spec {n : Nat} (b : {f : GHom (C.mod n) mB // isCocycle C mB n f}) (y : C.obj (n + 1)) :
    ses.ι.toFun ((aSub ses hlift b).1.toFun y) = (liftE ses hlift n b.1).toFun ((C.d n).toFun y) :=
  pre_spec _ _ _ y

theorem key (hlift : LiftP ses C) {n : Nat} (b1 b2 : {f : GHom (C.mod n) mB // isCocycle C mB n f})
    (e1 e2 : GHom (C.mod n) mE) (he1 : ∀ x, ses.q.toFun (e1.toFun x) = b1.1.toFun x)
    (he2 : ∀ x, ses.q.toFun (e2.toFun x) = b2.1.toFun x)
    (hb : cohomRel C mB n b1 b2)
    (a1 a2 : {f : GHom (C.mod (n + 1)) mA // isCocycle C mA (n + 1) f})
    (ha1 : ∀ y, ses.ι.toFun (a1.1.toFun y) = e1.toFun ((C.d n).toFun y))
    (ha2 : ∀ y, ses.ι.toFun (a2.1.toFun y) = e2.toFun ((C.d n).toFun y)) :
    cohomRel C mA (n + 1) a1 a2 := by
  have hw : ∃ w : GHom (C.mod n) mE, (∀ x, ses.q.toFun (w.toFun x) = aB.zero) ∧
      ∀ y, w.toFun ((C.d n).toFun y) =
        aE.add (e1.toFun ((C.d n).toFun y)) (aE.neg (e2.toFun ((C.d n).toFun y))) := by
    cases n with
    | zero =>
      refine ⟨ghAdd e1 (ghNeg e2), fun x => ?_, fun y => rfl⟩
      rw [ghAdd_apply, ghNeg_apply, ses.q.map_add, gh_neg ses.q, he1, he2, cr_zero.mp hb x,
        aB.add_comm]
      exact aB.neg_add_cancel _
    | succ m =>
      obtain ⟨g, hg⟩ := cr_succ.mp hb
      obtain ⟨g', hg'⟩ := hlift m g
      refine ⟨ghAdd (ghAdd e1 (ghNeg e2)) (ghNeg (ghComp g' (C.d m))), fun x => ?_, fun y => ?_⟩
      · rw [ghAdd_apply, ghAdd_apply, ghNeg_apply, ghNeg_apply, ghComp_apply, ses.q.map_add,
          ses.q.map_add, gh_neg ses.q, gh_neg ses.q, he1, he2, hg', hg x, aB.add_comm]
        exact aB.neg_add_cancel _
      · rw [ghAdd_apply, ghAdd_apply, ghNeg_apply, ghNeg_apply, ghComp_apply, C.d_comp_d, gh_zero]
        letI := acg aE; simp only [ab_add, ab_neg, ab_zero]; abel
  obtain ⟨w, hwq, hwd⟩ := hw
  refine cr_succ.mpr ⟨pre ses w hwq, fun y => ses.ι_inj _ _ ?_⟩
  rw [pre_spec, hwd, ses.ι.map_add, gh_neg ses.ι, ha1, ha2]

noncomputable def bock (n : Nat) : TwistedCohom C mB n → TwistedCohom C mA (n + 1) :=
  Quot.lift (fun b => Quot.mk _ (aSub ses hlift b)) (fun b1 b2 h => Quot.sound
    (key ses hlift b1 b2 _ _ (liftE_spec ses hlift n b1.1) (liftE_spec ses hlift n b2.1) h _ _
      (aSub_spec ses hlift b1) (aSub_spec ses hlift b2)))

theorem part3 (hlift : LiftP ses C) (n : Nat)
    (hE0 : ∀ x y : TwistedCohom C mE n, x = y)
    (hE1 : ∀ x y : TwistedCohom C mE (n + 1), x = y) :
    ∃ β : TwistedCohom C mB n → TwistedCohom C mA (n + 1),
        IsBijection β ∧
        ∀ (b : {f : GHom (C.mod n) mB // isCocycle C mB n f}),
          ∃ (a : {f : GHom (C.mod (n + 1)) mA // isCocycle C mA (n + 1) f})
            (e : GHom (C.mod n) mE),
            β (Quot.mk _ b) = Quot.mk _ a ∧
            (∀ x, ses.q.toFun (e.toFun x) = b.1.toFun x) ∧
            (∀ y, ses.ι.toFun (a.1.toFun y) = e.toFun ((C.d n).toFun y)) := by
  refine ⟨bock ses hlift n, ⟨?_, ?_⟩, fun b => ⟨aSub ses hlift b, liftE ses hlift n b.1, rfl,
    liftE_spec ses hlift n b.1, aSub_spec ses hlift b⟩⟩
  · intro x y
    induction x using Quot.ind with
    | mk b1 =>
    induction y using Quot.ind with
    | mk b2 =>
    intro h
    change Quot.mk _ (aSub ses hlift b1) = Quot.mk _ (aSub ses hlift b2) at h
    obtain ⟨t, ht⟩ := cr_succ.mp (mk_eq_iff.mp h)
    let w : GHom (C.mod n) mE := ghAdd (ghAdd (liftE ses hlift n b1.1) (ghNeg (liftE ses hlift n b2.1)))
      (ghNeg (ghComp ses.ι t))
    have hw : isCocycle C mE n w := by
      intro y
      show aE.add (aE.add ((liftE ses hlift n b1.1).toFun ((C.d n).toFun y))
        (aE.neg ((liftE ses hlift n b2.1).toFun ((C.d n).toFun y))))
        (aE.neg (ses.ι.toFun (t.toFun ((C.d n).toFun y)))) = aE.zero
      rw [← ht y, ses.ι.map_add, gh_neg ses.ι, aSub_spec, aSub_spec]
      letI := acg aE; simp only [ab_add, ab_neg, ab_zero]; abel
    have hz := mk_eq_iff.mp (hE0 (Quot.mk _ ⟨w, hw⟩) (Quot.mk _ ⟨ghZero _ _, fun _ => rfl⟩))
    apply Quot.sound
    have hqw : ∀ x, ses.q.toFun (w.toFun x) =
        aB.add (b1.1.toFun x) (aB.neg (b2.1.toFun x)) := by
      intro x
      show ses.q.toFun (aE.add (aE.add ((liftE ses hlift n b1.1).toFun x)
        (aE.neg ((liftE ses hlift n b2.1).toFun x))) (aE.neg (ses.ι.toFun (t.toFun x)))) = _
      rw [ses.q.map_add, ses.q.map_add, gh_neg ses.q, gh_neg ses.q, liftE_spec, liftE_spec,
        q_iota]
      letI := acg aB; simp only [ab_add, ab_neg, ab_zero]; abel
    cases n with
    | zero =>
      refine cr_zero.mpr fun x => ?_
      have h0 := cr_zero.mp hz x
      have h1 := hqw x
      rw [show w.toFun x = aE.zero from h0, gh_zero] at h1
      letI := acg aB
      simp only [ab_add, ab_neg, ab_zero] at h1
      calc b1.1.toFun x = (b1.1.toFun x + -b2.1.toFun x) + b2.1.toFun x := by abel
        _ = 0 + b2.1.toFun x := by rw [← h1]
        _ = b2.1.toFun x := by abel
    | succ m =>
      obtain ⟨s, hs⟩ := cr_succ.mp hz
      refine cr_succ.mpr ⟨ghComp ses.q s, fun x => ?_⟩
      rw [ghComp_apply, ← hs x, ses.q.map_add, gh_neg ses.q]
      show _ = aB.add (ses.q.toFun (w.toFun x)) (aB.neg (ses.q.toFun aE.zero))
      rw [hqw, gh_zero]
      letI := acg aB; simp only [ab_add, ab_neg, ab_zero]; abel
  · intro y
    induction y using Quot.ind with
    | mk a =>
    have hia : isCocycle C mE (n + 1) (ghComp ses.ι a.1) := fun z => by
      rw [ghComp_apply, a.2 z, gh_zero]
    have hz := mk_eq_iff.mp (hE1 (Quot.mk _ ⟨ghComp ses.ι a.1, hia⟩)
      (Quot.mk _ ⟨ghZero _ _, fun _ => rfl⟩))
    obtain ⟨s, hs⟩ := cr_succ.mp hz
    have hs' : ∀ x, s.toFun ((C.d n).toFun x) = ses.ι.toFun (a.1.toFun x) := by
      intro x
      rw [← hs x]
      show aE.add (ses.ι.toFun (a.1.toFun x)) (aE.neg aE.zero) = _
      letI := acg aE; simp only [ab_add, ab_neg, ab_zero]; abel
    let b : {f : GHom (C.mod n) mB // isCocycle C mB n f} :=
      ⟨ghComp ses.q s, fun y => by rw [ghComp_apply, hs', q_iota]⟩
    refine ⟨Quot.mk _ b, ?_⟩
    show Quot.mk _ (aSub ses hlift b) = Quot.mk _ a
    exact Quot.sound (key ses hlift b b _ s (liftE_spec ses hlift n b.1) (fun _ => rfl)
      (cr_refl b) (aSub ses hlift b) a (aSub_spec ses hlift b) (fun y => (hs' y).symm))

end P3

/-! Part 4 -/
section P4

theorem int_additive (g : Int → Int) (hg : ∀ a b, g (a + b) = g a + g b) (a : Int) :
    g a = a * g 1 := by
  have h0 : g 0 = 0 := by
    have := hg 0 0
    simp only [Int.add_zero] at this
    omega
  refine Int.induction_on a ?_ ?_ ?_
  · simp [h0]
  · intro i ih; rw [hg, ih]; ring
  · intro i ih
    have h := hg (-(i : Int) - 1) 1
    rw [show -(i : Int) - 1 + 1 = -(i : Int) by ring, ih] at h
    linarith

theorem fr_formula {k : Nat} {mA : GMod z2Group intAb} (f : GHom (z2FreeRes.mod k) mA)
    (p : Int × Int) :
    f.toFun p = p.1 * f.toFun ((1, 0) : Int × Int) + p.2 * f.toFun ((0, 1) : Int × Int) := by
  have e : ((z2FreeRes.ab k).add (p.1, 0) (0, p.2) : Int × Int) = p :=
    Prod.ext (Int.add_zero _) (Int.zero_add _)
  have h : f.toFun p = f.toFun (p.1, 0) + f.toFun (0, p.2) := by
    have := f.map_add (p.1, 0) (0, p.2)
    rw [e] at this
    exact this
  have h1 := int_additive (fun a => f.toFun (a, 0)) (fun a b => f.map_add (a, 0) (b, 0)) p.1
  have h2 := int_additive (fun a => f.toFun (0, a)) (fun a b => f.map_add (0, a) (0, b)) p.2
  rw [h, h1, h2]

theorem sign_formula {k : Nat} (f : GHom (z2FreeRes.mod k) z2SignMod) (p : Int × Int) :
    f.toFun p = (p.1 - p.2) * f.toFun ((1, 0) : Int × Int) := by
  have hact : f.toFun ((0, 1) : Int × Int) = -f.toFun ((1, 0) : Int × Int) := f.map_act true (1, 0)
  rw [fr_formula f p, hact]; ring

theorem triv_formula {k : Nat} (f : GHom (z2FreeRes.mod k) z2TrivMod) (p : Int × Int) :
    f.toFun p = (p.1 + p.2) * f.toFun ((1, 0) : Int × Int) := by
  have hact : f.toFun ((0, 1) : Int × Int) = f.toFun ((1, 0) : Int × Int) := f.map_act true (1, 0)
  rw [fr_formula f p, hact]; ring

def sgnH (k : Nat) (v : Int) : GHom (z2FreeRes.mod k) z2SignMod where
  toFun p := v * (p.1 - p.2)
  map_add p q := by
    show v * ((p.1 + q.1) - (p.2 + q.2)) = v * (p.1 - p.2) + v * (q.1 - q.2); ring
  map_act g p := by
    cases g
    · rfl
    · show v * (p.2 - p.1) = -(v * (p.1 - p.2)); ring

def trvH (k : Nat) (v : Int) : GHom (z2FreeRes.mod k) z2TrivMod where
  toFun p := v * (p.1 + p.2)
  map_add p q := by
    show v * ((p.1 + q.1) + (p.2 + q.2)) = v * (p.1 + p.2) + v * (q.1 + q.2); ring
  map_act g p := by
    cases g
    · rfl
    · show v * (p.2 + p.1) = v * (p.1 + p.2); ring

theorem sgnH_apply (k : Nat) (v : Int) (p : Int × Int) : (sgnH k v).toFun p = v * (p.1 - p.2) := rfl
theorem trvH_apply (k : Nat) (v : Int) (p : Int × Int) : (trvH k v).toFun p = v * (p.1 + p.2) := rfl
theorem fr_d0 (p : Int × Int) : (z2FreeRes.d 0).toFun p = (p.1 - p.2, p.2 - p.1) := rfl
theorem fr_d1 (p : Int × Int) : (z2FreeRes.d 1).toFun p = (p.1 + p.2, p.1 + p.2) := rfl
theorem fr_d2 (p : Int × Int) : (z2FreeRes.d 2).toFun p = (p.1 - p.2, p.2 - p.1) := rfl
theorem iadd (a b : Int) : intAb.add a b = a + b := rfl
theorem ineg (a : Int) : intAb.neg a = -a := rfl
theorem izero : intAb.zero = 0 := rfl

theorem part4a : ∃ x y : TwistedCohom z2FreeRes z2SignMod 1, x ≠ y ∧ ∀ z, z = x ∨ z = y := by
  refine ⟨Quot.mk _ ⟨ghZero _ _, fun _ => rfl⟩, Quot.mk _ ⟨sgnH 1 1, fun p => by
    show (1 : Int) * ((p.1 + p.2) - (p.1 + p.2)) = 0; ring⟩, ?_, ?_⟩
  · intro h
    obtain ⟨g, hg⟩ := cr_succ.mp (mk_eq_iff.mp h)
    have e := (hg ((1 : Int), (0 : Int))).trans (sign_formula g ((1:Int) - 0, (0:Int) - 1))
    have e' : (0:Int) + -(1 * (1 - 0)) = (((1:Int) - 0) - (0 - 1)) * g.toFun ((1, 0) : Int × Int) := e
    ring_nf at e'
    omega
  · intro z
    induction z using Quot.ind with
    | mk f =>
    rcases Int.emod_two_eq_zero_or_one (f.1.toFun ((1, 0) : Int × Int)) with hu | hu
    · obtain ⟨v, hv⟩ : ∃ v, f.1.toFun ((1, 0) : Int × Int) = 2 * v :=
        ⟨f.1.toFun ((1, 0) : Int × Int) / 2, by omega⟩
      left
      refine Quot.sound (cr_succ.mpr ⟨sgnH 0 v, fun p => ?_⟩)
      show f.1.toFun p + -0 = v * ((p.1 - p.2) - (p.2 - p.1))
      rw [sign_formula f.1 p, hv]; ring
    · obtain ⟨v, hv⟩ : ∃ v, f.1.toFun ((1, 0) : Int × Int) = 2 * v + 1 :=
        ⟨f.1.toFun ((1, 0) : Int × Int) / 2, by omega⟩
      right
      refine Quot.sound (cr_succ.mpr ⟨sgnH 0 v, fun p => ?_⟩)
      show f.1.toFun p + -(1 * (p.1 - p.2)) = v * ((p.1 - p.2) - (p.2 - p.1))
      rw [sign_formula f.1 p, hv]; ring

theorem part4b : ∀ x y : TwistedCohom z2FreeRes z2TrivMod 1, x = y := by
  have hall : ∀ z : TwistedCohom z2FreeRes z2TrivMod 1, z = Quot.mk _ ⟨ghZero _ _, fun _ => rfl⟩ := by
    intro z
    induction z using Quot.ind with
    | mk f =>
    have e : ((1:Int) + 0 + (1 + 0)) * f.1.toFun ((1, 0) : Int × Int) = 0 :=
      (triv_formula f.1 ((1:Int) + 0, (1:Int) + 0)).symm.trans (f.2 ((1 : Int), (0 : Int)))
    have hu : f.1.toFun ((1, 0) : Int × Int) = 0 := by ring_nf at e; omega
    refine Quot.sound (cr_succ.mpr ⟨ghZero _ _, fun p => ?_⟩)
    show f.1.toFun p + -0 = 0
    rw [triv_formula f.1 p, hu]; ring
  intro x y; rw [hall x, hall y]

theorem part4c : ∀ x y : TwistedCohom z2FreeRes z2SignMod 2, x = y := by
  have hall : ∀ z : TwistedCohom z2FreeRes z2SignMod 2, z = Quot.mk _ ⟨ghZero _ _, fun _ => rfl⟩ := by
    intro z
    induction z using Quot.ind with
    | mk f =>
    have e : (((1:Int) - 0) - (0 - 1)) * f.1.toFun ((1, 0) : Int × Int) = 0 :=
      (sign_formula f.1 ((1:Int) - 0, (0:Int) - 1)).symm.trans (f.2 ((1 : Int), (0 : Int)))
    have hu : f.1.toFun ((1, 0) : Int × Int) = 0 := by ring_nf at e; omega
    refine Quot.sound (cr_succ.mpr ⟨ghZero _ _, fun p => ?_⟩)
    show f.1.toFun p + -0 = 0
    rw [sign_formula f.1 p, hu]; ring
  intro x y; rw [hall x, hall y]

theorem part4d : ∃ x y : TwistedCohom z2FreeRes z2TrivMod 2, x ≠ y ∧ ∀ z, z = x ∨ z = y := by
  refine ⟨Quot.mk _ ⟨ghZero _ _, fun _ => rfl⟩, Quot.mk _ ⟨trvH 2 1, fun p => by
    show (1 : Int) * ((p.1 - p.2) + (p.2 - p.1)) = 0; ring⟩, ?_, ?_⟩
  · intro h
    obtain ⟨g, hg⟩ := cr_succ.mp (mk_eq_iff.mp h)
    have e := (hg ((1 : Int), (0 : Int))).trans (triv_formula g ((1:Int) + 0, (1:Int) + 0))
    have e' : (0:Int) + -(1 * (1 + 0)) = ((1:Int) + 0 + (1 + 0)) * g.toFun ((1, 0) : Int × Int) := e
    ring_nf at e'
    omega
  · intro z
    induction z using Quot.ind with
    | mk f =>
    rcases Int.emod_two_eq_zero_or_one (f.1.toFun ((1, 0) : Int × Int)) with hu | hu
    · obtain ⟨v, hv⟩ : ∃ v, f.1.toFun ((1, 0) : Int × Int) = 2 * v :=
        ⟨f.1.toFun ((1, 0) : Int × Int) / 2, by omega⟩
      left
      refine Quot.sound (cr_succ.mpr ⟨trvH 1 v, fun p => ?_⟩)
      show f.1.toFun p + -0 = v * ((p.1 + p.2) + (p.1 + p.2))
      rw [triv_formula f.1 p, hv]; ring
    · obtain ⟨v, hv⟩ : ∃ v, f.1.toFun ((1, 0) : Int × Int) = 2 * v + 1 :=
        ⟨f.1.toFun ((1, 0) : Int × Int) / 2, by omega⟩
      right
      refine Quot.sound (cr_succ.mpr ⟨trvH 1 v, fun p => ?_⟩)
      show f.1.toFun p + -(1 * (p.1 + p.2)) = v * ((p.1 + p.2) + (p.1 + p.2))
      rw [triv_formula f.1 p, hv]; ring

end P4

end OMA.P_mo_489994

open OMA.P_mo_489994 in
theorem OMA.solution : type_of% @OMA.S_mo_489994.main := by
  refine ⟨fun C mA n => part1 C mA n, fun mA => part2 mA, ?_, part4a, part4b, part4c, part4d⟩
  intro G gG A E B aA aE aB mA mE mB ses C n hlift hE0 hE1
  exact part3 ses hlift n hE0 hE1
