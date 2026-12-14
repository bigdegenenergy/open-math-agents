import OMAStatements.S_mo_461939
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_461939

namespace OMA.P_mo_461939

instance ringOf (A : CRing) : CommRing A.carrier :=
  letI : Add A.carrier := ⟨A.add⟩
  letI : Mul A.carrier := ⟨A.mul⟩
  letI : Neg A.carrier := ⟨A.neg⟩
  letI : Zero A.carrier := ⟨A.zero⟩
  letI : One A.carrier := ⟨A.one⟩
  CommRing.ofMinimalAxioms A.add_assoc A.zero_add A.add_left_neg
    A.mul_assoc A.mul_comm A.one_mul A.left_distrib

def pack (T : Type) [CommRing T] : CRing :=
  ⟨T, 0, 1, (· + ·), (· * ·), Neg.neg, add_assoc, zero_add, add_comm,
    neg_add_cancel, mul_assoc, one_mul, mul_comm, mul_add⟩

theorem collapse (A : CRing) (h : KockLawvere A) : Subsingleton A.carrier := by
  classical
  let f : D A → A.carrier := fun d => if d.val = A.zero then A.zero else A.one
  obtain ⟨b, hb, _⟩ := h f
  have hz (d : D A) : d.val = A.zero := by
    by_contra hd
    have he : (1 : A.carrier) = b * d.val := by
      change A.one = A.mul b d.val
      simpa [f, hd, zeroD, A.zero_add] using hb d
    have hn : d.val * d.val = (0 : A.carrier) := d.property
    apply hd
    change d.val = (0 : A.carrier)
    calc
      d.val = 1 * d.val := (one_mul _).symm
      _ = b * (d.val * d.val) := by rw [he, mul_assoc]
      _ = 0 := by rw [hn, mul_zero]
  obtain ⟨c, _, hc⟩ := h (fun _ => A.zero)
  have hh (k : A.carrier) (d : D A) : (0 : A.carrier) = 0 + k * d.val := by
    rw [hz d]
    change (0 : A.carrier) = 0 + k * 0
    rw [mul_zero, add_zero]
  have h01 : (0 : A.carrier) = 1 := (hc _ (hh 0)).trans (hc _ (hh 1)).symm
  exact ⟨fun x y => by
    calc
      x = x * 1 := (mul_one _).symm
      _ = 0 := by rw [← h01, mul_zero]
      _ = y * 1 := by rw [← h01, mul_zero]
      _ = y := mul_one _⟩

def dual (A : CRing) : CRing := pack (TrivSqZeroExt A.carrier A.carrier)

def incl (A : CRing) : RingHom A (dual A) :=
  let f := TrivSqZeroExt.inlHom A.carrier A.carrier
  ⟨f, f.map_zero, f.map_one, f.map_add, f.map_mul⟩

def eps (A : CRing) : D (dual A) :=
  ⟨TrivSqZeroExt.inr (1 : A.carrier), TrivSqZeroExt.inr_mul_inr A.carrier 1 1⟩

def eval {A B : CRing} (φ : RingHom A B) (d : D B) : RingHom (dual A) B where
  toFun p := φ.toFun p.1 + φ.toFun p.2 * d.val
  map_zero := by
    change φ.toFun A.zero + φ.toFun A.zero * d.val = (0 : B.carrier)
    rw [φ.map_zero]
    exact (zero_add _).trans (zero_mul _)
  map_one := by
    change φ.toFun A.one + φ.toFun A.zero * d.val = (1 : B.carrier)
    rw [φ.map_one, φ.map_zero]
    exact (congrArg (fun x : B.carrier => (1 : B.carrier) + x) (zero_mul _)).trans (add_zero _)
  map_add p q := by
    change φ.toFun (A.add p.1 q.1) + φ.toFun (A.add p.2 q.2) * d.val =
      (φ.toFun p.1 + φ.toFun p.2 * d.val) + (φ.toFun q.1 + φ.toFun q.2 * d.val)
    rw [φ.map_add, φ.map_add]
    change (_ + _) + (_ + _) * d.val = _
    ring
  map_mul p q := by
    change φ.toFun (A.mul p.1 q.1) +
        φ.toFun (A.add (A.mul p.1 q.2) (A.mul p.2 q.1)) * d.val =
      (φ.toFun p.1 + φ.toFun p.2 * d.val) * (φ.toFun q.1 + φ.toFun q.2 * d.val)
    rw [φ.map_add, φ.map_mul, φ.map_mul, φ.map_mul]
    change (_ * _) + (_ * _ + _ * _) * d.val = _
    have hd : d.val * d.val = (0 : B.carrier) := d.property
    calc
      _ = _ + (φ.toFun p.2 * φ.toFun q.2) * (d.val * d.val) := by rw [hd, mul_zero, add_zero]
      _ = _ := by ring

theorem hom_ext {A B : CRing} {f g : OMA.S_mo_461939.RingHom A B}
    (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

theorem eval_incl {A B : CRing} (φ : RingHom A B) (d : D B) :
    OMA.S_mo_461939.RingHom.comp (eval φ d) (incl A) = φ := by
  apply hom_ext
  funext x
  change φ.toFun x + φ.toFun A.zero * d.val = φ.toFun x
  rw [φ.map_zero]
  exact (congrArg (fun y : B.carrier => φ.toFun x + y) (zero_mul _)).trans (add_zero _)

theorem eval_eps {A B : CRing} (φ : RingHom A B) (d : D B) :
    mapD (eval φ d) (eps A) = d := by
  apply Subtype.ext
  change φ.toFun A.zero + φ.toFun A.one * d.val = d.val
  rw [φ.map_zero, φ.map_one]
  exact (zero_add _).trans (one_mul _)

theorem internal (A : CRing) (f : InternalDFun A) :
    ∃ b : A.carrier,
      (∀ B (φ : RingHom A B) (d : D B),
        f.app B φ d = B.add (φ.toFun (f.app A (OMA.S_mo_461939.RingHom.id A) (zeroD A))) (B.mul (φ.toFun b) d.val)) ∧
      ∀ b' : A.carrier,
        (∀ B (φ : RingHom A B) (d : D B),
          f.app B φ d = B.add (φ.toFun (f.app A (OMA.S_mo_461939.RingHom.id A) (zeroD A))) (B.mul (φ.toFun b') d.val)) →
        b' = b := by
  let p := f.app (dual A) (incl A) (eps A)
  have hn B (φ : RingHom A B) (d : D B) : (eval φ d).toFun p = f.app B φ d := by
    simpa only [eval_incl, eval_eps] using f.natural (eval φ d) (incl A) (eps A)
  have hp : p.1 = f.app A (OMA.S_mo_461939.RingHom.id A) (zeroD A) := by
    rw [← hn A (OMA.S_mo_461939.RingHom.id A) (zeroD A)]
    change p.1 = p.1 + p.2 * (0 : A.carrier)
    rw [mul_zero, add_zero]
  refine ⟨p.2, ?_, ?_⟩
  · intro B φ d
    rw [← hn B φ d, ← hp]
    rfl
  · intro b hb
    have he := congrArg Prod.snd (hb (dual A) (incl A) (eps A))
    change p.2 = (0 : A.carrier) + (b * 1 + 0 * 0) at he
    simpa using he.symm

def translated (A : CRing) (f : InternalRFun A) (x : A.carrier) : InternalDFun A where
  app B φ d := f.app B φ (B.add (φ.toFun x) d.val)
  natural ψ φ d := by
    rw [f.natural, ψ.map_add]
    rfl

end OMA.P_mo_461939

open OMA.P_mo_461939

theorem OMA.solution : type_of% @OMA.S_mo_461939.main := by
  refine ⟨?_, ?_, ?_, ?_, ⟨⟨pack Int, by change (0 : Int) ≠ 1; decide⟩, internal, ?_⟩⟩
  · intro R h
    letI := collapse R h
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun hn => (hn (Subsingleton.elim _ _)).elim⟩
  · intro R h hn
    letI := collapse R h
    exact (hn (Subsingleton.elim _ _)).elim
  · intro R h hn
    letI := collapse R h
    exact (hn (Subsingleton.elim _ _)).elim
  · intro R h
    letI := collapse R h
    exact ⟨fun _ _ => ⟨R.zero, fun _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩,
      fun _ _ _ _ _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ _ _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  · intro A f x
    obtain ⟨y, hy, hu⟩ := internal A (translated A f x)
    have hc B (φ : RingHom A B) :
        φ.toFun ((translated A f x).app A (OMA.S_mo_461939.RingHom.id A) (zeroD A)) = f.app B φ (φ.toFun x) := by
      change φ.toFun (f.app A (OMA.S_mo_461939.RingHom.id A) (x + (0 : A.carrier))) = _
      rw [add_zero, f.natural]
      rfl
    refine ⟨y, ?_, ?_⟩
    · intro B φ d
      have he := hy B φ d
      rw [hc B φ] at he
      exact he
    · intro y' hy'
      apply hu y'
      intro B φ d
      rw [hc B φ]
      exact hy' B φ d
