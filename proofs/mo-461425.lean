import OMAStatements.S_mo_461425
import Mathlib.Tactic

open OMA.S_mo_461425

namespace OMA.P_mo_461425

universe u
variable {T : AVTheory.{u}}
variable {W X Y Z : T.Obj}

lemma extP {f g : T.Hom W (T.prod X Y)}
    (a : T.comp T.fst f = T.comp T.fst g)
    (b : T.comp T.snd f = T.comp T.snd g) : f = g := by
  rw [← T.pair_eta f, a, b, T.pair_eta]

@[local simp] lemma pair_comp {V : T.Obj} (f : T.Hom W X) (g : T.Hom W Y) (h : T.Hom V W) :
    T.comp (T.pair f g) h = T.pair (T.comp f h) (T.comp g h) := by
  apply extP <;> simp only [← T.comp_assoc, T.fst_pair, T.snd_pair]

def Iso.symm (i : Iso T X Y) : Iso T Y X := ⟨i.inv, i.hom, i.inv_hom, i.hom_inv⟩

def Iso.trans (i : Iso T X Y) (j : Iso T Y Z) : Iso T X Z :=
  ⟨T.comp j.hom i.hom, T.comp i.inv j.inv,
    by simp only [T.comp_assoc, ← T.comp_assoc i.hom, i.hom_inv, T.id_comp, j.hom_inv],
    by simp only [T.comp_assoc, ← T.comp_assoc j.inv, j.inv_hom, T.id_comp, i.inv_hom]⟩

def invC (X : T.Obj) : Iso T (T.conjObj (T.conjObj X)) X :=
  ⟨T.conjInvHom X, T.conjInvInv X, T.conjInv_hom_inv X, T.conjInv_inv_hom X⟩

def prodI (i : Iso T W X) (j : Iso T Y Z) : Iso T (T.prod W Y) (T.prod X Z) :=
  ⟨T.pair (T.comp i.hom T.fst) (T.comp j.hom T.snd),
    T.pair (T.comp i.inv T.fst) (T.comp j.inv T.snd),
    by simp only [pair_comp, T.comp_assoc, T.fst_pair, T.snd_pair, ← T.comp_assoc i.hom,
      ← T.comp_assoc j.hom, i.hom_inv, j.hom_inv, T.id_comp, T.comp_id]
       apply extP <;> simp only [T.fst_pair, T.snd_pair, T.comp_id],
    by simp only [pair_comp, T.comp_assoc, T.fst_pair, T.snd_pair, ← T.comp_assoc i.inv,
      ← T.comp_assoc j.inv, i.inv_hom, j.inv_hom, T.id_comp, T.comp_id]
       apply extP <;> simp only [T.fst_pair, T.snd_pair, T.comp_id]⟩

def swap (X Y : T.Obj) : Iso T (T.prod X Y) (T.prod Y X) :=
  ⟨T.pair T.snd T.fst, T.pair T.snd T.fst,
    by apply extP <;> simp only [pair_comp, T.snd_pair, T.fst_pair, T.comp_id],
    by apply extP <;> simp only [pair_comp, T.snd_pair, T.fst_pair, T.comp_id]⟩

def sIso (X : T.Obj) : Iso T (T.conjObj (T.prod X (T.conjObj X))) (T.prod X (T.conjObj X)) :=
  Iso.trans (Iso.trans ⟨T.conjProdHom _ _, T.conjProdInv _ _,
      T.conjProd_hom_inv _ _, T.conjProd_inv_hom _ _⟩ (swap _ _))
    (prodI (invC X) ⟨T.id _, T.id _, T.id_comp _, T.id_comp _⟩)

lemma s_hom (X : T.Obj) : (sIso (T := T) X).hom =
    T.pair (T.comp (T.conjInvHom X) (T.conjMap T.snd)) (T.conjMap T.fst) := by
  simp only [sIso, Iso.trans, prodI, swap, invC, pair_comp, T.id_comp,
    T.comp_assoc, T.fst_pair, T.snd_pair, T.conjProd_snd, T.conjProd_fst]

abbrev R (X : T.Obj) : QAbelianVar T :=
  ⟨T.prod X (T.conjObj X), sIso X, by
    apply extP
    · simp only [← T.comp_assoc, s_hom, T.fst_pair]
      simp only [T.comp_assoc, ← T.conj_comp, T.snd_pair, ← T.conjInv_nat]
    · simp only [← T.comp_assoc, s_hom, T.snd_pair, ← T.conj_comp, T.fst_pair]
      simp only [T.conj_comp, T.conjInv_coh, ← T.conjInv_nat]⟩

lemma cancelL (i : Iso T X Y) {f g : T.Hom W X}
    (h : T.comp i.hom f = T.comp i.hom g) : f = g := by
  simpa only [← T.comp_assoc, i.inv_hom, T.id_comp] using congrArg (T.comp i.inv) h

lemma cancelR (i : Iso T X Y) {f g : T.Hom Y Z}
    (h : T.comp f i.hom = T.comp g i.hom) : f = g := by
  simpa only [T.comp_assoc, i.hom_inv, T.comp_id] using
    congrArg (fun k => T.comp k i.inv) h

lemma descent_aux (B : QAbelianVar T) :
    T.comp (T.conjInvHom B.base) (T.conjMap B.descent.inv) = B.descent.hom := by
  rw [← B.cocycle, T.comp_assoc, ← T.conj_comp, B.descent.hom_inv, T.conj_id, T.comp_id]

def res (X : T.Obj) : IsWeilRestriction T X (R X) where
  toK g := T.comp T.fst g.hom
  fromK {B} f := ⟨T.pair f (T.comp (T.conjMap f) B.descent.inv), by
    change T.comp (T.pair f (T.comp (T.conjMap f) B.descent.inv)) B.descent.hom =
      T.comp (sIso X).hom (T.conjMap (T.pair f (T.comp (T.conjMap f) B.descent.inv)))
    rw [s_hom]
    simp only [pair_comp, T.comp_assoc, B.descent.inv_hom, T.comp_id]
    rw [← T.conj_comp, T.snd_pair, T.conj_comp, ← T.comp_assoc (T.conjInvHom X),
      ← T.conjInv_nat, T.comp_assoc, descent_aux, ← T.conj_comp, T.fst_pair]⟩
  toK_fromK f := T.fst_pair _ _
  fromK_toK {B} g := by
    apply extP
    · exact T.fst_pair _ _
    · simp only [T.snd_pair]
      apply cancelR B.descent
      have h := congrArg (T.comp (T.snd (X := X) (Y := T.conjObj X))) g.comm
      change T.comp _ (T.comp _ _) = T.comp _ (T.comp (sIso X).hom _) at h
      simp only [← T.comp_assoc] at h
      rw [s_hom, T.snd_pair, ← T.conj_comp] at h
      simpa only [T.comp_assoc, B.descent.inv_hom, T.comp_id] using h.symm
  toK_nat g h := (T.comp_assoc T.fst g.hom h.hom).symm

def qId (A : QAbelianVar T) : QAbelianVarHom T A A :=
  ⟨T.id _, by rw [T.id_comp, T.conj_id, T.comp_id]⟩

def qComp {A B C : QAbelianVar T} (g : QAbelianVarHom T B C)
    (f : QAbelianVarHom T A B) : QAbelianVarHom T A C :=
  ⟨T.comp g.hom f.hom, by
    rw [T.comp_assoc, f.comm, ← T.comp_assoc, g.comm, T.comp_assoc, T.conj_comp]⟩

lemma qExt {A B : QAbelianVar T} {f g : QAbelianVarHom T A B} (h : f.hom = g.hom) :
    f = g := by cases f; cases g; cases h; rfl

def weilIso {A B : QAbelianVar T} (a : IsWeilRestriction T X A)
    (b : IsWeilRestriction T X B) : QAbelianVarIso T A B where
  hom := b.fromK (a.toK (qId A))
  inv := a.fromK (b.toK (qId B))
  hom_inv := by
    have h := b.toK_nat (b.fromK (a.toK (qId A))) (a.fromK (b.toK (qId B)))
    change b.toK (qComp _ _) = _ at h
    rw [b.toK_fromK, ← a.toK_nat] at h
    change _ = a.toK (qComp _ _) at h
    rw [show qComp (qId A) (a.fromK (b.toK (qId B))) = a.fromK (b.toK (qId B)) from
      qExt (T.id_comp _), a.toK_fromK] at h
    simpa only [b.fromK_toK, qComp, qId] using congrArg (fun f => (b.fromK f).hom) h
  inv_hom := by
    have h := a.toK_nat (a.fromK (b.toK (qId B))) (b.fromK (a.toK (qId A)))
    change a.toK (qComp _ _) = _ at h
    rw [a.toK_fromK, ← b.toK_nat] at h
    change _ = b.toK (qComp _ _) at h
    rw [show qComp (qId B) (b.fromK (a.toK (qId A))) = b.fromK (a.toK (qId A)) from
      qExt (T.id_comp _), b.toK_fromK] at h
    simpa only [a.fromK_toK, qComp, qId] using congrArg (fun f => (a.fromK f).hom) h

def cIso (i : Iso T X Y) : Iso T (T.conjObj X) (T.conjObj Y) :=
  ⟨T.conjMap i.hom, T.conjMap i.inv,
    by rw [← T.conj_comp, i.hom_inv, T.conj_id],
    by rw [← T.conj_comp, i.inv_hom, T.conj_id]⟩

def dIso (i : Iso T X Y) : Iso T (T.dualObj Y) (T.dualObj X) :=
  ⟨T.dualMap i.hom, T.dualMap i.inv,
    by rw [← T.dual_comp, i.inv_hom, T.dual_id],
    by rw [← T.dual_comp, i.hom_inv, T.dual_id]⟩

def cdIso (X : T.Obj) : Iso T (T.conjObj (T.dualObj X)) (T.dualObj (T.conjObj X)) :=
  ⟨T.dualConjHom X, T.dualConjInv X, T.dualConj_hom_inv X, T.dualConj_inv_hom X⟩

def dpIso (X Y : T.Obj) : Iso T (T.dualObj (T.prod X Y)) (T.prod (T.dualObj X) (T.dualObj Y)) :=
  ⟨T.dualProdHom X Y, T.dualProdInv X Y, T.dualProd_hom_inv X Y, T.dualProd_inv_hom X Y⟩

abbrev inL (X Y : T.Obj) := T.pair (T.id X) (T.zero X Y)
abbrev inR (X Y : T.Obj) := T.pair (T.zero Y X) (T.id Y)

lemma s_inL (X : T.Obj) :
    T.comp (sIso X).inv (inL X (T.conjObj X)) =
      T.comp (T.conjMap (inR X (T.conjObj X))) (T.conjInvInv X) := by
  apply cancelL (sIso X)
  rw [← T.comp_assoc, (sIso X).hom_inv, T.id_comp, s_hom]
  simp only [pair_comp, T.comp_assoc]
  rw [← T.comp_assoc (T.conjMap (T.snd (X := X) (Y := T.conjObj X))), ← T.conj_comp,
    T.snd_pair, T.conj_id, T.id_comp, T.conjInv_hom_inv]
  rw [← T.comp_assoc (T.conjMap (T.fst (X := X) (Y := T.conjObj X))), ← T.conj_comp,
    T.fst_pair, T.conj_zero, T.zero_comp]

lemma s_inR (X : T.Obj) :
    T.comp (sIso X).inv (inR X (T.conjObj X)) = T.conjMap (inL X (T.conjObj X)) := by
  apply cancelL (sIso X)
  rw [← T.comp_assoc, (sIso X).hom_inv, T.id_comp, s_hom]
  simp only [pair_comp, T.comp_assoc, ← T.conj_comp, T.snd_pair, T.fst_pair, T.conj_id,
    T.conj_zero, T.comp_zero]

def pol (e : Iso T X (T.dualObj X)) : Iso T (R X).base (T.dualObj (R X).base) :=
  Iso.trans (prodI e (Iso.trans (cIso e) (cdIso X))) (Iso.symm (dpIso X (T.conjObj X)))

lemma pol_pair (e : Iso T X (T.dualObj X)) :
    T.comp (T.dualProdHom X (T.conjObj X)) (pol e).hom =
      T.pair (T.comp e.hom T.fst)
        (T.comp (T.dualConjHom X) (T.comp (T.conjMap e.hom) T.snd)) := by
  simp only [pol, Iso.trans, Iso.symm, prodI, dpIso, cIso, cdIso, ← T.comp_assoc,
    T.dualProd_hom_inv, T.id_comp]

lemma pol_L (e : Iso T X (T.dualObj X)) :
    T.comp (T.dualMap (inL X (T.conjObj X))) (pol e).hom = T.comp e.hom T.fst := by
  rw [← T.dualProd_fst, T.comp_assoc, pol_pair, T.fst_pair]

lemma pol_R (e : Iso T X (T.dualObj X)) :
    T.comp (T.dualMap (inR X (T.conjObj X))) (pol e).hom =
      T.comp (T.dualConjHom X) (T.comp (T.conjMap e.hom) T.snd) := by
  rw [← T.dualProd_snd, T.comp_assoc, pol_pair, T.snd_pair]

def dualS (A : QAbelianVar T) :=
  T.comp (T.dualMap A.descent.inv) (T.dualConjHom A.base)

theorem pol_comm (e : Iso T X (T.dualObj X)) :
    T.comp (pol e).hom (R X).descent.hom =
      T.comp (dualS (R X)) (T.conjMap (pol e).hom) := by
  change T.comp _ (sIso X).hom = T.comp
    (T.comp (T.dualMap (sIso X).inv) (T.dualConjHom (T.prod X (T.conjObj X)))) _
  apply cancelL (dpIso X (T.conjObj X))
  apply extP
  · simp only [dpIso, ← T.comp_assoc, T.dualProd_fst, pol_L, ← T.dual_comp]
    rw [s_inL, T.dual_comp]
    simp only [T.comp_assoc]
    rw [← T.comp_assoc (T.dualMap (T.conjMap (inR X (T.conjObj X)))), ← T.dualConj_nat]
    simp only [T.comp_assoc, ← T.conj_comp, pol_R]
    rw [T.conj_comp (T.dualConjHom X)]
    have h := congrArg (fun m => T.comp m (T.conjMap
      (T.comp (T.conjMap e.hom) (T.snd (X := X) (Y := T.conjObj X)))))
      (T.dualConj_inv_coh X)
    simp only [T.comp_assoc] at h
    rw [h, T.conj_comp, ← T.comp_assoc (T.conjInvHom (T.dualObj X)), ← T.conjInv_nat]
    simp only [T.comp_assoc, s_hom, T.fst_pair]
  · simp only [dpIso, ← T.comp_assoc, T.dualProd_snd, pol_R, ← T.dual_comp]
    rw [s_inR, ← T.dualConj_nat]
    simp only [T.comp_assoc, ← T.conj_comp, pol_L, s_hom, T.snd_pair]

lemma slide (i : Iso T W X) (j : Iso T Y Z) {f : T.Hom X Z} {g : T.Hom W Y}
    (h : T.comp f i.hom = T.comp j.hom g) : T.comp j.inv f = T.comp g i.inv := by
  apply cancelL j
  apply cancelR i
  simpa only [T.comp_assoc, ← T.comp_assoc j.hom j.inv, j.hom_inv, i.inv_hom,
    T.comp_id, T.id_comp] using h

lemma dualS_nat {A B : QAbelianVar T} (f : QAbelianVarHom T A B) :
    T.comp (T.dualMap f.hom) (dualS B) =
      T.comp (dualS A) (T.conjMap (T.dualMap f.hom)) := by
  have h := slide A.descent B.descent f.comm
  simp only [dualS, ← T.comp_assoc, ← T.dual_comp]
  rw [h, T.dual_comp, T.comp_assoc, ← T.dualConj_nat]
  exact (T.comp_assoc _ _ _).symm

def selfDual {A : QAbelianVar T} (i : QAbelianVarHom T A (R X))
    (k : Iso T A.base (R X).base) (hk : k.hom = i.hom)
    (e : Iso T X (T.dualObj X)) : IsDualQAbelianVar T A A :=
  ⟨Iso.trans (Iso.trans k (pol e)) (dIso k), by
    rw [← T.comp_assoc (T.dualMap A.descent.inv)]
    change T.comp (T.comp (T.dualMap k.hom) (T.comp (pol e).hom k.hom)) A.descent.hom =
      T.comp (dualS A) (T.conjMap (T.comp (T.dualMap k.hom) (T.comp (pol e).hom k.hom)))
    rw [hk, T.comp_assoc, T.comp_assoc (pol e).hom, i.comm,
      ← T.comp_assoc (pol e).hom, pol_comm, T.comp_assoc (dualS (R X)),
      ← T.comp_assoc (T.dualMap i.hom) (dualS (R X)) _, dualS_nat]
    simp only [T.comp_assoc, T.conj_comp]⟩

def dualEquiv {A B : QAbelianVar T} (a : IsDualQAbelianVar T A A)
    (b : IsDualQAbelianVar T A B) : QAbelianVarIso T A B := by
  let k := Iso.trans a.baseIso (Iso.symm b.baseIso)
  have h : T.comp k.hom A.descent.hom = T.comp B.descent.hom (T.conjMap k.hom) := by
    apply cancelL b.baseIso
    change T.comp b.baseIso.hom (T.comp (T.comp b.baseIso.inv a.baseIso.hom) _) =
      T.comp b.baseIso.hom (T.comp _ (T.conjMap (T.comp b.baseIso.inv a.baseIso.hom)))
    simp only [← T.comp_assoc, b.baseIso.hom_inv, T.id_comp, a.descent_compat, b.descent_compat]
    rw [T.conj_comp]
    simp only [T.comp_assoc, ← T.conj_comp]
    rw [← T.comp_assoc b.baseIso.hom, b.baseIso.hom_inv, T.id_comp]
  exact ⟨⟨k.hom, h⟩, ⟨k.inv, slide (cIso k) k h.symm⟩, k.hom_inv, k.inv_hom⟩

def liftC (B : QAbelianVar T) {X : T.Obj} (f : T.Hom B.base X) :=
  T.comp (T.conjMap f) B.descent.inv

lemma lift_comp (B : QAbelianVar T) (f : T.Hom B.base X) (g : T.Hom X Y) :
    liftC B (T.comp g f) = T.comp (T.conjMap g) (liftC B f) := by
  simp only [liftC, T.conj_comp, T.comp_assoc]

lemma lift_nat {B C : QAbelianVar T} (f : T.Hom C.base X) (g : QAbelianVarHom T B C) :
    liftC B (T.comp f g.hom) = T.comp (liftC C f) g.hom := by
  rw [lift_comp]
  simp only [liftC, T.comp_assoc, slide B.descent C.descent g.comm]

lemma twice (B : QAbelianVar T) (f : T.Hom B.base X) :
    T.comp (T.conjInvHom X) (liftC B (liftC B f)) = f := by
  simp only [liftC, T.conj_comp, ← T.comp_assoc, ← T.conjInv_nat]
  simp only [T.comp_assoc, descent_aux, B.descent.hom_inv, T.comp_id]

lemma lift_inv (B : QAbelianVar T) (f : T.Hom B.base (T.conjObj X)) :
    liftC B (T.comp (T.conjInvHom X) (liftC B f)) = f := by
  rw [lift_comp, T.conjInv_coh, twice]

def resOther {A : QAbelianVar T} (r : IsWeilRestriction T X A)
    (i : Iso T (T.conjObj X) Y) : IsWeilRestriction T Y A where
  toK {B} f := T.comp i.hom (liftC B (r.toK f))
  fromK {B} g := r.fromK (T.comp (T.conjInvHom X) (liftC B (T.comp i.inv g)))
  toK_fromK {B} g := by
    simp only [r.toK_fromK, lift_inv, ← T.comp_assoc, i.hom_inv, T.id_comp]
  fromK_toK {B} f := by
    simp only [← T.comp_assoc i.inv, i.inv_hom, T.id_comp, twice, r.fromK_toK]
  toK_nat {B C} f g := by
    change T.comp i.hom (liftC B (r.toK (qComp f g))) = _
    rw [show r.toK (qComp f g) = T.comp (r.toK f) g.hom from r.toK_nat f g,
      lift_nat]
    exact T.comp_assoc _ _ _ |>.symm

lemma param_conj (d : SplitPrimeData) : d.conjCurveParam = d.curveParam.conj := by
  simp only [SplitPrimeData.conjCurveParam, SplitPrimeData.curveParam, EisensteinInt.conj,
    EisensteinInt.toK, QSqrtNeg3.mul, QSqrtNeg3.conj, QSqrtNeg3.div4]
  congr 1 <;> push_cast <;> ring

lemma param_ne (d : SplitPrimeData) : d.curveParam ≠ QSqrtNeg3.zero := by
  intro h
  let x := d.ω.toK.re
  let y := d.ω.toK.im
  have hr := congrArg QSqrtNeg3.re h
  have hi := congrArg QSqrtNeg3.im h
  change (x * x - 3 * y * y) / 4 = 0 at hr
  change (x * y + y * x) / 4 = 0 at hi
  have hm : x * y = 0 := by nlinarith
  have hn : x ^ 2 + 3 * y ^ 2 = (d.p : Rat) := by
    have eqn := congrArg (fun n : Int => (n : Rat)) d.hω_norm
    simp only [EisensteinInt.norm] at eqn
    push_cast at eqn
    dsimp [x, y, EisensteinInt.toK]
    rw [← eqn]
    ring
  have hp : (2 : Rat) ≤ d.p := by exact_mod_cast d.hp_prime.1
  rcases mul_eq_zero.mp hm with hx | hy
  · rw [hx] at hr hn
    nlinarith
  · rw [hy] at hr hn
    nlinarith

lemma param_conj_ne (d : SplitPrimeData) : d.conjCurveParam ≠ QSqrtNeg3.zero := by
  rw [param_conj]
  intro h
  apply param_ne d
  have e := congrArg QSqrtNeg3.conj h
  simpa only [QSqrtNeg3.conj, QSqrtNeg3.zero, neg_neg, neg_zero] using e

end OMA.P_mo_461425

open OMA.P_mo_461425

theorem OMA.solution : type_of% @OMA.S_mo_461425.main := by
  intro T d
  let hc := param_ne d
  let hb := param_conj_ne d
  let E := T.ellipticCurve d.curveParam hc
  let F := T.ellipticCurve d.conjCurveParam hb
  let e : Iso T E (T.dualObj E) :=
    ⟨T.ellipticSelfDualHom _ _, T.ellipticSelfDualInv _ _,
      T.ellipticSelfDual_hom_inv _ _, T.ellipticSelfDual_inv_hom _ _⟩
  have ec' (c : QSqrtNeg3) (h : c ≠ QSqrtNeg3.zero) (he : c = d.curveParam.conj) :
      Iso T (T.conjObj E) (T.ellipticCurve c h) := by
    subst c
    exact ⟨T.conjEllipticHom _ _ _, T.conjEllipticInv _ _ _,
      T.conjElliptic_hom_inv _ _ _, T.conjElliptic_inv_hom _ _ _⟩
  let ec : Iso T (T.conjObj E) F := ec' _ hb (param_conj d)
  refine ⟨hc, hb, ⟨R E, ⟨res E⟩, R E, ⟨⟨pol e, ?_⟩⟩⟩, ?_⟩
  · simpa only [dualS, T.comp_assoc] using pol_comm e
  · intro A r B b
    let i := weilIso r (res E)
    let k : Iso T A.base (R E).base := ⟨i.hom.hom, i.inv.hom, i.hom_inv, i.inv_hom⟩
    exact ⟨⟨dualEquiv (selfDual i.hom k rfl e) b⟩,
      ⟨Iso.trans k (prodI ⟨T.id E, T.id E, T.id_comp _, T.id_comp _⟩ ec)⟩, ⟨resOther r ec⟩⟩
