import OMAStatements.S_mo_280285
import Mathlib.Tactic.Abel

open OMA.S_mo_280285

namespace OMA.P_mo_280285

variable {A : Type} [Ring A] {D : DGAlg A} {P Q X Y E : DGMod D}

lemma az {U V : Type} [AddCommGroup U] [AddCommGroup V] {f : U → V}
    (h : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have e := h 0 0
  rw [zero_add, ← add_zero (f 0)] at e
  exact add_left_cancel (by simpa only [add_zero] using e : f 0 + 0 = f 0 + f 0) |>.symm

lemma an {U V : Type} [AddCommGroup U] [AddCommGroup V] {f : U → V}
    (h : ∀ x y, f (x + y) = f x + f y) (x : U) : f (-x) = -f x := by
  have e := h (-x) x
  rw [neg_add_cancel, az h] at e
  exact eq_neg_of_add_eq_zero_left e.symm

@[simp] lemma dz (M : DGMod D) : M.d 0 = 0 := az M.d_add
@[simp] lemma dn (M : DGMod D) (x : M.carrier) : M.d (-x) = -M.d x := an M.d_add x
@[simp] lemma sz (M : DGMod D) (a : A) : M.smul a 0 = 0 := az (M.smul_add a)
@[simp] lemma zs (M : DGMod D) (x : M.carrier) : M.smul 0 x = 0 :=
  az (f := fun a : A => M.smul a x) (fun a b => M.add_smul a b x)
@[simp] lemma sn (M : DGMod D) (a : A) (x : M.carrier) : M.smul a (-x) = -M.smul a x :=
  an (M.smul_add a) x
@[simp] lemma fz (f : DGMor D P Q) : f.toFun 0 = 0 := az f.map_add
@[simp] lemma hz (h : DGHomotopy D P Q) : h.toFun 0 = 0 := az h.map_add

lemma shiftAcyclic (h : IsAcyclic E) : IsAcyclic (shiftDG E) := by
  intro x hx
  obtain ⟨y, hy⟩ := h x (neg_eq_zero.mp hx)
  exact ⟨-y, by change -E.d (-y) = x; rw [dn, neg_neg, hy]⟩

lemma projectiveShift (hp : IsKProjective D P) : IsKProjective D (shiftDG P) := by
  intro E he f
  let F : P.carrier → E.carrier := f.toFun
  have fa (x y : P.carrier) : F (x+y) = F x + F y := f.map_add x y
  have fd (x : P.carrier) : F (-P.d x) = E.d (F x) := f.map_d x
  let g : DGMor D P (shiftDG E) :=
    ⟨F, fa, fun a x => by simpa [shiftDG, D.ε_invol, F] using f.map_smul (D.ε a) x,
      fun x => by
        change F (P.d x) = -E.d (F x)
        rw [← fd, an fa, neg_neg]⟩
  obtain ⟨h, hh⟩ := hp _ (shiftAcyclic he) g
  let H : P.carrier → E.carrier := h.toFun
  have ha (x y : P.carrier) : H (x+y) = H x + H y := h.map_add x y
  have hs (a : A) (x : P.carrier) :
      H (P.smul (D.ε a) x) = E.smul (D.ε a) (H x) := by
    have e : H (P.smul (D.ε a) x) = E.smul (D.ε (D.ε (D.ε a))) (H x) := h.map_smul (D.ε a) x
    rwa [D.ε_invol] at e
  refine ⟨⟨fun x => -H x, fun x y => by
    change P.carrier at x y
    change -H (x+y) = -H x + -H y
    rw [ha, neg_add], ?_⟩, ?_⟩
  · intro a x
    change P.carrier at x
    change -H (P.smul (D.ε a) x) = E.smul (D.ε a) (-H x)
    rw [hs, sn]
  · intro x
    change P.carrier at x
    have e : F x = -E.d (H x) + H (P.d x) := hh x
    change F x = E.d (-H x) + -H (-P.d x)
    rwa [dn, an ha, neg_neg]

lemma injectiveShift (hp : IsKInjective D P) : IsKInjective D (shiftDG P) := by
  intro E he f
  let F : E.carrier → P.carrier := f.toFun
  have fa (x y : E.carrier) : F (x+y) = F x + F y := f.map_add x y
  have fd (x : E.carrier) : F (E.d x) = -P.d (F x) := f.map_d x
  let g : DGMor D (shiftDG E) P :=
    ⟨F, fa, fun a x => by simpa [shiftDG, D.ε_invol, F] using f.map_smul (D.ε a) x,
      fun x => by
        change E.carrier at x
        change F (-E.d x) = P.d (F x)
        rw [an fa, fd, neg_neg]⟩
  obtain ⟨h, hh⟩ := hp _ (shiftAcyclic he) g
  let H : E.carrier → P.carrier := h.toFun
  have ha (x y : E.carrier) : H (x+y) = H x + H y := h.map_add x y
  have hs (a : A) (x : E.carrier) :
      H (E.smul a x) = P.smul a (H x) := by
    have e : H (E.smul (D.ε (D.ε a)) x) = P.smul (D.ε (D.ε a)) (H x) := h.map_smul (D.ε a) x
    rwa [D.ε_invol] at e
  refine ⟨⟨fun x => -H x, fun x y => by
    change -H (x+y) = -H x + -H y
    rw [ha, neg_add], ?_⟩, ?_⟩
  · intro a x
    change -H (E.smul a x) = P.smul (D.ε (D.ε a)) (-H x)
    rw [D.ε_invol, hs, sn]
  · intro x
    have e : F x = P.d (H x) + H (-E.d x) := hh x
    change F x = -P.d (-H x) + -H (E.d x)
    rw [an ha] at e
    rwa [dn, neg_neg]

def incl (q : DGMor D X Y) : DGMor D Y (coneDG q) :=
  ⟨fun y => (0,y), fun x y => Prod.ext (zero_add _).symm rfl,
    fun a y => Prod.ext (sz X _).symm rfl, fun y => by
      refine Prod.ext ?_ ?_
      · change (0 : X.carrier) = -X.d 0
        rw [dz, neg_zero]
      · change Y.d y = q.toFun 0 + Y.d y
        rw [fz, zero_add]⟩

def proj (q : DGMor D X Y) : DGMor D (coneDG q) (shiftDG X) :=
  ⟨Prod.fst, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

lemma projectiveCone (q : DGMor D X Y) (hx : IsKProjective D X) (hy : IsKProjective D Y) :
    IsKProjective D (coneDG q) := by
  intro E he f
  obtain ⟨k, hk⟩ := hy E he (compDGMor f (incl q))
  let F : X.carrier × Y.carrier → E.carrier := f.toFun
  have hk' (y : Y.carrier) : F (0,y) = E.d (k.toFun y) + k.toFun (Y.d y) := hk y
  have fa (p r : X.carrier × Y.carrier) : F (p+r) = F p + F r := f.map_add p r
  have fs (a : A) (x : X.carrier) : F (X.smul (D.ε a) x,0) = E.smul a (F (x,0)) := by
    have h : F (X.smul (D.ε a) x,Y.smul a 0) = E.smul a (F (x,0)) := f.map_smul a (x,0)
    rwa [sz] at h
  let g : DGMor D (shiftDG X) E :=
    ⟨fun x => F (x,0) - k.toFun (q.toFun x),
      fun x y => by
        change X.carrier at x y
        have e := fa (x,0) (y,0)
        change F (x+y,0+0) = _ at e
        rw [add_zero] at e
        change F (x+y,0) - k.toFun (q.toFun (x+y)) = _
        rw [e, q.map_add, k.map_add]
        abel,
      fun a x => by
        change X.carrier at x
        change F (X.smul (D.ε a) x,0) - k.toFun (q.toFun (X.smul (D.ε a) x)) =
          E.smul a (F (x,0) - k.toFun (q.toFun x))
        rw [fs, q.map_smul, k.map_smul, D.ε_invol]
        simp only [sub_eq_add_neg, E.smul_add, sn],
      fun x => by
        change X.carrier at x
        have h : F (-X.d x,q.toFun x + Y.d 0) = E.d (F (x,0)) := f.map_d (x,0)
        rw [dz, add_zero] at h
        have e := fa (-X.d x,0) (0,q.toFun x)
        change F (-X.d x+0,0+q.toFun x) = _ at e
        rw [add_zero, zero_add] at e
        rw [e, hk', ← q.map_d] at h
        change F (-X.d x,0) - k.toFun (q.toFun (-X.d x)) =
          E.d (F (x,0) - k.toFun (q.toFun x))
        simp only [sub_eq_add_neg, E.d_add, dn, an q.map_add, an k.map_add, neg_neg]
        rw [← h]
        abel⟩
  obtain ⟨l, hl⟩ := projectiveShift hx E he g
  let L : X.carrier → E.carrier := l.toFun
  have la (x y : X.carrier) : L (x+y) = L x + L y := l.map_add x y
  have ls (a : A) (x : X.carrier) : L (X.smul (D.ε a) x) = E.smul (D.ε a) (L x) :=
    l.map_smul a x
  refine ⟨⟨fun p => L p.1 + k.toFun p.2,
    fun p r => by
      change X.carrier × Y.carrier at p r
      change L (p.1+r.1) + k.toFun (p.2+r.2) = _
      rw [la, k.map_add]
      abel,
    fun a p => by
      change X.carrier × Y.carrier at p
      change L (X.smul (D.ε a) p.1) + k.toFun (Y.smul a p.2) = _
      rw [ls, k.map_smul, E.smul_add]⟩, ?_⟩
  intro ⟨x,y⟩
  have e : F (x,0) - k.toFun (q.toFun x) = E.d (L x) + L (-X.d x) := hl x
  change F (x,y) = E.d (L x + k.toFun y) + (L (-X.d x) + k.toFun (q.toFun x + Y.d y))
  have hxy := fa (x,0) (0,y)
  change F (x+0,0+y) = _ at hxy
  rw [add_zero, zero_add] at hxy
  rw [hxy, hk', E.d_add, k.map_add, eq_add_of_sub_eq e]
  abel

lemma injectiveCone (q : DGMor D X Y) (hx : IsKInjective D X) (hy : IsKInjective D Y) :
    IsKInjective D (coneDG q) := by
  intro E he f
  obtain ⟨k, hk⟩ := injectiveShift hx E he (compDGMor (proj q) f)
  let K : E.carrier → X.carrier := k.toFun
  let F : E.carrier → X.carrier × Y.carrier := f.toFun
  have hK (x : E.carrier) : (F x).1 = -X.d (K x) + K (E.d x) := hk x
  have ka (x y : E.carrier) : K (x+y) = K x + K y := k.map_add x y
  have ks (a : A) (x : E.carrier) : K (E.smul a x) = X.smul a (K x) := by
    have e := k.map_smul a x
    change K (E.smul a x) = X.smul (D.ε (D.ε a)) (K x) at e
    rwa [D.ε_invol] at e
  let g : DGMor D E Y :=
    ⟨fun x => (F x).2 - q.toFun (K x),
      fun x y => by
        have e : (F (x+y)).2 = (F x).2 + (F y).2 := congrArg Prod.snd (f.map_add x y)
        rw [e, ka, q.map_add]
        abel,
      fun a x => by
        have e : (F (E.smul a x)).2 = Y.smul a (F x).2 := congrArg Prod.snd (f.map_smul a x)
        rw [e, ks, q.map_smul]
        simp only [sub_eq_add_neg, Y.smul_add, sn],
      fun x => by
        have e : (F (E.d x)).2 = q.toFun (F x).1 + Y.d (F x).2 := congrArg Prod.snd (f.map_d x)
        rw [hK, q.map_add, an q.map_add, q.map_d] at e
        rw [e]
        simp only [sub_eq_add_neg, Y.d_add, dn]
        abel⟩
  obtain ⟨l, hl⟩ := hy E he g
  refine ⟨⟨fun x => (K x, l.toFun x),
    fun x y => Prod.ext (ka x y) (l.map_add x y),
    fun a x => Prod.ext (by
      change K (E.smul a x) = X.smul (D.ε (D.ε a)) (K x)
      rw [D.ε_invol, ks]) (l.map_smul a x)⟩, ?_⟩
  intro x
  refine Prod.ext (hK x) ?_
  change (F x).2 = (q.toFun (K x) + Y.d (l.toFun x)) + l.toFun (E.d x)
  have e : (F x).2 - q.toFun (K x) = Y.d (l.toFun x) + l.toFun (E.d x) := hl x
  rw [eq_add_of_sub_eq e]
  abel

lemma lift (q : DGMor D X Y) (u : DGMor D P Y) (hp : IsKProjective D P) (hq : IsQuasiIso q) :
    ∃ v : DGMor D P X, Homotopic u (compDGMor q v) := by
  obtain ⟨h, hh⟩ := hp _ hq (compDGMor (incl q) u)
  have e x := congrArg Prod.fst (hh x)
  let v : DGMor D P X :=
    ⟨fun x => (h.toFun x).1, fun x y => congrArg Prod.fst (h.map_add x y),
      fun a x => by simpa [coneDG, D.ε_invol] using congrArg Prod.fst (h.map_smul a x),
      fun x => by
        have ex := e x
        change 0 = -X.d (h.toFun x).1 + (h.toFun (P.d x)).1 at ex
        exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using ex.symm)⟩
  refine ⟨v, ⟨fun x => (h.toFun x).2, fun x y => congrArg Prod.snd (h.map_add x y),
    fun a x => congrArg Prod.snd (h.map_smul a x)⟩, ?_⟩
  intro x
  have ex := congrArg Prod.snd (hh x)
  change u.toFun x = (q.toFun (h.toFun x).1 + Y.d (h.toFun x).2) + (h.toFun (P.d x)).2 at ex
  change u.toFun x - q.toFun (h.toFun x).1 = _
  rw [ex]
  abel

lemma extend (q : DGMor D X Y) (u : DGMor D X P) (hp : IsKInjective D P) (hq : IsQuasiIso q) :
    ∃ v : DGMor D Y P, Homotopic u (compDGMor v q) := by
  let us : DGMor D (shiftDG X) (shiftDG P) :=
    ⟨u.toFun, u.map_add, fun a x => u.map_smul (D.ε a) x,
      fun x => by
        change X.carrier at x
        change u.toFun (-X.d x) = -P.d (u.toFun x)
        rw [an u.map_add, u.map_d]⟩
  let g := compDGMor us (proj q)
  obtain ⟨h, hh⟩ := injectiveShift hp _ hq g
  let H : X.carrier × Y.carrier → P.carrier := h.toFun
  have ha (x y : X.carrier × Y.carrier) : H (x+y) = H x + H y := h.map_add x y
  have hs (a : A) (x : X.carrier) (y : Y.carrier) :
      H (X.smul (D.ε a) x,Y.smul a y) = P.smul a (H (x,y)) := by
    have e := h.map_smul a (x,y)
    change H (X.smul (D.ε a) x,Y.smul a y) = P.smul (D.ε (D.ε a)) (H (x,y)) at e
    rwa [D.ε_invol] at e
  have hd (x : X.carrier) (y : Y.carrier) :
      u.toFun x = -P.d (H (x,y)) + H (-X.d x,q.toFun x + Y.d y) := hh (x,y)
  let v : DGMor D Y P :=
    ⟨fun y => H (0,y),
      fun x y => by
        have e := ha (0,x) (0,y)
        change H (0+0,x+y) = _ at e
        simpa using e,
      fun a y => by simpa using hs a 0 y,
      fun y => by
        have e := hd 0 y
        rw [fz, dz, neg_zero, fz, zero_add] at e
        exact eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans ((add_comm _ _).trans e.symm))⟩
  let k : DGHomotopy D X P :=
    ⟨fun x => -H (x,0), fun x y => by
        have e := ha (x,0) (y,0)
        change H (x+y,0+0) = _ at e
        rw [add_zero] at e
        rw [e, neg_add],
      fun a x => by
        have e := hs (D.ε a) x 0
        rw [D.ε_invol, sz] at e
        change -H (X.smul a x,0) = P.smul (D.ε a) (-H (x,0))
        rw [e, sn]⟩
  refine ⟨v, k, ?_⟩
  intro x
  have e := hd x 0
  rw [dz, add_zero] at e
  rw [show (-X.d x,q.toFun x) = ((-X.d x,0) : X.carrier × Y.carrier) + (0,q.toFun x) by simp,
    ha, show ((-X.d x,0) : X.carrier × Y.carrier) = -(X.d x,0) by simp, an ha] at e
  change u.toFun x - H (0,q.toFun x) = P.d (-H (x,0)) + -H (X.d x,0)
  rw [e, dn]
  abel

lemma collapse {n : Nat} (h : HasKProjConeLen D X n) : IsKProjective D X := by
  induction h with
  | base hp => exact hp
  | cone q _ _ hx hy => exact projectiveCone q hx hy

lemma freeProjective (R : Type) [CommRing R] : IsKProjective (ringDGA R) (freeDG R) := by
  intro E he f
  have hf : E.d (f.toFun (1 : R)) = 0 := by
    have e := (f.map_d (1 : R)).symm
    change E.d (f.toFun (1 : R)) = f.toFun 0 at e
    rw [fz] at e
    exact e
  obtain ⟨y, hy⟩ := he _ hf
  refine ⟨⟨fun x => E.smul x y, fun x z => E.add_smul x z y, ?_⟩, ?_⟩
  · intro a x
    exact E.mul_smul a x y
  · intro x
    change R at x
    let F : R → E.carrier := f.toFun
    have e : F (x * 1) = E.smul x (F 1) := f.map_smul x (1 : R)
    change f.toFun x = E.d (E.smul x y) + E.smul 0 y
    rw [mul_one] at e
    rw [E.d_smul]
    change f.toFun x = E.smul 0 y + E.smul x (E.d y) + E.smul 0 y
    rw [zs, zero_add, add_zero, hy]
    exact e

lemma koszulLength (R : Type) [CommRing R] (fs : List R) :
    HasKProjConeLen (ringDGA R) (koszulDG R fs) fs.length := by
  induction fs with
  | nil => exact .base (freeProjective R)
  | cons f fs h => exact .cone (smulEndo f _) h h

end OMA.P_mo_280285

open OMA.P_mo_280285

theorem OMA.solution : type_of% @OMA.S_mo_280285.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A inst D P Q q hp hq
    exact ⟨projectiveShift hp, projectiveCone q hp hq⟩
  · intro A inst D P Q q hp hq
    exact ⟨injectiveShift hp, injectiveCone q hp hq⟩
  · intro A inst D P X Y q u hp hq
    exact lift q u hp hq
  · intro A inst D P X Y q u hp hq
    exact extend q u hp hq
  · intro A inst D M n h
    exact collapse h
  · intro R inst fs
    exact ⟨koszulLength R fs, collapse (koszulLength R fs)⟩
  · intro R inst f hf z hz
    apply hf
    have e := congrArg Prod.snd hz
    let x : R := z.1
    change f * x + 0 = (0 : R) at e
    simpa using e
