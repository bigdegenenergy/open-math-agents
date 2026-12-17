import OMAStatements.S_mo_239173
import Mathlib

open OMA.S_mo_239173

namespace OMA.P_mo_239173

instance instZ (A : AbGroup) : Zero A.Carrier := ⟨A.zero⟩
instance instAd (A : AbGroup) : Add A.Carrier := ⟨A.add⟩
instance instNg (A : AbGroup) : Neg A.Carrier := ⟨A.neg⟩

instance instACG (A : AbGroup) : AddCommGroup A.Carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  add_comm := A.add_comm
  neg_add_cancel := A.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] lemma ab_add (A : AbGroup) (x y : A.Carrier) : A.add x y = x + y := rfl
@[simp] lemma ab_zero (A : AbGroup) : A.zero = (0 : A.Carrier) := rfl
@[simp] lemma ab_neg (A : AbGroup) (x : A.Carrier) : A.neg x = -x := rfl
@[simp] lemma ab_sub (A : AbGroup) (x y : A.Carrier) : abSub A x y = x - y :=
  (sub_eq_add_neg x y).symm

def hm {A B : AbGroup} (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

@[simp] lemma hm_map_add {A B : AbGroup} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y
@[simp] lemma hm_map_zero {A B : AbGroup} (f : AbHom A B) :
    f.toFun 0 = 0 := (hm f).map_zero
@[simp] lemma hm_map_neg {A B : AbGroup} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (-x) = -f.toFun x := (hm f).map_neg x
@[simp] lemma hm_map_sub {A B : AbGroup} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := (hm f).map_sub x y

@[simp] lemma dd (C : ChainComplex) (n : Nat) (x : (C.grp (n + 2)).Carrier) :
    (C.d n).toFun ((C.d (n + 1)).toFun x) = 0 := C.d_comp_d n x

lemma cm_comm {C D : ChainComplex} (φ : ChainMap C D) (n : Nat) (x : (C.grp (n + 1)).Carrier) :
    (D.d n).toFun ((φ.f (n + 1)).toFun x) = (φ.f n).toFun ((C.d n).toFun x) := φ.comm n x

lemma homol_rel_eqv (C : ChainComplex) (n : Nat) (z₁ z₂ : Cycle C n)
    (h : Relation.EqvGen (Homologous C n) z₁ z₂) : Homologous C n z₁ z₂ := by
  induction h with
  | rel x y hxy => exact hxy
  | refl x => exact ⟨0, by simp⟩
  | symm x y _ ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨-b, by simp only [hm_map_neg, hb, ab_sub, neg_sub]⟩
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨b1, hb1⟩ := ih1
    obtain ⟨b2, hb2⟩ := ih2
    exact ⟨b1 + b2, by simp only [hm_map_add, hb1, hb2, ab_sub]; abel⟩

lemma homol_eq_iff (C : ChainComplex) (n : Nat) (z₁ z₂ : Cycle C n) :
    (Quot.mk (Homologous C n) z₁ : (homologyAb C n).Carrier) = Quot.mk (Homologous C n) z₂ ↔
      ∃ b, (C.d n).toFun b = z₁.1 - z₂.1 := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := homol_rel_eqv C n z₁ z₂ (Quot.eqvGen_exact h)
    exact ⟨b, by rw [hb]; simp⟩
  · intro ⟨b, hb⟩
    exact Quot.sound ⟨b, by rw [hb]; simp⟩

lemma homol_zero_def (C : ChainComplex) (n : Nat) :
    (homologyAb C n).zero = Quot.mk (Homologous C n) ⟨0, by
      cases n with
      | zero => trivial
      | succ k => exact hm_map_zero (C.d k)⟩ := rfl

lemma isCycle_d (C : ChainComplex) (n : Nat) (x : (C.grp (n + 1)).Carrier) :
    isCycle C n ((C.d n).toFun x) := by
  cases n with
  | zero => trivial
  | succ k => exact dd C k x

lemma isCycle_of_inj {C D : ChainComplex} (φ : ChainMap C D)
    (hinj : ∀ m x, (φ.f m).toFun x = 0 → x = 0) (n : Nat) (x : (C.grp n).Carrier)
    (h : isCycle D n ((φ.f n).toFun x)) : isCycle C n x := by
  cases n with
  | zero => trivial
  | succ k =>
    apply hinj k
    have h' : (D.d k).toFun ((φ.f (k + 1)).toFun x) = 0 := h
    rw [cm_comm] at h'
    exact h'

lemma isCycle_sub (C : ChainComplex) (n : Nat) (x y : (C.grp n).Carrier)
    (hx : isCycle C n x) (hy : isCycle C n y) : isCycle C n (x - y) := by
  cases n with
  | zero => trivial
  | succ k =>
    have hx' : (C.d k).toFun x = 0 := hx
    have hy' : (C.d k).toFun y = 0 := hy
    show (C.d k).toFun (x - y) = 0
    rw [hm_map_sub, hx', hy', sub_zero]

lemma isCycle_add (C : ChainComplex) (n : Nat) (x y : (C.grp n).Carrier)
    (hx : isCycle C n x) (hy : isCycle C n y) : isCycle C n (x + y) := by
  cases n with
  | zero => trivial
  | succ k =>
    have hx' : (C.d k).toFun x = 0 := hx
    have hy' : (C.d k).toFun y = 0 := hy
    show (C.d k).toFun (x + y) = 0
    rw [hm_map_add, hx', hy', add_zero]

lemma isCycle_neg (C : ChainComplex) (n : Nat) (x : (C.grp n).Carrier)
    (hx : isCycle C n x) : isCycle C n (-x) := by
  cases n with
  | zero => trivial
  | succ k =>
    have hx' : (C.d k).toFun x = 0 := hx
    show (C.d k).toFun (-x) = 0
    rw [hm_map_neg, hx', neg_zero]

section Abstract

variable {K P Q M : ChainComplex} (a : ChainMap K P) (b : ChainMap K Q)
  (c : ChainMap P M) (e : ChainMap Q M)

structure SESHyp : Prop where
  sq : ∀ n k, (c.f n).toFun ((a.f n).toFun k) = (e.f n).toFun ((b.f n).toFun k)
  inj : ∀ n k, (a.f n).toFun k = 0 → k = 0
  mid : ∀ n u v, (c.f n).toFun u + (e.f n).toFun v = 0 →
    ∃ k, (a.f n).toFun k = u ∧ (b.f n).toFun k = -v
  surj : ∀ n w, ∃ u v, (c.f n).toFun u + (e.f n).toFun v = w

variable {a b c e}

lemma key (H : SESHyp a b c e) (n : Nat) (u u' : (P.grp (n + 1)).Carrier)
    (v v' : (Q.grp (n + 1)).Carrier) (m : (M.grp (n + 2)).Carrier) (k k' : (K.grp n).Carrier)
    (hw : (c.f (n + 1)).toFun u + (e.f (n + 1)).toFun v
        - ((c.f (n + 1)).toFun u' + (e.f (n + 1)).toFun v') = (M.d (n + 1)).toFun m)
    (hk : (a.f n).toFun k = (P.d n).toFun u) (hk2 : (b.f n).toFun k = -(Q.d n).toFun v)
    (hk' : (a.f n).toFun k' = (P.d n).toFun u') (hk2' : (b.f n).toFun k' = -(Q.d n).toFun v') :
    ∃ κ, (K.d n).toFun κ = k - k' := by
  obtain ⟨μ, ν, hm⟩ := H.surj (n + 2) m
  have h0 : (c.f (n + 1)).toFun (u - u' - (P.d (n + 1)).toFun μ)
      + (e.f (n + 1)).toFun (v - v' - (Q.d (n + 1)).toFun ν) = 0 := by
    simp only [hm_map_sub]
    rw [← cm_comm c, ← cm_comm e]
    have : (M.d (n + 1)).toFun m = (M.d (n + 1)).toFun ((c.f (n + 2)).toFun μ)
        + (M.d (n + 1)).toFun ((e.f (n + 2)).toFun ν) := by rw [← hm, hm_map_add]
    rw [← sub_eq_zero]
    calc _ = ((c.f (n + 1)).toFun u + (e.f (n + 1)).toFun v
        - ((c.f (n + 1)).toFun u' + (e.f (n + 1)).toFun v')) -
          ((M.d (n + 1)).toFun ((c.f (n + 2)).toFun μ)
        + (M.d (n + 1)).toFun ((e.f (n + 2)).toFun ν)) := by abel
      _ = 0 := by rw [hw, this, sub_self]
  obtain ⟨κ, hκ1, _⟩ := H.mid (n + 1) _ _ h0
  refine ⟨κ, ?_⟩
  rw [← sub_eq_zero]
  apply H.inj n
  rw [hm_map_sub, hm_map_sub, ← cm_comm a, hκ1, hk, hk']
  simp only [hm_map_sub, dd]
  abel

end Abstract

section Conn

variable {K P Q M : ChainComplex} {a : ChainMap K P} {b : ChainMap K Q}
  {c : ChainMap P M} {e : ChainMap Q M}

noncomputable def lu (H : SESHyp a b c e) (n : Nat) (w : (M.grp (n + 1)).Carrier) :
    (P.grp (n + 1)).Carrier := Classical.choose (H.surj (n + 1) w)

noncomputable def lv (H : SESHyp a b c e) (n : Nat) (w : (M.grp (n + 1)).Carrier) :
    (Q.grp (n + 1)).Carrier := Classical.choose (Classical.choose_spec (H.surj (n + 1) w))

lemma luv (H : SESHyp a b c e) (n : Nat) (w : (M.grp (n + 1)).Carrier) :
    (c.f (n + 1)).toFun (lu H n w) + (e.f (n + 1)).toFun (lv H n w) = w :=
  Classical.choose_spec (Classical.choose_spec (H.surj (n + 1) w))

lemma dsum_zero (H : SESHyp a b c e) (n : Nat) (u : (P.grp (n + 1)).Carrier)
    (v : (Q.grp (n + 1)).Carrier)
    (hw : isCycle M (n + 1) ((c.f (n + 1)).toFun u + (e.f (n + 1)).toFun v)) :
    (c.f n).toFun ((P.d n).toFun u) + (e.f n).toFun ((Q.d n).toFun v) = 0 := by
  have hw' : (M.d n).toFun ((c.f (n + 1)).toFun u + (e.f (n + 1)).toFun v) = 0 := hw
  rw [hm_map_add, cm_comm, cm_comm] at hw'
  exact hw'

lemma luv_cyc (H : SESHyp a b c e) (n : Nat) (w : (M.grp (n + 1)).Carrier)
    (hw : isCycle M (n + 1) w) :
    isCycle M (n + 1) ((c.f (n + 1)).toFun (lu H n w) + (e.f (n + 1)).toFun (lv H n w)) := by
  rw [luv]; exact hw

noncomputable def lk (H : SESHyp a b c e) (n : Nat) (w : (M.grp (n + 1)).Carrier)
    (hw : isCycle M (n + 1) w) : (K.grp n).Carrier :=
  Classical.choose (H.mid n _ _ (dsum_zero H n _ _ (luv_cyc H n w hw)))

lemma lk_spec (H : SESHyp a b c e) (n : Nat) (w : (M.grp (n + 1)).Carrier)
    (hw : isCycle M (n + 1) w) :
    (a.f n).toFun (lk H n w hw) = (P.d n).toFun (lu H n w) ∧
    (b.f n).toFun (lk H n w hw) = -(Q.d n).toFun (lv H n w) :=
  Classical.choose_spec (H.mid n _ _ (dsum_zero H n _ _ (luv_cyc H n w hw)))

lemma lk_cyc (H : SESHyp a b c e) (n : Nat) (w : (M.grp (n + 1)).Carrier)
    (hw : isCycle M (n + 1) w) : isCycle K n (lk H n w hw) :=
  isCycle_of_inj a H.inj n _ (by rw [(lk_spec H n w hw).1]; exact isCycle_d P n _)

/-- any valid lift data gives a homologous result -/
lemma lk_indep (H : SESHyp a b c e) (n : Nat) (w w' : (M.grp (n + 1)).Carrier)
    (hw : isCycle M (n + 1) w) (m : (M.grp (n + 2)).Carrier)
    (u' : (P.grp (n + 1)).Carrier) (v' : (Q.grp (n + 1)).Carrier) (k' : (K.grp n).Carrier)
    (huv : (c.f (n + 1)).toFun u' + (e.f (n + 1)).toFun v' = w')
    (hm : w - w' = (M.d (n + 1)).toFun m)
    (hk' : (a.f n).toFun k' = (P.d n).toFun u') (hk2' : (b.f n).toFun k' = -(Q.d n).toFun v') :
    ∃ κ, (K.d n).toFun κ = lk H n w hw - k' :=
  key H n _ u' _ v' m _ k' (by rw [luv, huv, hm]) (lk_spec H n w hw).1 (lk_spec H n w hw).2 hk' hk2'

noncomputable def connMap (H : SESHyp a b c e) (n : Nat) :
    AbHom (homologyAb M (n + 1)) (homologyAb K n) where
  toFun := Quot.lift (fun z => Quot.mk (Homologous K n) ⟨lk H n z.1 z.2, lk_cyc H n z.1 z.2⟩)
    (fun z₁ z₂ ⟨m, hm⟩ => by
      apply (homol_eq_iff K n _ _).2
      exact lk_indep H n z₁.1 z₂.1 z₁.2 m _ _ _ (luv H n z₂.1) (by rw [hm]; simp)
        (lk_spec H n z₂.1 z₂.2).1 (lk_spec H n z₂.1 z₂.2).2)
  map_add x y := by
    induction x using Quot.ind with | _ z₁ =>
    induction y using Quot.ind with | _ z₂ =>
    show Quot.mk (Homologous K n) ⟨lk H n (z₁.1 + z₂.1) _, _⟩ =
      Quot.mk (Homologous K n) ⟨lk H n z₁.1 z₁.2 + lk H n z₂.1 z₂.2, _⟩
    apply (homol_eq_iff K n _ _).2
    refine lk_indep H n _ (z₁.1 + z₂.1) (isCycle_add M (n + 1) _ _ z₁.2 z₂.2) 0
      (lu H n z₁.1 + lu H n z₂.1) (lv H n z₁.1 + lv H n z₂.1) _ ?_
      (by simp) ?_ ?_
    · simp only [hm_map_add]
      calc _ = ((c.f (n + 1)).toFun (lu H n z₁.1) + (e.f (n + 1)).toFun (lv H n z₁.1)) +
          ((c.f (n + 1)).toFun (lu H n z₂.1) + (e.f (n + 1)).toFun (lv H n z₂.1)) := by abel
        _ = _ := by rw [luv, luv]
    · rw [hm_map_add, hm_map_add, (lk_spec H n z₁.1 z₁.2).1, (lk_spec H n z₂.1 z₂.2).1]
    · rw [hm_map_add, hm_map_add, (lk_spec H n z₁.1 z₁.2).2, (lk_spec H n z₂.1 z₂.2).2]; abel

lemma connMap_mk (H : SESHyp a b c e) (n : Nat) (z : Cycle M (n + 1)) :
    (connMap H n).toFun (Quot.mk _ z) = Quot.mk (Homologous K n) ⟨lk H n z.1 z.2, lk_cyc H n z.1 z.2⟩ :=
  rfl

/-- Exactness conclusions, in the shape of `IsMayerVietorisLES`. -/
def AbsLES (a : ChainMap K P) (b : ChainMap K Q) (c : ChainMap P M) (e : ChainMap Q M)
    (conn : ∀ n : Nat, AbHom (homologyAb M (n + 1)) (homologyAb K n)) : Prop :=
  (∀ n : Nat, ∀ p : (prodAb (homologyAb P n) (homologyAb Q n)).Carrier,
    (homologyAb M n).add ((inducedHomologyHom c n).toFun p.1) ((inducedHomologyHom e n).toFun p.2)
      = (homologyAb M n).zero ↔
    ∃ x, ((inducedHomologyHom a n).toFun x, (homologyAb Q n).neg ((inducedHomologyHom b n).toFun x))
      = p) ∧
  (∀ n : Nat, ∀ w : (homologyAb M (n + 1)).Carrier,
    (conn n).toFun w = (homologyAb K n).zero ↔
    ∃ p : (prodAb (homologyAb P (n + 1)) (homologyAb Q (n + 1))).Carrier,
      (homologyAb M (n + 1)).add ((inducedHomologyHom c (n + 1)).toFun p.1)
        ((inducedHomologyHom e (n + 1)).toFun p.2) = w) ∧
  (∀ n : Nat, ∀ x : (homologyAb K n).Carrier,
    ((inducedHomologyHom a n).toFun x, (homologyAb Q n).neg ((inducedHomologyHom b n).toFun x))
      = (prodAb (homologyAb P n) (homologyAb Q n)).zero ↔
    ∃ w, (conn n).toFun w = x) ∧
  (∀ w : (homologyAb M 0).Carrier,
    ∃ p : (prodAb (homologyAb P 0) (homologyAb Q 0)).Carrier,
      (homologyAb M 0).add ((inducedHomologyHom c 0).toFun p.1)
        ((inducedHomologyHom e 0).toFun p.2) = w)

lemma zero_iff (C : ChainComplex) (n : Nat) (z : Cycle C n) :
    (Quot.mk (Homologous C n) z : (homologyAb C n).Carrier) = (homologyAb C n).zero ↔
      ∃ b, (C.d n).toFun b = z.1 := by
  rw [homol_zero_def, homol_eq_iff]; simp

lemma bd_eq_zero (C : ChainComplex) (n : Nat) (z : Cycle C n) (b : (C.grp (n + 1)).Carrier)
    (h : (C.d n).toFun b = z.1) :
    (Quot.mk (Homologous C n) z : (homologyAb C n).Carrier) = (homologyAb C n).zero :=
  (zero_iff C n z).2 ⟨b, h⟩

theorem abs_les (H : SESHyp a b c e) : AbsLES a b c e (connMap H) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- exactness at H(P) ⊕ H(Q)
    intro n p
    obtain ⟨p1, p2⟩ := p
    induction p1 using Quot.ind with | _ zu =>
    induction p2 using Quot.ind with | _ zv =>
    constructor
    · intro h
      obtain ⟨m, hm⟩ := (zero_iff M n _).1 h
      obtain ⟨μ, ν, hμν⟩ := H.surj (n + 1) m
      have h0 : (c.f n).toFun (zu.1 - (P.d n).toFun μ) + (e.f n).toFun (zv.1 - (Q.d n).toFun ν) = 0 := by
        have hm' : (c.f n).toFun zu.1 + (e.f n).toFun zv.1 = (M.d n).toFun m := hm.symm
        rw [hm_map_sub, hm_map_sub, ← cm_comm c, ← cm_comm e]
        rw [← hμν, hm_map_add, ← sub_eq_zero] at hm'
        calc _ = (c.f n).toFun zu.1 + (e.f n).toFun zv.1 - ((M.d n).toFun ((c.f (n + 1)).toFun μ)
            + (M.d n).toFun ((e.f (n + 1)).toFun ν)) := by abel
          _ = 0 := hm'
      obtain ⟨k, hk1, hk2⟩ := H.mid n _ _ h0
      have hkc : isCycle K n k := isCycle_of_inj a H.inj n k (by
        rw [hk1]; exact isCycle_sub P n _ _ zu.2 (isCycle_d P n μ))
      refine ⟨Quot.mk _ ⟨k, hkc⟩, ?_⟩
      apply Prod.ext
      · show Quot.mk (Homologous P n) ⟨(a.f n).toFun k, _⟩ = Quot.mk (Homologous P n) zu
        apply (homol_eq_iff P n _ _).2
        refine ⟨-μ, ?_⟩
        show _ = (a.f n).toFun k - zu.1
        rw [hk1]; simp
      · show Quot.mk (Homologous Q n) ⟨-(b.f n).toFun k, _⟩ = Quot.mk (Homologous Q n) zv
        apply (homol_eq_iff Q n _ _).2
        refine ⟨-ν, ?_⟩
        show _ = -(b.f n).toFun k - zv.1
        rw [hk2]; simp
    · rintro ⟨x, hx⟩
      rw [← hx]
      induction x using Quot.ind with | _ zk =>
      show Quot.mk (Homologous M n) ⟨(c.f n).toFun ((a.f n).toFun zk.1) +
          (e.f n).toFun (-(b.f n).toFun zk.1), _⟩ = _
      apply bd_eq_zero M n _ 0
      simp [H.sq]
  · -- exactness at H(M)
    intro n w
    induction w using Quot.ind with | _ zw =>
    constructor
    · intro h
      rw [connMap_mk] at h
      obtain ⟨κ, hκ⟩ := (zero_iff K n _).1 h
      obtain ⟨hk1, hk2⟩ := lk_spec H n zw.1 zw.2
      have hc1 : isCycle P (n + 1) (lu H n zw.1 - (a.f (n + 1)).toFun κ) := by
        show (P.d n).toFun _ = 0
        rw [hm_map_sub, cm_comm, hκ, hk1, sub_self]
      have hc2 : isCycle Q (n + 1) (lv H n zw.1 + (b.f (n + 1)).toFun κ) := by
        show (Q.d n).toFun _ = 0
        rw [hm_map_add, cm_comm, hκ, hk2]; abel
      refine ⟨(Quot.mk _ ⟨_, hc1⟩, Quot.mk _ ⟨_, hc2⟩), ?_⟩
      show Quot.mk (Homologous M (n + 1)) ⟨(c.f (n + 1)).toFun (lu H n zw.1 - (a.f (n + 1)).toFun κ) +
          (e.f (n + 1)).toFun (lv H n zw.1 + (b.f (n + 1)).toFun κ), _⟩ = _
      congr 1
      apply Subtype.ext
      show (c.f (n + 1)).toFun (lu H n zw.1 - (a.f (n + 1)).toFun κ) +
          (e.f (n + 1)).toFun (lv H n zw.1 + (b.f (n + 1)).toFun κ) = zw.1
      simp only [hm_map_sub, hm_map_add, H.sq]
      calc _ = (c.f (n + 1)).toFun (lu H n zw.1) + (e.f (n + 1)).toFun (lv H n zw.1) := by abel
        _ = zw.1 := luv H n zw.1
    · rintro ⟨⟨p1, p2⟩, hp⟩
      rw [← hp]
      induction p1 using Quot.ind with | _ zu =>
      induction p2 using Quot.ind with | _ zv =>
      show (connMap H n).toFun (Quot.mk _ ⟨(c.f (n + 1)).toFun zu.1 + (e.f (n + 1)).toFun zv.1, _⟩) = _
      rw [connMap_mk]
      have hu : (P.d n).toFun zu.1 = 0 := zu.2
      have hv : (Q.d n).toFun zv.1 = 0 := zv.2
      obtain ⟨κ, hκ⟩ := lk_indep H n ((c.f (n + 1)).toFun zu.1 + (e.f (n + 1)).toFun zv.1)
        ((c.f (n + 1)).toFun zu.1 + (e.f (n + 1)).toFun zv.1)
        (isCycle_add M (n + 1) _ _ (by
              show (M.d n).toFun ((c.f (n + 1)).toFun zu.1) = 0
              rw [cm_comm, hu, hm_map_zero])
          (by show (M.d n).toFun ((e.f (n + 1)).toFun zv.1) = 0
              rw [cm_comm, hv, hm_map_zero])) 0
        zu.1 zv.1 0 rfl (by simp)
        (by rw [hu, hm_map_zero]) (by rw [hv, hm_map_zero, neg_zero])
      exact bd_eq_zero K n _ κ (by rw [hκ, sub_zero])
  · -- exactness at H(K)
    intro n x
    induction x using Quot.ind with | _ zk =>
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      obtain ⟨u, hu⟩ := (zero_iff P n _).1 h1
      obtain ⟨v, hv⟩ := (zero_iff Q n ⟨-(b.f n).toFun zk.1, _⟩).1 h2
      have hcyc : isCycle M (n + 1) ((c.f (n + 1)).toFun u + (e.f (n + 1)).toFun v) := by
        show (M.d n).toFun _ = 0
        rw [hm_map_add, cm_comm, cm_comm, hu, hv]
        simp only [hm_map_neg, H.sq]; abel
      refine ⟨Quot.mk _ ⟨_, hcyc⟩, ?_⟩
      rw [connMap_mk]
      apply (homol_eq_iff K n _ _).2
      exact lk_indep H n _ _ hcyc 0 u v zk.1 rfl (by simp) hu.symm (by rw [hv, neg_neg])
    · rintro ⟨w, hw⟩
      rw [← hw]
      induction w using Quot.ind with | _ zw =>
      rw [connMap_mk]
      obtain ⟨hk1, hk2⟩ := lk_spec H n zw.1 zw.2
      apply Prod.ext
      · exact bd_eq_zero P n _ (lu H n zw.1) hk1.symm
      · show Quot.mk (Homologous Q n) ⟨-(b.f n).toFun (lk H n zw.1 zw.2), _⟩ = _
        exact bd_eq_zero Q n _ (lv H n zw.1) (by
          show _ = -(b.f n).toFun (lk H n zw.1 zw.2); rw [hk2, neg_neg])
  · intro w
    induction w using Quot.ind with | _ zw =>
    obtain ⟨u, v, huv⟩ := H.surj 0 zw.1
    refine ⟨(Quot.mk _ ⟨u, trivial⟩, Quot.mk _ ⟨v, trivial⟩), ?_⟩
    show Quot.mk (Homologous M 0) ⟨(c.f 0).toFun u + (e.f 0).toFun v, _⟩ = _
    congr 1
    exact Subtype.ext huv

end Conn

section FC

variable {α β : Type} [DecidableEq α] [DecidableEq β] {A : AbGroup}

def coeff (x : (freeChainAb α A).Carrier) (s : α) : A.Carrier :=
  Quot.lift (fun l => listCoeff A l s) (fun _ _ h => h s) x

def mkc (l : List (α × A.Carrier)) : (freeChainAb α A).Carrier := Quot.mk (listEq A) l

lemma mkc_surj (x : (freeChainAb α A).Carrier) : ∃ l, mkc l = x := Quot.exists_rep x

lemma coeff_mkc (l : List (α × A.Carrier)) (s : α) : coeff (mkc l) s = listCoeff A l s := rfl

lemma coeff_mk (l : List (α × A.Carrier)) (s : α) :
    coeff (Quot.mk (listEq A) l : (freeChainAb α A).Carrier) s = listCoeff A l s := rfl

lemma listCoeff_cons (p : α × A.Carrier) (l : List (α × A.Carrier)) (s : α) :
    listCoeff A (p :: l) s = if p.1 = s then p.2 + listCoeff A l s else listCoeff A l s := rfl

lemma listCoeff_nil (s : α) : listCoeff A ([] : List (α × A.Carrier)) s = 0 := rfl

lemma fc_ext (x y : (freeChainAb α A).Carrier) (h : ∀ s, coeff x s = coeff y s) : x = y := by
  induction x using Quot.ind with | _ l₁ =>
  induction y using Quot.ind with | _ l₂ =>
  exact Quot.sound h

lemma listCoeff_append (l₁ l₂ : List (α × A.Carrier)) (s : α) :
    listCoeff A (l₁ ++ l₂) s = listCoeff A l₁ s + listCoeff A l₂ s := by
  induction l₁ with
  | nil => simp [listCoeff_nil]
  | cons p t ih =>
    rw [List.cons_append, listCoeff_cons, listCoeff_cons, ih]
    split_ifs <;> abel

lemma listCoeff_negmap (l : List (α × A.Carrier)) (s : α) :
    listCoeff A (l.map (fun p => (p.1, A.neg p.2))) s = -listCoeff A l s := by
  induction l with
  | nil => simp [listCoeff_nil]
  | cons p t ih =>
    rw [List.map_cons, listCoeff_cons, listCoeff_cons, ih]
    split_ifs <;> simp [add_comm]

@[simp] lemma coeff_add (x y : (freeChainAb α A).Carrier) (s : α) :
    coeff (x + y) s = coeff x s + coeff y s := by
  induction x using Quot.ind with | _ l₁ =>
  induction y using Quot.ind with | _ l₂ =>
  exact listCoeff_append l₁ l₂ s

@[simp] lemma coeff_neg (x : (freeChainAb α A).Carrier) (s : α) :
    coeff (-x) s = -coeff x s := by
  induction x using Quot.ind with | _ l =>
  exact listCoeff_negmap l s

@[simp] lemma coeff_zero (s : α) : coeff (0 : (freeChainAb α A).Carrier) s = 0 := rfl

@[simp] lemma coeff_sub (x y : (freeChainAb α A).Carrier) (s : α) :
    coeff (x - y) s = coeff x s - coeff y s := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, sub_eq_add_neg]

lemma mapFC_mk (f : α → β) (l : List (α × A.Carrier)) :
    (mapFreeChain A f).toFun (Quot.mk (listEq A) l) =
      Quot.mk (listEq A) (l.map (fun p => (f p.1, p.2))) := rfl

lemma mapFC_comp {γ : Type} [DecidableEq γ] (f : α → β) (g : β → γ) (x : (freeChainAb α A).Carrier) :
    (mapFreeChain A g).toFun ((mapFreeChain A f).toFun x) = (mapFreeChain A (fun a => g (f a))).toFun x := by
  induction x using Quot.ind with | _ l =>
  rw [mapFC_mk, mapFC_mk, mapFC_mk, List.map_map]
  rfl

lemma mapFC_congr (f g : α → β) (hfg : ∀ a, f a = g a) (x : (freeChainAb α A).Carrier) :
    (mapFreeChain A f).toFun x = (mapFreeChain A g).toFun x := by
  have : f = g := funext hfg
  subst this; rfl

lemma coeff_map_inj (f : α → β) (hf : Function.Injective f) (x : (freeChainAb α A).Carrier) (s : α) :
    coeff ((mapFreeChain A f).toFun x) (f s) = coeff x s := by
  induction x using Quot.ind with | _ l =>
  rw [mapFC_mk, coeff_mk, coeff_mk]
  induction l with
  | nil => rfl
  | cons p t ih =>
    rw [List.map_cons, listCoeff_cons, listCoeff_cons, ih]
    simp only [hf.eq_iff]

lemma coeff_map_not (f : α → β) (t : β) (ht : ∀ s, f s ≠ t) (x : (freeChainAb α A).Carrier) :
    coeff ((mapFreeChain A f).toFun x) t = 0 := by
  induction x using Quot.ind with | _ l =>
  rw [mapFC_mk, coeff_mk]
  induction l with
  | nil => rfl
  | cons p tl ih =>
    rw [List.map_cons, listCoeff_cons, ih]
    simp [ht p.1]

def pull (g : β → Option α) (l : List (β × A.Carrier)) : List (α × A.Carrier) :=
  l.filterMap (fun p => (g p.1).map (fun s => (s, p.2)))

lemma listCoeff_pull (f : α → β) (g : β → Option α) (hg : ∀ τ s, g τ = some s → f s = τ)
    (l : List (β × A.Carrier)) (s : α) :
    listCoeff A (pull g l) s = if g (f s) = some s then listCoeff A l (f s) else 0 := by
  induction l with
  | nil => simp [pull, listCoeff_nil]
  | cons p t ih =>
    rcases hgp : g p.1 with _ | s'
    · have : pull g (p :: t) = pull g t := by simp [pull, hgp]
      rw [this, ih, listCoeff_cons]
      by_cases h1 : g (f s) = some s
      · have h2 : p.1 ≠ f s := by
          intro h; rw [h] at hgp; rw [hgp] at h1; cases h1
        simp [h1, h2]
      · simp [h1]
    · have hfs : f s' = p.1 := hg _ _ hgp
      have : pull g (p :: t) = (s', p.2) :: pull g t := by simp [pull, hgp]
      rw [this, listCoeff_cons, ih, listCoeff_cons]
      by_cases hss : s' = s
      · subst hss
        have h1 : g (f s') = some s' := by rw [hfs]; exact hgp
        simp [hgp, hfs]
      · by_cases h1 : g (f s) = some s
        · have h2 : p.1 ≠ f s := by
            intro h; rw [h] at hgp; rw [hgp] at h1; cases h1; exact hss rfl
          simp [hss, h1, h2]
        · simp [hss, h1]

lemma fc_ses {SI SU SV SG : Type} [DecidableEq SI] [DecidableEq SU] [DecidableEq SV] [DecidableEq SG]
    (iL : SI → SU) (iR : SI → SV) (kU : SU → SG) (kV : SV → SG)
    (hiL : Function.Injective iL) (hiR : Function.Injective iR)
    (hkU : Function.Injective kU) (hkV : Function.Injective kV)
    (hcomp : ∀ ρ, kU (iL ρ) = kV (iR ρ))
    (hF2 : ∀ τ, (∃ σ, kU σ = τ) ∨ ∃ σ, kV σ = τ)
    (hF3 : ∀ σU σV, kU σU = kV σV → ∃ ρ, iL ρ = σU ∧ iR ρ = σV) :
    (∀ k : (freeChainAb SI A).Carrier, (mapFreeChain A kU).toFun ((mapFreeChain A iL).toFun k) =
        (mapFreeChain A kV).toFun ((mapFreeChain A iR).toFun k)) ∧
    (∀ k : (freeChainAb SI A).Carrier, (mapFreeChain A iL).toFun k = 0 → k = 0) ∧
    (∀ (u : (freeChainAb SU A).Carrier) (v : (freeChainAb SV A).Carrier),
        (mapFreeChain A kU).toFun u + (mapFreeChain A kV).toFun v = 0 →
        ∃ k, (mapFreeChain A iL).toFun k = u ∧ (mapFreeChain A iR).toFun k = -v) ∧
    (∀ w : (freeChainAb SG A).Carrier, ∃ u v,
        (mapFreeChain A kU).toFun u + (mapFreeChain A kV).toFun v = w) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    rw [mapFC_comp, mapFC_comp]
    exact mapFC_congr _ _ hcomp k
  · intro k hk
    apply fc_ext
    intro s
    rw [← coeff_map_inj iL hiL k s, hk]; rfl
  · intro u v huv
    have hc : ∀ τ, coeff ((mapFreeChain A kU).toFun u) τ + coeff ((mapFreeChain A kV).toFun v) τ = 0 := by
      intro τ; rw [← coeff_add, huv]; rfl
    obtain ⟨lu, rfl⟩ := mkc_surj u
    let gI : SU → Option SI := fun σ => if h : ∃ ρ, iL ρ = σ then some (Classical.choose h) else none
    have hg : ∀ σ ρ, gI σ = some ρ → iL ρ = σ := by
      intro σ ρ h
      simp only [gI] at h
      split_ifs at h with h1
      · cases h; exact Classical.choose_spec h1
    have hgi : ∀ ρ, gI (iL ρ) = some ρ := by
      intro ρ
      have h1 : ∃ ρ', iL ρ' = iL ρ := ⟨ρ, rfl⟩
      simp only [gI, dif_pos h1]
      exact congrArg some (hiL (Classical.choose_spec h1))
    have hku : ∀ ρ, coeff (mkc (pull gI lu) : (freeChainAb SI A).Carrier) ρ =
        coeff (mkc lu : (freeChainAb SU A).Carrier) (iL ρ) := by
      intro ρ
      rw [coeff_mkc, listCoeff_pull iL gI hg, if_pos (hgi ρ)]; rfl
    refine ⟨mkc (pull gI lu), ?_, ?_⟩
    · apply fc_ext
      intro σ
      by_cases hσ : ∃ ρ, iL ρ = σ
      · obtain ⟨ρ, rfl⟩ := hσ
        rw [coeff_map_inj iL hiL, hku]
      · rw [coeff_map_not iL σ (fun ρ h => hσ ⟨ρ, h⟩)]
        have h1 := hc (kU σ)
        rw [coeff_map_inj kU hkU] at h1
        rw [coeff_map_not kV (kU σ) (fun σV h => by
          obtain ⟨ρ, h2, _⟩ := hF3 σ σV h.symm; exact hσ ⟨ρ, h2⟩), add_zero] at h1
        exact h1.symm
    · apply fc_ext
      intro σ
      rw [coeff_neg]
      by_cases hσ : ∃ ρ, iR ρ = σ
      · obtain ⟨ρ, rfl⟩ := hσ
        rw [coeff_map_inj iR hiR, hku]
        have h1 := hc (kV (iR ρ))
        rw [coeff_map_inj kV hkV, ← hcomp, coeff_map_inj kU hkU] at h1
        exact eq_neg_of_add_eq_zero_left h1
      · rw [coeff_map_not iR σ (fun ρ h => hσ ⟨ρ, h⟩)]
        have h1 := hc (kV σ)
        rw [coeff_map_inj kV hkV] at h1
        rw [coeff_map_not kU (kV σ) (fun σU h => by
          obtain ⟨ρ, _, h2⟩ := hF3 σU σ h; exact hσ ⟨ρ, h2⟩), zero_add] at h1
        rw [h1, neg_zero]
  · intro w
    obtain ⟨l, rfl⟩ := mkc_surj w
    let gU : SG → Option SU := fun τ => if h : ∃ σ, kU σ = τ then some (Classical.choose h) else none
    let gV : SG → Option SV := fun τ => if ∃ σ, kU σ = τ then none else
      if h : ∃ σ, kV σ = τ then some (Classical.choose h) else none
    have hgU : ∀ τ σ, gU τ = some σ → kU σ = τ := by
      intro τ σ h
      simp only [gU] at h
      split_ifs at h with h1
      · cases h; exact Classical.choose_spec h1
    have hgV : ∀ τ σ, gV τ = some σ → kV σ = τ := by
      intro τ σ h
      simp only [gV] at h
      split_ifs at h with h0 h1
      · cases h; exact Classical.choose_spec h1
    refine ⟨mkc (pull gU l), mkc (pull gV l), ?_⟩
    apply fc_ext
    intro τ
    rw [coeff_add]
    by_cases hτ : ∃ σ, kU σ = τ
    · obtain ⟨σ, rfl⟩ := hτ
      rw [coeff_map_inj kU hkU, coeff_mkc, listCoeff_pull kU gU hgU]
      have h1 : gU (kU σ) = some σ := by
        have h1 : ∃ σ', kU σ' = kU σ := ⟨σ, rfl⟩
        simp only [gU, dif_pos h1]
        exact congrArg some (hkU (Classical.choose_spec h1))
      rw [if_pos h1]
      by_cases h2 : ∃ σV, kV σV = kU σ
      · obtain ⟨σV, hσV⟩ := h2
        rw [← hσV, coeff_map_inj kV hkV, coeff_mkc, listCoeff_pull kV gV hgV]
        have h3 : gV (kV σV) = none := by
          simp only [gV]; rw [if_pos ⟨σ, hσV.symm⟩]
        rw [h3, hσV]; simp; rfl
      · rw [coeff_map_not kV _ (fun σV h => h2 ⟨σV, h⟩), add_zero]; rfl
    · rw [coeff_map_not kU τ (fun σ h => hτ ⟨σ, h⟩), zero_add]
      obtain ⟨σV, rfl⟩ := (hF2 τ).resolve_left hτ
      rw [coeff_map_inj kV hkV, coeff_mkc, listCoeff_pull kV gV hgV]
      have h1 : gV (kV σV) = some σV := by
        have h1 : ∃ σ', kV σ' = kV σV := ⟨σV, rfl⟩
        simp only [gV, if_neg hτ, dif_pos h1]
        exact congrArg some (hkV (Classical.choose_spec h1))
      rw [if_pos h1]; rfl

end FC

section Nerve

def fg (H : SmallGroupoid) (P : H.Obj → Bool) : GroupoidFunctor (restrictSmallGroupoid H P) H where
  obj x := x.1
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def ic (H : SmallGroupoid) {P Q : H.Obj → Bool} (hPQ : ∀ x, P x = true → Q x = true) :
    GroupoidFunctor (restrictSmallGroupoid H P) (restrictSmallGroupoid H Q) where
  obj x := ⟨x.1, hPQ x.1 x.2⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

lemma fg_inj_chain (H : SmallGroupoid) (P : H.Obj → Bool) :
    ∀ {n : Nat} {x : (restrictSmallGroupoid H P).Obj}
      (c₁ c₂ : NerveChain (restrictSmallGroupoid H P) n x),
      mapNerveChain (fg H P) c₁ = mapNerveChain (fg H P) c₂ → c₁ = c₂
  | 0, _, .nil _, .nil _, _ => rfl
  | n + 1, _, @NerveChain.cons _ _ _ y₁ f₁ r₁, @NerveChain.cons _ _ _ y₂ f₂ r₂, h => by
    simp only [mapNerveChain] at h
    obtain ⟨y₁, hy₁⟩ := y₁
    obtain ⟨y₂, hy₂⟩ := y₂
    obtain ⟨h1, h2, h3⟩ := NerveChain.cons.inj h
    change y₁ = y₂ at h1
    subst h1
    cases eq_of_heq h2
    have := fg_inj_chain H P r₁ r₂ (eq_of_heq h3)
    subst this
    rfl

lemma fg_inj (H : SmallGroupoid) (P : H.Obj → Bool) (n : Nat) :
    Function.Injective (fun σ : NerveSimplex (restrictSmallGroupoid H P) n => mapNerve (fg H P) σ) := by
  rintro ⟨⟨x₁, h₁⟩, c₁⟩ ⟨⟨x₂, h₂⟩, c₂⟩ h
  simp only [mapNerve] at h
  injection h with h1 h2
  change x₁ = x₂ at h1
  subst h1
  have := fg_inj_chain H P c₁ c₂ (eq_of_heq h2)
  subst this
  rfl

lemma fg_ic_chain (H : SmallGroupoid) {P Q : H.Obj → Bool} (hPQ : ∀ x, P x = true → Q x = true) :
    ∀ {n : Nat} {x : (restrictSmallGroupoid H P).Obj} (c : NerveChain (restrictSmallGroupoid H P) n x),
      mapNerveChain (fg H Q) (mapNerveChain (ic H hPQ) c) = mapNerveChain (fg H P) c
  | 0, _, .nil _ => rfl
  | _ + 1, _, .cons f r => by
    simp only [mapNerveChain]
    rw [fg_ic_chain H hPQ r]
    rfl

lemma fg_ic (H : SmallGroupoid) {P Q : H.Obj → Bool} (hPQ : ∀ x, P x = true → Q x = true) (n : Nat)
    (σ : NerveSimplex (restrictSmallGroupoid H P) n) :
    mapNerve (fg H Q) (mapNerve (ic H hPQ) σ) = mapNerve (fg H P) σ := by
  obtain ⟨x, c⟩ := σ
  simp only [mapNerve]
  rw [fg_ic_chain H hPQ c]
  rfl

def liftChain (H : SmallGroupoid) (P : H.Obj → Bool) (sat : ∀ {x y : H.Obj}, H.Mor x y → P x = P y) :
    ∀ {n : Nat} {x : H.Obj} (hx : P x = true), NerveChain H n x →
      NerveChain (restrictSmallGroupoid H P) n ⟨x, hx⟩
  | _, _, _, .nil _ => NerveChain.nil _
  | _, _, hx, @NerveChain.cons _ _ _ y f r =>
    @NerveChain.cons (restrictSmallGroupoid H P) _ _
      (⟨y, (sat f).symm.trans hx⟩ : (restrictSmallGroupoid H P).Obj) f
      (liftChain H P sat _ r)

lemma fg_lift (H : SmallGroupoid) (P : H.Obj → Bool) (sat : ∀ {x y : H.Obj}, H.Mor x y → P x = P y) :
    ∀ {n : Nat} {x : H.Obj} (hx : P x = true) (c : NerveChain H n x),
      mapNerveChain (fg H P) (liftChain H P sat hx c) = c
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons f r => congrArg (NerveChain.cons f) (fg_lift H P sat _ r)

end Nerve

section Concrete

variable {G : DeltaGroupoid} (U V : SaturatedSubgroupoid G)

lemma interL (n : Nat) : ∀ x, (interSubgroupoid U V).mem n x = true → U.mem n x = true := by
  intro x h
  simp only [interSubgroupoid, Bool.and_eq_true] at h
  exact h.1

lemma interR (n : Nat) : ∀ x, (interSubgroupoid U V).mem n x = true → V.mem n x = true := by
  intro x h
  simp only [interSubgroupoid, Bool.and_eq_true] at h
  exact h.2

lemma kU_eq (n : Nat) (σ : (classifyingDeltaSet (restrictDeltaGroupoid G U)).Simplex n) :
    (inclToTotal U).map n σ = mapNerve (fg (G.level n) (U.mem n)) σ := rfl

lemma iL_eq (n : Nat) (σ : (classifyingDeltaSet (restrictDeltaGroupoid G (interSubgroupoid U V))).Simplex n) :
    (inclInterLeft U V).map n σ = mapNerve (ic (G.level n) (interL U V n)) σ := rfl

lemma iR_eq (n : Nat) (σ : (classifyingDeltaSet (restrictDeltaGroupoid G (interSubgroupoid U V))).Simplex n) :
    (inclInterRight U V).map n σ = mapNerve (ic (G.level n) (interR U V n)) σ := rfl

lemma kU_inj (n : Nat) : Function.Injective ((inclToTotal U).map n) :=
  fg_inj (G.level n) (U.mem n) n

lemma kiL (n : Nat) (ρ : (classifyingDeltaSet (restrictDeltaGroupoid G (interSubgroupoid U V))).Simplex n) :
    (inclToTotal U).map n ((inclInterLeft U V).map n ρ) = (inclToTotal (interSubgroupoid U V)).map n ρ :=
  fg_ic (G.level n) (interL U V n) n ρ

lemma kiR (n : Nat) (ρ : (classifyingDeltaSet (restrictDeltaGroupoid G (interSubgroupoid U V))).Simplex n) :
    (inclToTotal V).map n ((inclInterRight U V).map n ρ) = (inclToTotal (interSubgroupoid U V)).map n ρ :=
  fg_ic (G.level n) (interR U V n) n ρ

lemma iL_inj (n : Nat) : Function.Injective ((inclInterLeft U V).map n) := by
  intro ρ₁ ρ₂ h
  apply kU_inj (interSubgroupoid U V) n
  rw [← kiL U V, ← kiL U V, h]

lemma iR_inj (n : Nat) : Function.Injective ((inclInterRight U V).map n) := by
  intro ρ₁ ρ₂ h
  apply kU_inj (interSubgroupoid U V) n
  rw [← kiR U V, ← kiR U V, h]

lemma liftS (W : SaturatedSubgroupoid G) (n : Nat) (τ : (classifyingDeltaSet G).Simplex n)
    (h : W.mem n τ.1 = true) : ∃ σ, (inclToTotal W).map n σ = τ := by
  obtain ⟨x, c⟩ := τ
  exact ⟨⟨⟨x, h⟩, liftChain (G.level n) (W.mem n) (fun f => W.saturated n f) h c⟩,
    congrArg (Sigma.mk x) (fg_lift (G.level n) (W.mem n) (fun f => W.saturated n f) h c)⟩

lemma F2 (hcov : IsOrbifoldCover G U V) (n : Nat) (τ : (classifyingDeltaSet G).Simplex n) :
    (∃ σ, (inclToTotal U).map n σ = τ) ∨ ∃ σ, (inclToTotal V).map n σ = τ := by
  rcases hcov n τ.1 with h | h
  · exact Or.inl (liftS U n τ h)
  · exact Or.inr (liftS V n τ h)

lemma F3 (n : Nat) (σU : (classifyingDeltaSet (restrictDeltaGroupoid G U)).Simplex n)
    (σV : (classifyingDeltaSet (restrictDeltaGroupoid G V)).Simplex n)
    (h : (inclToTotal U).map n σU = (inclToTotal V).map n σV) :
    ∃ ρ, (inclInterLeft U V).map n ρ = σU ∧ (inclInterRight U V).map n ρ = σV := by
  have h1 : σU.1.1 = σV.1.1 := congrArg Sigma.fst h
  have hI : (interSubgroupoid U V).mem n ((inclToTotal U).map n σU).1 = true := by
    show (U.mem n σU.1.1 && V.mem n σU.1.1) = true
    rw [σU.1.2, h1, σV.1.2]; rfl
  obtain ⟨ρ, hρ⟩ := liftS (interSubgroupoid U V) n _ hI
  refine ⟨ρ, ?_, ?_⟩
  · apply kU_inj U n
    rw [kiL, hρ]
  · apply kU_inj V n
    rw [kiR, hρ, h]

theorem ses_hyp (hcov : IsOrbifoldCover G U V) (A : AbGroup) :
    SESHyp (deltaChainMap (inclInterLeft U V) A) (deltaChainMap (inclInterRight U V) A)
      (deltaChainMap (inclToTotal U) A) (deltaChainMap (inclToTotal V) A) := by
  have hF : ∀ n, _ := fun n => fc_ses (A := A) ((inclInterLeft U V).map n) ((inclInterRight U V).map n)
    ((inclToTotal U).map n) ((inclToTotal V).map n) (iL_inj U V n) (iR_inj U V n) (kU_inj U n)
    (kU_inj V n) (fun ρ => (kiL U V n ρ).trans (kiR U V n ρ).symm) (F2 U V hcov n) (F3 U V n)
  exact ⟨fun n => (hF n).1, fun n => (hF n).2.1, fun n => (hF n).2.2.1, fun n => (hF n).2.2.2⟩

theorem part1 (hcov : IsOrbifoldCover G U V) (A : AbGroup) :
    (∀ n : Nat,
        (∀ c₁ c₂, (mvChainAlpha U V A n).toFun c₁ = (mvChainAlpha U V A n).toFun c₂ → c₁ = c₂) ∧
        (∀ p, (mvChainBeta U V A n).toFun p = ((orbifoldChainComplex G A).grp n).zero ↔
              ∃ c, (mvChainAlpha U V A n).toFun c = p) ∧
        (∀ w, ∃ p, (mvChainBeta U V A n).toFun p = w)) ∧
      ∃ conn : ∀ n : Nat,
        AbHom (orbifoldHomology G A (n + 1))
              (orbifoldHomology (restrictDeltaGroupoid G (interSubgroupoid U V)) A n),
        IsMayerVietorisLES G U V A conn := by
  have H := ses_hyp U V hcov A
  refine ⟨fun n => ⟨?_, ?_, ?_⟩, connMap H, abs_les H⟩
  · intro c₁ c₂ h
    have h1 := congrArg Prod.fst h
    rw [← sub_eq_zero]
    apply H.inj n
    rw [hm_map_sub]
    exact sub_eq_zero.2 h1
  · intro p
    constructor
    · intro h
      obtain ⟨k, hk1, hk2⟩ := H.mid n p.1 p.2 h
      refine ⟨k, ?_⟩
      apply Prod.ext
      · exact hk1
      · show -((deltaChainMap (inclInterRight U V) A).f n).toFun k = p.2
        rw [hk2, neg_neg]
    · rintro ⟨k, rfl⟩
      show ((deltaChainMap (inclToTotal U) A).f n).toFun (((deltaChainMap (inclInterLeft U V) A).f n).toFun k)
        + ((deltaChainMap (inclToTotal V) A).f n).toFun
          (-((deltaChainMap (inclInterRight U V) A).f n).toFun k) = 0
      rw [hm_map_neg, H.sq, add_neg_cancel]
  · intro w
    obtain ⟨u, v, h⟩ := H.surj n w
    exact ⟨(u, v), h⟩

end Concrete

section Part2

def satOf {Γ : SmallGroup} {act : DeltaGroupAction Γ} (W : InvariantSubDelta act) :
    SaturatedSubgroupoid (actionDeltaGroupoid Γ act) where
  mem := W.mem
  saturated n {x _} f := (W.invariant n f.1 x).symm.trans (congrArg (W.mem n) f.2)
  closed_face i x h := W.closed_face i x h

theorem part2 : ∀ (Γ : SmallGroup) (act : DeltaGroupAction Γ)
       (U V : InvariantSubDelta act)
       (_ : ∀ n σ, U.mem n σ = true ∨ V.mem n σ = true)
       (A : AbGroup),
      ∃ (sU sV : SaturatedSubgroupoid (actionDeltaGroupoid Γ act)),
        (∀ n σ, sU.mem n σ = U.mem n σ) ∧
        (∀ n σ, sV.mem n σ = V.mem n σ) ∧
        IsOrbifoldCover (actionDeltaGroupoid Γ act) sU sV ∧
        ∃ conn : ∀ n : Nat,
          AbHom (orbifoldHomology (actionDeltaGroupoid Γ act) A (n + 1))
                (orbifoldHomology (restrictDeltaGroupoid (actionDeltaGroupoid Γ act)
                  (interSubgroupoid sU sV)) A n),
          IsMayerVietorisLES (actionDeltaGroupoid Γ act) sU sV A conn := by
  intro Γ act U V hcov A
  have hc : IsOrbifoldCover (actionDeltaGroupoid Γ act) (satOf U) (satOf V) := fun n x => hcov n x
  exact ⟨satOf U, satOf V, fun _ _ => rfl, fun _ _ => rfl, hc, (part1 (satOf U) (satOf V) hc A).2⟩

end Part2

section Concrete3

def toI (x : intAb.Carrier) : Int := x

lemma toI_inj (x y : intAb.Carrier) (h : toI x = toI y) : x = y := h
@[simp] lemma toI_add (x y : intAb.Carrier) : toI (x + y) = toI x + toI y := rfl
@[simp] lemma toI_neg (x : intAb.Carrier) : toI (-x) = -toI x := rfl
@[simp] lemma toI_sub (x y : intAb.Carrier) : toI (x - y) = toI x - toI y := by
  rw [sub_eq_add_neg, toI_add, toI_neg, Int.sub_eq_add_neg]
@[simp] lemma toI_zero : toI 0 = 0 := rfl

section FCX
variable {α β : Type} [DecidableEq α] [DecidableEq β] {A : AbGroup}

lemma mkc_cons (p : α × A.Carrier) (l : List (α × A.Carrier)) : mkc (p :: l) = mkc [p] + mkc l := rfl

lemma coeff_map_single (f : α → β) (s : α) (m : A.Carrier) (t : β) :
    coeff ((mapFreeChain A f).toFun (mkc [(s, m)])) t = if f s = t then m else 0 := by
  show listCoeff A [(f s, m)] t = _
  rw [listCoeff_cons, listCoeff_nil]
  split_ifs <;> simp

end FCX

lemma coeff_bd1 (X : DeltaSet) (A : AbGroup) (x : (freeChainAb (X.Simplex 2) A).Carrier)
    (t : X.Simplex 1) :
    coeff ((deltaBoundary X A 1).toFun x) t = coeff ((mapFreeChain A (X.face 0)).toFun x) t
      - coeff ((mapFreeChain A (X.face 1)).toFun x) t + coeff ((mapFreeChain A (X.face 2)).toFun x) t := by
  have : (deltaBoundary X A 1).toFun x = 0 + (mapFreeChain A (X.face 0)).toFun x
      + -(mapFreeChain A (X.face 1)).toFun x + (mapFreeChain A (X.face 2)).toFun x := rfl
  rw [this]
  simp only [coeff_add, coeff_neg, coeff_zero]
  abel

lemma bd0_eq (X : DeltaSet) (A : AbGroup) (x : (freeChainAb (X.Simplex 1) A).Carrier) :
    (deltaBoundary X A 0).toFun x = 0 + (mapFreeChain A (X.face 0)).toFun x
      + -(mapFreeChain A (X.face 1)).toFun x := rfl

lemma pt_bd (w : (freeChainAb (ptDeltaSet.Simplex 2) intAb).Carrier) :
    (deltaBoundary ptDeltaSet intAb 1).toFun w = w := by
  apply fc_ext
  intro s
  rw [coeff_bd1]
  have hi : ∀ i, coeff ((mapFreeChain intAb (ptDeltaSet.face (n := 1) i)).toFun w) s = coeff w s :=
    fun i => coeff_map_inj _ (fun _ _ _ => rfl) w s
  rw [hi, hi, hi, sub_self, zero_add]
  rfl

theorem part3a : ∀ x : (homologyAb (deltaChainComplex ptDeltaSet intAb) 1).Carrier,
    x = (homologyAb (deltaChainComplex ptDeltaSet intAb) 1).zero := by
  intro x
  induction x using Quot.ind with | _ z =>
  exact bd_eq_zero _ 1 z z.1 (pt_bd z.1)

abbrev Gp : DeltaGroupoid := actionDeltaGroupoid z2Group ptZ2Action
abbrev BGp : DeltaSet := classifyingDeltaSet Gp

def t1 (g : Bool) : BGp.Simplex 1 :=
  ⟨PUnit.unit, NerveChain.cons (⟨g, rfl⟩ : (Gp.level 1).Mor PUnit.unit PUnit.unit)
    (@NerveChain.nil (Gp.level 1) PUnit.unit)⟩

def t2 (g h : Bool) : BGp.Simplex 2 :=
  ⟨PUnit.unit, NerveChain.cons (⟨g, rfl⟩ : (Gp.level 2).Mor PUnit.unit PUnit.unit)
    (NerveChain.cons (⟨h, rfl⟩ : (Gp.level 2).Mor PUnit.unit PUnit.unit)
      (@NerveChain.nil (Gp.level 2) PUnit.unit))⟩

@[simp] lemma t2_f0 (g h : Bool) : BGp.face 0 (t2 g h) = t1 h := rfl
@[simp] lemma t2_f1 (g h : Bool) : BGp.face 1 (t2 g h) = t1 (xor h g) := rfl
@[simp] lemma t2_f2 (g h : Bool) : BGp.face 2 (t2 g h) = t1 g := rfl

def lab1 : BGp.Simplex 1 → Bool
  | ⟨_, NerveChain.cons f _⟩ => f.1

@[simp] lemma t1_eq_iff (g h : Bool) : t1 g = t1 h ↔ g = h :=
  ⟨fun e => congrArg lab1 e, fun e => e ▸ rfl⟩

lemma t1_surj (t : BGp.Simplex 1) : ∃ g, t1 g = t := by
  obtain ⟨x, ch⟩ := t
  cases ch with
  | cons f r =>
    cases r
    obtain ⟨g, _⟩ := f
    exact ⟨g, rfl⟩

lemma t2_surj (s : BGp.Simplex 2) : ∃ g h, t2 g h = s := by
  obtain ⟨x, ch⟩ := s
  cases ch with
  | cons f r =>
    cases r with
    | cons f' r' =>
      cases r'
      obtain ⟨g, _⟩ := f
      obtain ⟨h, _⟩ := f'
      exact ⟨g, h, rfl⟩

lemma coeff_d_t2 (g h j : Bool) (m : intAb.Carrier) :
    coeff ((deltaBoundary BGp intAb 1).toFun (mkc [(t2 g h, m)])) (t1 j) =
      (if h = j then m else 0) - (if xor h g = j then m else 0) + (if g = j then m else 0) := by
  rw [coeff_bd1, coeff_map_single, coeff_map_single, coeff_map_single, t2_f0, t2_f1, t2_f2]
  simp only [t1_eq_iff]

lemma parity (b : (freeChainAb (BGp.Simplex 2) intAb).Carrier) :
    toI (coeff ((deltaBoundary BGp intAb 1).toFun b) (t1 true)) % 2 = 0 := by
  obtain ⟨l, rfl⟩ := mkc_surj b
  induction l with
  | nil => decide
  | cons p l ih =>
    obtain ⟨s, m⟩ := p
    obtain ⟨g, h, rfl⟩ := t2_surj s
    rw [mkc_cons, hm_map_add, coeff_add, toI_add, coeff_d_t2]
    cases g <;> cases h <;> simp <;> omega

lemma cyc1 (z : (freeChainAb (BGp.Simplex 1) intAb).Carrier) :
    isCycle (orbifoldChainComplex Gp intAb) 1 z := by
  show (deltaBoundary BGp intAb 0).toFun z = 0
  rw [bd0_eq]
  have : BGp.face (n := 0) 0 = BGp.face 1 := by
    funext σ
    generalize BGp.face (n := 0) 0 σ = p
    generalize BGp.face (n := 0) 1 σ = q
    obtain ⟨x, ch⟩ := p
    obtain ⟨y, ch'⟩ := q
    cases ch; cases ch'; rfl
  rw [this, zero_add, add_neg_cancel]

def xa : (orbifoldHomology Gp intAb 1).Carrier :=
  Quot.mk _ ⟨mkc [(t1 true, (1 : Int))], cyc1 _⟩

theorem part3b : ∃ x : (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).Carrier,
        x ≠ (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).zero ∧
        (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).add x x =
          (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).zero ∧
        ∀ y : (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).Carrier,
          y = (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).zero ∨ y = x := by
  refine ⟨xa, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨b, hb⟩ := (zero_iff _ 1 _).1 h
    have h1 := parity b
    have h2 : (deltaBoundary BGp intAb 1).toFun b = mkc [(t1 true, (1 : Int))] := hb
    rw [h2] at h1
    revert h1
    decide
  · apply bd_eq_zero _ 1 _ (mkc [(t2 true true, (1 : Int)), (t2 false false, (1 : Int))])
    show (deltaBoundary BGp intAb 1).toFun _ = mkc [(t1 true, (1 : Int))] + mkc [(t1 true, (1 : Int))]
    apply fc_ext
    intro t
    obtain ⟨j, rfl⟩ := t1_surj t
    apply toI_inj
    cases j <;> decide
  · intro y
    induction y using Quot.ind with | _ z =>
    obtain ⟨zz, hz⟩ := z
    change (freeChainAb (BGp.Simplex 1) intAb).Carrier at zz
    have hb : ∀ (w : (freeChainAb (BGp.Simplex 1) intAb).Carrier),
        toI (coeff w (t1 false)) = 0 →
        toI (coeff w (t1 true)) = toI (coeff zz (t1 true)) % 2 →
        ∃ b, (deltaBoundary BGp intAb 1).toFun b = zz - w := by
      intro w hw1 hw2
      let q : intAb.Carrier := (toI (coeff zz (t1 true)) / 2 : Int)
      have hq : toI q = toI (coeff zz (t1 true)) / 2 := rfl
      refine ⟨mkc [(t2 false false, coeff zz (t1 false) + q), (t2 true true, q)], ?_⟩
      apply fc_ext
      intro t
      obtain ⟨j, rfl⟩ := t1_surj t
      apply toI_inj
      rw [mkc_cons, hm_map_add, coeff_add, coeff_d_t2, coeff_d_t2, coeff_sub]
      cases j
      · simp
        omega
      · simp
        omega
    rcases Int.emod_two_eq_zero_or_one (toI (coeff zz (t1 true))) with hr | hr
    · left
      obtain ⟨b, hb'⟩ := hb 0 (by simp) (by rw [hr]; rfl)
      exact bd_eq_zero _ 1 _ b (hb'.trans (sub_zero zz))
    · right
      apply (homol_eq_iff _ 1 _ _).2
      exact hb (mkc [(t1 true, (1 : Int))]) (by decide) (by rw [hr]; decide)

end Concrete3

section Concrete4

abbrev Gc : DeltaGroupoid := actionDeltaGroupoid z2Group circleZ2Action
abbrev GI : DeltaGroupoid := restrictDeltaGroupoid Gc (interSubgroupoid circleCoverU circleCoverV)
abbrev GU : DeltaGroupoid := restrictDeltaGroupoid Gc circleCoverU
abbrev GV : DeltaGroupoid := restrictDeltaGroupoid Gc circleCoverV

theorem part4cover : IsOrbifoldCover Gc circleCoverU circleCoverV := by
  intro n x
  rcases n with _ | _ | n
  · left; rfl
  · change Bool at x
    cases x
    · left; rfl
    · right; rfl
  · left; rfl

def vI (b : Bool) : (classifyingDeltaSet GI).Simplex 0 :=
  ⟨(⟨b, rfl⟩ : (GI.level 0).Obj), NerveChain.nil _⟩

def c0 : ((orbifoldChainComplex GI intAb).grp 0).Carrier :=
  mkc [(vI false, (1 : Int)), (vI true, (-1 : Int))]

def eU : (classifyingDeltaSet GU).Simplex 1 :=
  ⟨(⟨false, rfl⟩ : (GU.level 1).Obj), NerveChain.cons
    (⟨false, rfl⟩ : (GU.level 1).Mor ⟨false, rfl⟩ ⟨false, rfl⟩) (NerveChain.nil _)⟩

def eV : (classifyingDeltaSet GV).Simplex 1 :=
  ⟨(⟨true, rfl⟩ : (GV.level 1).Obj), NerveChain.cons
    (⟨true, rfl⟩ : (GV.level 1).Mor ⟨true, rfl⟩ ⟨true, rfl⟩) (NerveChain.nil _)⟩

lemma alphaU_zero :
    (inducedHomologyHom (deltaChainMap (inclInterLeft circleCoverU circleCoverV) intAb) 0).toFun
      (Quot.mk _ ⟨c0, trivial⟩) = (orbifoldHomology GU intAb 0).zero := by
  apply bd_eq_zero _ 0 _ (mkc [(eU, (-1 : Int))])
  show (deltaBoundary (classifyingDeltaSet GU) intAb 0).toFun _ =
    (mapFreeChain intAb ((inclInterLeft circleCoverU circleCoverV).map 0)).toFun c0
  apply fc_ext
  intro s
  obtain ⟨x, ch⟩ := s
  cases ch
  obtain ⟨j, hj⟩ := x
  apply toI_inj
  change Bool at j
  revert hj
  cases j <;> decide

lemma alphaV_zero :
    (inducedHomologyHom (deltaChainMap (inclInterRight circleCoverU circleCoverV) intAb) 0).toFun
      (Quot.mk _ ⟨c0, trivial⟩) = (orbifoldHomology GV intAb 0).zero := by
  apply bd_eq_zero _ 0 _ (mkc [(eV, (-1 : Int))])
  show (deltaBoundary (classifyingDeltaSet GV) intAb 0).toFun _ =
    (mapFreeChain intAb ((inclInterRight circleCoverU circleCoverV).map 0)).toFun c0
  apply fc_ext
  intro s
  obtain ⟨x, ch⟩ := s
  cases ch
  obtain ⟨j, hj⟩ := x
  apply toI_inj
  change Bool at j
  revert hj
  cases j <;> decide

lemma c0_ne : (Quot.mk _ ⟨c0, trivial⟩ : (orbifoldHomology GI intAb 0).Carrier) ≠
    (orbifoldHomology GI intAb 0).zero := by
  intro h
  obtain ⟨b, hb⟩ := (zero_iff _ 0 _).1 h
  have hb0 : b = 0 := by
    apply fc_ext
    intro s
    exfalso
    obtain ⟨⟨σ, hσ⟩, ch⟩ := s
    clear ch
    change Bool at σ
    revert hσ
    cases σ <;> decide
  rw [hb0, hm_map_zero] at hb
  have h1 := congrArg (fun x => toI (coeff x (vI false))) hb
  revert h1
  decide

theorem part4 : ∀ conn : ∀ n : Nat,
       AbHom (orbifoldHomology (actionDeltaGroupoid z2Group circleZ2Action) intAb (n + 1))
             (orbifoldHomology (restrictDeltaGroupoid (actionDeltaGroupoid z2Group circleZ2Action)
               (interSubgroupoid circleCoverU circleCoverV)) intAb n),
       IsMayerVietorisLES (actionDeltaGroupoid z2Group circleZ2Action) circleCoverU circleCoverV intAb conn →
       ∃ z : (orbifoldHomology (actionDeltaGroupoid z2Group circleZ2Action) intAb 1).Carrier,
         (conn 0).toFun z ≠
           (orbifoldHomology (restrictDeltaGroupoid (actionDeltaGroupoid z2Group circleZ2Action)
             (interSubgroupoid circleCoverU circleCoverV)) intAb 0).zero := by
  intro conn hles
  have halpha : (mvHomologyAlpha circleCoverU circleCoverV intAb 0).toFun (Quot.mk _ ⟨c0, trivial⟩) =
      (prodAb (orbifoldHomology GU intAb 0) (orbifoldHomology GV intAb 0)).zero := by
    show (_, (orbifoldHomology GV intAb 0).neg _) = ((orbifoldHomology GU intAb 0).zero,
      (orbifoldHomology GV intAb 0).zero)
    rw [alphaU_zero, alphaV_zero]
    rfl
  obtain ⟨w, hw⟩ := (hles.2.2.1 0 _).1 halpha
  exact ⟨w, by rw [hw]; exact c0_ne⟩

end Concrete4

end OMA.P_mo_239173

theorem OMA.solution : type_of% @OMA.S_mo_239173.main := by
  refine ⟨fun G U V hc A => OMA.P_mo_239173.part1 U V hc A, OMA.P_mo_239173.part2,
    ⟨OMA.P_mo_239173.part3a, OMA.P_mo_239173.part3b⟩, OMA.P_mo_239173.part4cover,
    OMA.P_mo_239173.part4⟩

