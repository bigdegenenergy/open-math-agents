import OMAStatements.S_mo_259930
import Mathlib

open OMA.S_mo_259930

namespace OMA.P_mo_259930

instance instZ (A : AbGrp) : Zero A.Carrier := ⟨A.zero⟩
instance instA (A : AbGrp) : Add A.Carrier := ⟨A.add⟩
instance instN (A : AbGrp) : Neg A.Carrier := ⟨A.neg⟩

instance instACG (A : AbGrp) : AddCommGroup A.Carrier where
  add := (· + ·)
  zero := 0
  neg := (- ·)
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero a := by show A.add a A.zero = a; rw [A.add_comm]; exact A.zero_add a
  add_comm := A.add_comm
  neg_add_cancel := A.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem ab_add (A : AbGrp) (a b : A.Carrier) : A.add a b = a + b := rfl
theorem ab_neg (A : AbGrp) (a : A.Carrier) : A.neg a = -a := rfl
theorem ab_zero (A : AbGrp) : A.zero = (0 : A.Carrier) := rfl

def toAM {A B : AbGrp} (f : AbHom A B) : A.Carrier →+ B.Carrier where
  toFun := f.toFun
  map_zero' := by
    have h : f.toFun (0 + 0) = f.toFun 0 + f.toFun 0 := f.map_add _ _
    rw [add_zero] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  map_add' := f.map_add

theorem hom_zero {A B : AbGrp} (f : AbHom A B) : f.toFun 0 = 0 := (toAM f).map_zero
theorem hom_add {A B : AbGrp} (f : AbHom A B) (a b : A.Carrier) :
    f.toFun (a + b) = f.toFun a + f.toFun b := f.map_add a b
theorem hom_neg {A B : AbGrp} (f : AbHom A B) (a : A.Carrier) : f.toFun (-a) = -f.toFun a :=
  (toAM f).map_neg a
theorem hom_sum {A B : AbGrp} (f : AbHom A B) {n : Nat} (g : Fin n → A.Carrier) :
    f.toFun (∑ i, g i) = ∑ i, f.toFun (g i) := map_sum (toAM f) g _

theorem sa_def (A : AbGrp) (k : Nat) (x : A.Carrier) :
    signAct A k x = if k % 2 = 0 then x else -x := rfl
theorem sa_zero (A : AbGrp) (k : Nat) : signAct A k 0 = 0 := by
  rw [sa_def]; split <;> simp
theorem sa_add (A : AbGrp) (k : Nat) (a b : A.Carrier) :
    signAct A k (a + b) = signAct A k a + signAct A k b := by
  simp only [sa_def]; split <;> abel
theorem sa_hom {A B : AbGrp} (f : AbHom A B) (k : Nat) (x : A.Carrier) :
    f.toFun (signAct A k x) = signAct B k (f.toFun x) := by
  simp only [sa_def]; split <;> simp [hom_neg]
theorem sa_sa (A : AbGrp) (k : Nat) (x : A.Carrier) : signAct A k (signAct A k x) = x := by
  simp only [sa_def]; split <;> simp
theorem sa_succ (A : AbGrp) (k : Nat) (x : A.Carrier) : signAct A (k + 1) x = -signAct A k x := by
  simp only [sa_def]; split_ifs <;> first | omega | simp
theorem sa_idx (A : AbGrp) (a b : Nat) (x : A.Carrier) :
    signAct A a (signAct A b x) = signAct A (a + b) x := by
  simp only [sa_def]; split_ifs <;> first | omega | simp
theorem sa_eq_zero (A : AbGrp) (k : Nat) (x : A.Carrier) : signAct A k x = 0 ↔ x = 0 := by
  simp only [sa_def]; split <;> simp
theorem sa_sum (A : AbGrp) (k : Nat) {n : Nat} (g : Fin n → A.Carrier) :
    signAct A k (∑ i, g i) = ∑ i, signAct A k (g i) := by
  simp only [sa_def]; split <;> simp [Finset.sum_neg_distrib]

theorem finSum_eq (A : AbGrp) : ∀ (n : Nat) (f : Fin n → A.Carrier), finSum A n f = ∑ i, f i
  | 0, f => by simp [finSum]; rfl
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, ← finSum_eq A n]; rfl

section P1
variable {N : CoverNerve} (F : CechPresheaf N)

theorem tr_sec {p : Nat} (c : (t : N.Simplex p) → (F.sec t).Carrier) {t1 t2 : N.Simplex p}
    (h : t1 = t2) : (h ▸ c t1 : (F.sec t2).Carrier) = c t2 := by subst h; rfl

theorem rc {p : Nat} (c : (CechCochainGrp N F p).Carrier) (i j : Fin (p + 2)) (hij : i.val ≤ j.val)
    (s : N.Simplex (p + 2)) :
    (F.res ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ s).toFun
      ((F.res i (N.face ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ s)).toFun
        (c (N.face i (N.face ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ s)))) =
    (F.res ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ s).toFun
      ((F.res j (N.face ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ s)).toFun
        (c (N.face j (N.face ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ s)))) := by
  rw [F.res_comp i j hij s, tr_sec F c (N.face_face i j s hij)]

theorem pair_cancel {p : Nat} (c : (CechCochainGrp N F p).Carrier) (s : N.Simplex (p + 2))
    (i j : Fin (p + 2)) (hij : i.val ≤ j.val) :
    signAct (F.sec s) (j.val + 1 + i.val) ((F.res ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ s).toFun
      ((F.res i (N.face ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ s)).toFun
        (c (N.face i (N.face ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ s))))) +
    signAct (F.sec s) (i.val + j.val) ((F.res ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ s).toFun
      ((F.res j (N.face ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ s)).toFun
        (c (N.face j (N.face ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ s))))) = 0 := by
  rw [rc F c i j hij s, show j.val + 1 + i.val = (i.val + j.val) + 1 by omega, sa_succ]
  exact neg_add_cancel _

def inv (p : Nat) (x : Fin (p + 3) × Fin (p + 2)) : Fin (p + 3) × Fin (p + 2) :=
  if h : x.2.val < x.1.val then
    (⟨x.2.val, by have := x.2.isLt; omega⟩, ⟨x.1.val - 1, by have := x.1.isLt; omega⟩)
  else (⟨x.2.val + 1, by have := x.2.isLt; omega⟩, ⟨x.1.val, by have := x.2.isLt; omega⟩)

theorem part1 (p : Nat) (c : (CechCochainGrp N F p).Carrier) :
    (cechDelta N F (p + 1)).toFun ((cechDelta N F p).toFun c) =
      (CechCochainGrp N F (p + 2)).zero := by
  funext s
  show finSum (F.sec s) (p + 3) (fun a => signAct (F.sec s) a.val ((F.res a s).toFun
    (finSum (F.sec (N.face a s)) (p + 2) (fun b => signAct (F.sec (N.face a s)) b.val
      ((F.res b (N.face a s)).toFun (c (N.face b (N.face a s)))))))) = (F.sec s).zero
  simp only [finSum_eq, hom_sum, sa_hom, sa_sum, sa_idx, ab_zero]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution (inv p) ?_ ?_ (fun _ => Finset.mem_univ _) ?_
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    by_cases hab : b < a
    · obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
      have e : inv p (⟨j + 1, ha⟩, ⟨b, hb⟩) = (⟨b, by omega⟩, ⟨j, by omega⟩) := by
        simp [inv, hab]
      rw [e]
      exact pair_cancel F c s ⟨b, hb⟩ ⟨j, by omega⟩ (by simp; omega)
    · have e : inv p (⟨a, ha⟩, ⟨b, hb⟩) = (⟨b + 1, by omega⟩, ⟨a, by omega⟩) := by
        simp [inv, hab]
      rw [e]
      refine (add_comm _ _).trans ?_
      exact pair_cancel F c s ⟨a, by omega⟩ ⟨b, hb⟩ (by simp; omega)
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ _ heq
    simp only [inv] at heq
    split_ifs at heq with h <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at heq <;> omega
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    by_cases h : b < a
    · have h2 : ¬ (a - 1 < b) := by omega
      have e : inv p (⟨a, ha⟩, ⟨b, hb⟩) = (⟨b, by omega⟩, ⟨a - 1, by omega⟩) := by simp [inv, h]
      rw [e]
      have e2 : inv p (⟨b, by omega⟩, ⟨a - 1, by omega⟩) = (⟨a - 1 + 1, by omega⟩, ⟨b, by omega⟩) := by
        simp [inv, h2]
      rw [e2]
      simp only [Prod.mk.injEq, Fin.mk.injEq, and_true]
      omega
    · have e : inv p (⟨a, ha⟩, ⟨b, hb⟩) = (⟨b + 1, by omega⟩, ⟨a, by omega⟩) := by simp [inv, h]
      rw [e]
      have e2 : inv p (⟨b + 1, by omega⟩, ⟨a, by omega⟩) = (⟨a, by omega⟩, ⟨b + 1 - 1, by omega⟩) := by
        simp [inv, show a ≤ b by omega]
      rw [e2]
      simp

end P1
end OMA.P_mo_259930
namespace OMA.P_mo_259930

def cg {U V : AbGrp} (h : U = V) (x : U.Carrier) : V.Carrier := h ▸ x
theorem cg_add {U V : AbGrp} (h : U = V) (a b : U.Carrier) : cg h (a + b) = cg h a + cg h b := by
  cases h; rfl
theorem cg_zero {U V : AbGrp} (h : U = V) : cg h 0 = 0 := by cases h; rfl
theorem cg_sa {U V : AbGrp} (h : U = V) (k : Nat) (a : U.Carrier) :
    cg h (signAct U k a) = signAct V k (cg h a) := by cases h; rfl
theorem cg_cg {U V W : AbGrp} (h1 : U = V) (h2 : V = W) (x : U.Carrier) :
    cg h2 (cg h1 x) = cg (h1.trans h2) x := by cases h1; cases h2; rfl
theorem cg_self {U : AbGrp} (h : U = U) (x : U.Carrier) : cg h x = x := rfl
theorem cg_inj {U V : AbGrp} (h : U = V) {a b : U.Carrier} (e : cg h a = cg h b) : a = b := by
  cases h; exact e
theorem cg_eq_zero {U V : AbGrp} (h : U = V) (a : U.Carrier) : cg h a = 0 ↔ a = 0 := by
  cases h; exact Iff.rfl
theorem zsub {U : AbGrp} (h : U = ZeroAbGrp) (a b : U.Carrier) : a = b := by cases h; rfl

def trF (G : Nat → AbGrp) {a b : Nat} (h : a = b) (x : (G a).Carrier) : (G b).Carrier := h ▸ x
theorem cg_trF (G : Nat → AbGrp) {a b : Nat} (h : a = b) {V : AbGrp} (e1 : G b = V)
    (x : (G a).Carrier) : cg e1 (trF G h x) = cg (h ▸ e1) x := by subst h; rfl
theorem trF_add (G : Nat → AbGrp) {a b : Nat} (h : a = b) (x y : (G a).Carrier) :
    trF G h (x + y) = trF G h x + trF G h y := by subst h; rfl
theorem trF_zero (G : Nat → AbGrp) {a b : Nat} (h : a = b) : trF G h 0 = 0 := by subst h; rfl

def zeroHom (A B : AbGrp) : AbHom A B where
  toFun _ := B.zero
  map_add _ _ := (B.zero_add B.zero).symm

section P2
variable (N : CoverNerve) (F : CechPresheaf N)

def T (n p q : Nat) : AbGrp := if q = n then CechCochainGrp N F p else ZeroAbGrp

theorem eqT {n p q : Nat} (h : q = n) : T N F n p q = CechCochainGrp N F p := if_pos h
theorem eqZ {n p q : Nat} (h : ¬ q = n) : T N F n p q = ZeroAbGrp := if_neg h
theorem T_sub {n p q : Nat} (h : ¬ q = n) (a b : (T N F n p q).Carrier) : a = b :=
  zsub (eqZ N F h) a b

def dCosF (n p q : Nat) (x : (T N F n p q).Carrier) : (T N F n (p + 1) q).Carrier :=
  if h : q = n then cg (eqT N F h).symm ((cechDelta N F p).toFun (cg (eqT N F h) x)) else 0

theorem dCosF_add (n p q : Nat) (x y : (T N F n p q).Carrier) :
    dCosF N F n p q (x + y) = dCosF N F n p q x + dCosF N F n p q y := by
  unfold dCosF
  split_ifs with h
  · rw [cg_add, hom_add, cg_add]
  · exact (add_zero _).symm

theorem dCosF_zero (n p q : Nat) : dCosF N F n p q 0 = 0 := by
  unfold dCosF
  split_ifs with h
  · rw [cg_zero, hom_zero, cg_zero]
  · rfl

def dCos (n p q : Nat) : AbHom (T N F n p q) (T N F n (p + 1) q) where
  toFun := dCosF N F n p q
  map_add := dCosF_add N F n p q

theorem part1' (p : Nat) (c : (CechCochainGrp N F p).Carrier) :
    (cechDelta N F (p + 1)).toFun ((cechDelta N F p).toFun c) = 0 := part1 F p c

def X (n : Nat) : CosimpChainComplex where
  term := T N F n
  dInt _ _ := zeroHom _ _
  dCosimp := dCos N F n
  dInt_sq _ _ _ := rfl
  dCosimp_sq p q x := by
    show dCosF N F n (p + 1) q (dCosF N F n p q x) = 0
    unfold dCosF
    split_ifs with h
    · rw [cg_cg, cg_self, part1', cg_zero]
    · rfl
  d_comm p q x := by
    show dCosF N F n p q 0 = 0
    exact dCosF_zero N F n p q

abbrev PT (n k : Nat) : Type := (q : Nat) → (T N F n q (k + q)).Carrier

def TD (n k : Nat) (x : PT N F n (k + 1)) : PT N F n k := totalDiffFun (X N F n) k x

theorem D_succ (n k : Nat) (x : PT N F n (k + 1)) (m : Nat) :
    TD N F n k x (m + 1) =
      (0 : (T N F n (m + 1) (k + (m + 1))).Carrier) + signAct (T N F n (m + 1) (k + (m + 1))) (k + 1 + m)
        (dCosF N F n m (k + (m + 1)) (trF (T N F n m) (Nat.add_right_comm k 1 m) (x m))) := rfl

def pr (n k p : Nat) (h : k + p = n) (x : PT N F n k) :
    (CechCochainGrp N F p).Carrier := cg (eqT N F h) (x p)

def inj (n k p : Nat) (h : k + p = n) (c : (CechCochainGrp N F p).Carrier) :
    PT N F n k := fun q =>
  if hq : k + q = n then
    cg (eqT N F hq).symm (cg (congrArg (CechCochainGrp N F) (by omega : p = q)) c) else 0

theorem pr_inj (n k p : Nat) (h : k + p = n) (c : (CechCochainGrp N F p).Carrier) :
    pr N F n k p h (inj N F n k p h c) = c := by
  unfold pr inj
  rw [dif_pos h, cg_cg, cg_cg]
  rfl

theorem inj_pr (n k p : Nat) (h : k + p = n) (x : PT N F n k) :
    inj N F n k p h (pr N F n k p h x) = x := by
  funext q
  unfold inj
  split_ifs with hq
  · have : q = p := by omega
    subst this
    unfold pr
    rw [cg_cg, cg_cg]
    rfl
  · exact T_sub N F hq _ _

theorem pr_injective (n k p : Nat) (h : k + p = n) {x y : PT N F n k}
    (e : pr N F n k p h x = pr N F n k p h y) : x = y := by
  rw [← inj_pr N F n k p h x, ← inj_pr N F n k p h y, e]

theorem pr_zero (n k p : Nat) (h : k + p = n) :
    pr N F n k p h (fun q => (0 : (T N F n q (k + q)).Carrier)) = 0 := cg_zero _

theorem inj_zero (n k p : Nat) (h : k + p = n) :
    inj N F n k p h 0 = fun q => (0 : (T N F n q (k + q)).Carrier) := by
  funext q
  unfold inj
  split_ifs
  · rw [cg_zero, cg_zero]
  · rfl

theorem KF (n k m : Nat) (h1 : k + (m + 1) = n) (h2 : k + 1 + m = n)
    (x : PT N F n (k + 1)) :
    pr N F n k (m + 1) h1 (TD N F n k x) =
      signAct _ (k + 1 + m) ((cechDelta N F m).toFun (pr N F n (k + 1) m h2 x)) := by
  unfold pr
  rw [D_succ, zero_add, cg_sa]
  congr 1
  unfold dCosF
  rw [dif_pos h1, cg_cg, cg_self, cg_trF]

theorem DD (n k p : Nat) (h : k + p = n) (x : PT N F n (k + 1)) :
    (cechDelta N F p).toFun (pr N F n k p h (TD N F n k x)) = 0 := by
  cases p with
  | zero =>
    have : pr N F n k 0 h (TD N F n k x) = 0 := cg_zero _
    rw [this, hom_zero]
  | succ m =>
    rw [KF N F n k m h (by omega), sa_hom, part1', sa_zero]

theorem D_add (n k : Nat) (x y : PT N F n (k + 1)) :
    TD N F n k (x + y) = TD N F n k x + TD N F n k y := by
  funext p
  cases p with
  | zero => exact (add_zero (0 : (T N F n 0 (k + 0)).Carrier)).symm
  | succ m =>
    show TD N F n k (x + y) (m + 1) =
      TD N F n k x (m + 1) + TD N F n k y (m + 1)
    rw [D_succ, D_succ, D_succ]
    rw [show (x + y) m = x m + y m from rfl, trF_add, dCosF_add, sa_add]
    simp only [zero_add]

theorem D_zero' (n k : Nat) : TD N F n k 0 = 0 := by
  have h := D_add N F n k 0 0
  rw [add_zero] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

theorem D_sq (n k : Nat) (x : PT N F n (k + 2)) :
    TD N F n k (TD N F n (k + 1) x) = 0 := by
  funext p
  by_cases hp : k + p = n
  · cases p with
    | zero => rfl
    | succ m =>
      apply cg_inj (eqT N F hp)
      show pr N F n k (m + 1) hp (TD N F n k (TD N F n (k + 1) x)) = cg (eqT N F hp) 0
      rw [cg_zero, KF N F n k m hp (by omega), DD N F n (k + 1) m (by omega), sa_zero]
  · exact T_sub N F hp _ _

theorem Z0_iff (n : Nat) (x : PT N F n 0) :
    (totalZeroSubgroup (X N F n)).mem x ↔
      (cechDelta N F n).toFun (pr N F n 0 n (Nat.zero_add n) x) = 0 := by
  constructor
  · intro hx
    have h := hx n
    change (0 : (T N F n (n + 1) n).Carrier) + signAct (T N F n (n + 1) n) n
      (dCosF N F n n n (cg (congrArg (T N F n n) (Nat.zero_add n)) (x n))) = 0 at h
    rw [zero_add, sa_eq_zero] at h
    unfold dCosF at h
    rw [dif_pos rfl, cg_eq_zero, cg_cg] at h
    exact h
  · intro hc m
    change (0 : (T N F n (m + 1) m).Carrier) + signAct (T N F n (m + 1) m) m
      (dCosF N F n m m (cg (congrArg (T N F n m) (Nat.zero_add m)) (x m))) = 0
    rw [zero_add, sa_eq_zero]
    unfold dCosF
    split_ifs with hm
    · subst hm
      rw [cg_eq_zero, cg_cg]
      exact hc
    · rfl

theorem dZeroMem (n : Nat) (w : PT N F n 1) :
    (totalZeroSubgroup (X N F n)).mem (TD N F n 0 w) :=
  (Z0_iff N F n _).2 (DD N F n 0 n (Nat.zero_add n) w)

def Tot (n : Nat) : ChainComplex where
  deg k := totalConnDegGrp (X N F n) k
  d k := match k with
    | 0 => { toFun := fun w => ⟨TD N F n 0 w, dZeroMem N F n w⟩
             map_add := fun x y => Subtype.ext (D_add N F n 0 x y) }
    | k + 1 => { toFun := TD N F n (k + 1), map_add := D_add N F n (k + 1) }
  d_sq k x := match k with
    | 0 => Subtype.ext (D_sq N F n 0 x)
    | k + 1 => D_sq N F n (k + 1) x

end P2
end OMA.P_mo_259930
namespace OMA.P_mo_259930

def qmap {A1 A2 : AbGrp} {S1 : SubgroupPred A1} {S2 : SubgroupPred A2} (φ : AbHom A1 A2)
    (hφ : ∀ x, S1.mem x → S2.mem (φ.toFun x)) :
    AbHom (QuotientAbGrp A1 S1) (QuotientAbGrp A2 S2) where
  toFun := Quot.lift (fun x => Quot.mk _ (φ.toFun x)) (fun a b hab => Quot.sound (by
      show S2.mem (A2.add (φ.toFun a) (A2.neg (φ.toFun b)))
      have := hφ _ hab
      rwa [show A1.add a (A1.neg b) = a + -b from rfl, hom_add, hom_neg] at this))
  map_add x y := by
    induction x using Quot.ind
    induction y using Quot.ind
    exact congrArg (Quot.mk _) (φ.map_add _ _)

def quotIso {A1 A2 : AbGrp} {S1 : SubgroupPred A1} {S2 : SubgroupPred A2} (φ : AbHom A1 A2)
    (ψ : AbHom A2 A1) (hφ : ∀ x, S1.mem x → S2.mem (φ.toFun x))
    (hψ : ∀ y, S2.mem y → S1.mem (ψ.toFun y)) (h1 : ∀ x, ψ.toFun (φ.toFun x) = x)
    (h2 : ∀ y, φ.toFun (ψ.toFun y) = y) : AbIso (QuotientAbGrp A1 S1) (QuotientAbGrp A2 S2) where
  toHom := qmap φ hφ
  invHom := qmap ψ hψ
  left_inv q := by
    induction q using Quot.ind
    exact congrArg (Quot.mk _) (h1 _)
  right_inv q := by
    induction q using Quot.ind
    exact congrArg (Quot.mk _) (h2 _)

def isoZero (Q : AbGrp) (h : ∀ x : Q.Carrier, Q.zero = x) : AbIso Q ZeroAbGrp where
  toHom := zeroHom Q ZeroAbGrp
  invHom := zeroHom ZeroAbGrp Q
  left_inv x := h x
  right_inv _ := rfl

def quotToB {A B : AbGrp} {S : SubgroupPred A} (f : AbHom A B) (g : AbHom B A)
    (hf : ∀ x, S.mem x → f.toFun x = 0) (hfg : ∀ b, f.toFun (g.toFun b) = b)
    (hgf : ∀ x, S.mem (g.toFun (f.toFun x) + -x)) : AbIso (QuotientAbGrp A S) B where
  toHom := ⟨Quot.lift f.toFun (fun a b hab => by
      have := hf _ hab
      rw [show A.add a (A.neg b) = a + -b from rfl, hom_add, hom_neg] at this
      exact add_neg_eq_zero.mp this), by
    intro x y
    induction x using Quot.ind
    induction y using Quot.ind
    exact f.map_add _ _⟩
  invHom := ⟨fun b => Quot.mk _ (g.toFun b), fun x y => congrArg (Quot.mk _) (g.map_add x y)⟩
  left_inv q := by
    induction q using Quot.ind
    exact Quot.sound (hgf _)
  right_inv b := hfg b

def isoSymm {A B : AbGrp} (e : AbIso A B) : AbIso B A := ⟨e.invHom, e.toHom, e.right_inv, e.left_inv⟩

def isoTrans {A B C : AbGrp} (e1 : AbIso A B) (e2 : AbIso B C) : AbIso A C where
  toHom := ⟨fun x => e2.toHom.toFun (e1.toHom.toFun x), fun x y => by
    rw [e1.toHom.map_add, e2.toHom.map_add]⟩
  invHom := ⟨fun x => e1.invHom.toFun (e2.invHom.toFun x), fun x y => by
    rw [e2.invHom.map_add, e1.invHom.map_add]⟩
  left_inv x := by simp only [e2.left_inv, e1.left_inv]
  right_inv x := by simp only [e1.right_inv, e2.right_inv]

def loopIso (C : ChainComplex) : (i : Nat) → AbIso (HomologyGrp (loopComplex C) i) (HomologyGrp C (i + 1))
  | 0 => quotIso ⟨fun z => z.val, fun _ _ => rfl⟩ ⟨fun y => ⟨y, trivial⟩, fun _ _ => rfl⟩
      (fun _ ⟨w, hw⟩ => ⟨w, congrArg Subtype.val hw⟩) (fun _ ⟨w, hw⟩ => ⟨w, Subtype.ext hw⟩)
      (fun _ => rfl) (fun _ => rfl)
  | 1 => quotIso ⟨fun z => ⟨z.val, congrArg Subtype.val z.property⟩, fun _ _ => rfl⟩
      ⟨fun y => ⟨y.val, Subtype.ext y.property⟩, fun _ _ => rfl⟩
      (fun _ h => h) (fun _ h => h) (fun _ => rfl) (fun _ => rfl)
  | _ + 2 => quotIso ⟨fun z => ⟨z.val, z.property⟩, fun _ _ => rfl⟩
      ⟨fun y => ⟨y.val, y.property⟩, fun _ _ => rfl⟩
      (fun _ h => h) (fun _ h => h) (fun _ => rfl) (fun _ => rfl)

section P2b
variable (N : CoverNerve) (F : CechPresheaf N)

theorem pr_add (n k p : Nat) (h : k + p = n) (x y : PT N F n k) :
    pr N F n k p h (x + y) = pr N F n k p h x + pr N F n k p h y := cg_add _ _ _

theorem pr_zero' (n k p : Nat) (h : k + p = n) : pr N F n k p h (0 : PT N F n k) = 0 := cg_zero _

theorem inj_add (n k p : Nat) (h : k + p = n) (c d : (CechCochainGrp N F p).Carrier) :
    inj N F n k p h (c + d) = inj N F n k p h c + inj N F n k p h d := by
  funext q
  show inj N F n k p h (c + d) q = inj N F n k p h c q + inj N F n k p h d q
  unfold inj
  split_ifs
  · rw [cg_add, cg_add]
  · exact (add_zero _).symm

theorem inj_zero' (n k p : Nat) (h : k + p = n) : inj N F n k p h 0 = (0 : PT N F n k) :=
  inj_zero N F n k p h

def iso0 (n : Nat) : AbIso (HomologyGrp (Tot N F n) 0) (CechCohomGrp N F n) :=
  quotIso
    ⟨fun z => ⟨pr N F n 0 n (Nat.zero_add n) z.val.val, (Z0_iff N F n _).1 z.val.property⟩,
      fun x y => Subtype.ext (pr_add N F n 0 n (Nat.zero_add n) x.val.val y.val.val)⟩
    ⟨fun c => ⟨⟨inj N F n 0 n (Nat.zero_add n) c.val,
        (Z0_iff N F n _).2 (by rw [pr_inj]; exact c.property)⟩, trivial⟩,
      fun x y => Subtype.ext (Subtype.ext (inj_add N F n 0 n (Nat.zero_add n) x.val y.val))⟩
    (by
      intro z hz
      obtain ⟨w, hw⟩ := hz
      have hw' := congrArg Subtype.val hw
      cases n with
      | zero =>
        show pr N F 0 0 0 (Nat.zero_add 0) z.val.val = 0
        rw [← hw']
        exact cg_zero _
      | succ m =>
        refine ⟨signAct _ (0 + 1 + m) (pr N F (m + 1) (0 + 1) m (by omega) w), ?_⟩
        rw [sa_hom, ← KF N F (m + 1) 0 m (by omega) (by omega) w]
        show _ = pr N F (m + 1) 0 (m + 1) (Nat.zero_add _) z.val.val
        rw [← hw']
        rfl)
    (by
      intro c hc
      cases n with
      | zero =>
        refine ⟨0, Subtype.ext ?_⟩
        show TD N F 0 0 0 = inj N F 0 0 0 (Nat.zero_add 0) c.val
        rw [show c.val = 0 from hc, inj_zero', D_zero']
      | succ m =>
        obtain ⟨b, hb⟩ := hc
        refine ⟨inj N F (m + 1) (0 + 1) m (by omega) (signAct _ (0 + 1 + m) b), Subtype.ext ?_⟩
        show TD N F (m + 1) 0 _ = inj N F (m + 1) 0 (m + 1) (Nat.zero_add _) c.val
        apply pr_injective N F (m + 1) 0 (m + 1) (by omega)
        rw [KF N F (m + 1) 0 m (by omega) (by omega), pr_inj, pr_inj, sa_hom, sa_sa]
        exact hb)
    (fun z => Subtype.ext (Subtype.ext (inj_pr N F n 0 n (Nat.zero_add n) _)))
    (fun c => Subtype.ext (pr_inj N F n 0 n (Nat.zero_add n) _))

theorem dk_iff (n k : Nat) (x : PT N F n (k + 1)) :
    ((Tot N F n).d k).toFun x = ((Tot N F n).deg k).zero ↔ TD N F n k x = 0 := by
  cases k with
  | zero => exact ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
  | succ k => exact Iff.rfl

theorem cyc_iff (n k m : Nat) (h : k + 1 + m = n) (x : PT N F n (k + 1)) :
    (cycleSubgroup (Tot N F n) (k + 1)).mem x ↔
      (cechDelta N F m).toFun (pr N F n (k + 1) m h x) = 0 := by
  refine (dk_iff N F n k x).trans ⟨fun e => ?_, fun e => ?_⟩
  · have := KF N F n k m (by omega) h x
    rw [e, pr_zero'] at this
    exact (sa_eq_zero _ _ _).1 this.symm
  · apply pr_injective N F n k (m + 1) (by omega)
    rw [KF N F n k m (by omega) h, e, sa_zero, pr_zero']

def isoS (n k m : Nat) (h : k + 1 + m = n) :
    AbIso (HomologyGrp (Tot N F n) (k + 1)) (CechCohomGrp N F m) :=
  quotIso
    ⟨fun z => ⟨pr N F n (k + 1) m h z.val, (cyc_iff N F n k m h _).1 z.property⟩,
      fun x y => Subtype.ext (pr_add N F n (k + 1) m h x.val y.val)⟩
    ⟨fun c => ⟨inj N F n (k + 1) m h c.val, (cyc_iff N F n k m h _).2 (by rw [pr_inj]; exact c.property)⟩,
      fun x y => Subtype.ext (inj_add N F n (k + 1) m h x.val y.val)⟩
    (by
      intro z hz
      obtain ⟨w, hw⟩ := hz
      cases m with
      | zero =>
        show pr N F n (k + 1) 0 h z.val = 0
        rw [← hw]
        exact cg_zero _
      | succ j =>
        refine ⟨signAct _ (k + 1 + 1 + j) (pr N F n (k + 1 + 1) j (by omega) w), ?_⟩
        rw [sa_hom, ← KF N F n (k + 1) j h (by omega) w]
        show _ = pr N F n (k + 1) (j + 1) h z.val
        rw [← hw]
        rfl)
    (by
      intro c hc
      cases m with
      | zero =>
        refine ⟨0, ?_⟩
        show TD N F n (k + 1) 0 = inj N F n (k + 1) 0 h c.val
        rw [show c.val = 0 from hc, inj_zero', D_zero']
      | succ j =>
        obtain ⟨b, hb⟩ := hc
        refine ⟨inj N F n (k + 1 + 1) j (by omega) (signAct _ (k + 1 + 1 + j) b), ?_⟩
        show TD N F n (k + 1) _ = inj N F n (k + 1) (j + 1) h c.val
        apply pr_injective N F n (k + 1) (j + 1) h
        rw [KF N F n (k + 1) j h (by omega), pr_inj, pr_inj, sa_hom, sa_sa]
        exact hb)
    (fun z => Subtype.ext (inj_pr N F n (k + 1) m h _))
    (fun c => Subtype.ext (pr_inj N F n (k + 1) m h _))

def isoBig (n k : Nat) (hi : n < k + 1) : AbIso (HomologyGrp (Tot N F n) (k + 1)) ZeroAbGrp :=
  isoZero _ (fun q => by
    induction q using Quot.ind
    apply Quot.sound
    exact ⟨0, funext fun p => T_sub N F (by omega) _ _⟩)

theorem part2 : ∃ (X : Nat → CosimpChainComplex) (Tot : Nat → ChainComplex)
        (hterm : ∀ n p q, (X n).term p q = if q = n then CechCochainGrp N F p else ZeroAbGrp)
        (hdeg : ∀ n k, (Tot n).deg k = totalConnDegGrp (X n) k),
        (∀ n p (c : (CechCochainGrp N F p).Carrier),
          ((X n).dCosimp p n).toFun
            (((hterm n p n).trans (if_pos rfl)).symm ▸ c) =
          (((hterm n (p + 1) n).trans (if_pos rfl)).symm ▸ (cechDelta N F p).toFun c)) ∧
        (∀ n (x : (totalConnDegGrp (X n) 1).Carrier) (p : Nat),
          (((hdeg n 0) ▸ ((Tot n).d 0).toFun ((hdeg n 1).symm ▸ x)).val p) =
          totalDiffFun (X n) 0 x p) ∧
        (∀ n k (x : (totalConnDegGrp (X n) (k + 2)).Carrier) (p : Nat),
          (((hdeg n (k + 1)) ▸ ((Tot n).d (k + 1)).toFun ((hdeg n (k + 2)).symm ▸ x)) p) =
          totalDiffFun (X n) (k + 1) x p) ∧
        (∀ n i, i ≤ n → Nonempty (AbIso (HomologyGrp (Tot n) i) (CechCohomGrp N F (n - i)))) ∧
        (∀ n i, n < i → Nonempty (AbIso (HomologyGrp (Tot n) i) ZeroAbGrp)) ∧
        (∀ n i, Nonempty (AbIso (HomologyGrp (loopComplex (Tot (n + 1))) i) (HomologyGrp (Tot n) i))) := by
  have c1 : ∀ n i, i ≤ n → Nonempty (AbIso (HomologyGrp (Tot N F n) i) (CechCohomGrp N F (n - i))) := by
    intro n i hi
    cases i with
    | zero => exact ⟨iso0 N F n⟩
    | succ k => exact ⟨isoS N F n k (n - (k + 1)) (by omega)⟩
  have c2 : ∀ n i, n < i → Nonempty (AbIso (HomologyGrp (Tot N F n) i) ZeroAbGrp) := by
    intro n i hi
    cases i with
    | zero => omega
    | succ k => exact ⟨isoBig N F n k hi⟩
  refine ⟨X N F, Tot N F, fun _ _ _ => rfl, fun _ _ => rfl, ?_, fun _ _ _ => rfl,
    fun _ _ _ _ => rfl, c1, c2, ?_⟩
  · intro n p c
    show dCosF N F n p n (cg (U := CechCochainGrp N F p) (V := T N F n p n) (eqT N F rfl).symm c) =
      cg (U := CechCochainGrp N F (p + 1)) (V := T N F n (p + 1) n) (eqT N F rfl).symm
        ((cechDelta N F p).toFun c)
    unfold dCosF
    rw [dif_pos rfl, cg_cg, cg_self]
  · intro n i
    rcases Nat.lt_or_ge n i with h | h
    · obtain ⟨e1⟩ := c2 (n + 1) (i + 1) (by omega)
      obtain ⟨e2⟩ := c2 n i h
      exact ⟨isoTrans (isoTrans (loopIso _ i) e1) (isoSymm e2)⟩
    · obtain ⟨e1⟩ := c1 (n + 1) (i + 1) (by omega)
      obtain ⟨e2⟩ := c1 n i h
      rw [show n + 1 - (i + 1) = n - i by omega] at e1
      exact ⟨isoTrans (isoTrans (loopIso _ i) e1) (isoSymm e2)⟩

end P2b
end OMA.P_mo_259930
namespace OMA.P_mo_259930

theorem sval_add {A : AbGrp} {S : SubgroupPred A} (x y : (SubgroupAbGrp A S).Carrier) :
    (x + y).val = x.val + y.val := rfl
theorem sval_neg {A : AbGrp} {S : SubgroupPred A} (x : (SubgroupAbGrp A S).Carrier) :
    (-x).val = -x.val := rfl
theorem sval_zero {A : AbGrp} {S : SubgroupPred A} :
    (0 : (SubgroupAbGrp A S).Carrier).val = 0 := rfl

def ev {N : CoverNerve} {p : Nat} (x : (CechCochainGrp N (constPresheaf N IntAbGrp) p).Carrier)
    (s : N.Simplex p) : Int := x s
def mk {N : CoverNerve} {p : Nat} (f : N.Simplex p → Int) :
    (CechCochainGrp N (constPresheaf N IntAbGrp) p).Carrier := f

section P3
variable {N : CoverNerve} {p : Nat}
theorem ev_mk (f : N.Simplex p → Int) (s : N.Simplex p) : ev (mk f) s = f s := rfl
theorem ev_add (u v : (CechCochainGrp N (constPresheaf N IntAbGrp) p).Carrier) (s : N.Simplex p) :
    ev (u + v) s = ev u s + ev v s := rfl
theorem ev_neg (u : (CechCochainGrp N (constPresheaf N IntAbGrp) p).Carrier) (s : N.Simplex p) :
    ev (-u) s = -ev u s := rfl
theorem ev_zero (s : N.Simplex p) :
    ev (0 : (CechCochainGrp N (constPresheaf N IntAbGrp) p).Carrier) s = 0 := rfl
theorem ev_ext {u v : (CechCochainGrp N (constPresheaf N IntAbGrp) p).Carrier}
    (h : ∀ s, ev u s = ev v s) : u = v := funext h

theorem cd0 (b : (CechCochainGrp N (constPresheaf N IntAbGrp) 0).Carrier) (s : N.Simplex 1) :
    ev ((cechDelta N (constPresheaf N IntAbGrp) 0).toFun b) s = ev b (N.face 0 s) - ev b (N.face 1 s) := by
  show (0 + ev b (N.face 0 s)) + -(ev b (N.face 1 s)) = _
  omega

theorem cd1 (b : (CechCochainGrp N (constPresheaf N IntAbGrp) 1).Carrier) (s : N.Simplex 2) :
    ev ((cechDelta N (constPresheaf N IntAbGrp) 1).toFun b) s =
      ev b (N.face 0 s) - ev b (N.face 1 s) + ev b (N.face 2 s) := by
  show ((0 + ev b (N.face 0 s)) + -(ev b (N.face 1 s))) + ev b (N.face 2 s) = _
  omega
end P3

theorem fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ s, P s := by
  intro s
  match s with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

theorem fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ s, P s := by
  intro s
  match s with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

theorem fin6 {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ s, P s := by
  intro s
  match s with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4
  | ⟨5, _⟩ => exact h5

abbrev CC (p : Nat) := CechCochainGrp circleNerve (constPresheaf circleNerve IntAbGrp) p
abbrev SC (p : Nat) := CechCochainGrp sphereNerve (constPresheaf sphereNerve IntAbGrp) p
abbrev cδ (p : Nat) := cechDelta circleNerve (constPresheaf circleNerve IntAbGrp) p
abbrev sδ (p : Nat) := cechDelta sphereNerve (constPresheaf sphereNerve IntAbGrp) p

theorem ce0 (b : (CC 0).Carrier) : ev ((cδ 0).toFun b) (0 : Fin 3) = ev b (1 : Fin 3) - ev b (0 : Fin 3) := cd0 b _
theorem ce1 (b : (CC 0).Carrier) : ev ((cδ 0).toFun b) (1 : Fin 3) = ev b (2 : Fin 3) - ev b (0 : Fin 3) := cd0 b _
theorem ce2 (b : (CC 0).Carrier) : ev ((cδ 0).toFun b) (2 : Fin 3) = ev b (2 : Fin 3) - ev b (1 : Fin 3) := cd0 b _

theorem se0 (b : (SC 0).Carrier) : ev ((sδ 0).toFun b) (0 : Fin 6) = ev b (1 : Fin 4) - ev b (0 : Fin 4) := cd0 b _
theorem se1 (b : (SC 0).Carrier) : ev ((sδ 0).toFun b) (1 : Fin 6) = ev b (2 : Fin 4) - ev b (0 : Fin 4) := cd0 b _
theorem se2 (b : (SC 0).Carrier) : ev ((sδ 0).toFun b) (2 : Fin 6) = ev b (3 : Fin 4) - ev b (0 : Fin 4) := cd0 b _
theorem se3 (b : (SC 0).Carrier) : ev ((sδ 0).toFun b) (3 : Fin 6) = ev b (2 : Fin 4) - ev b (1 : Fin 4) := cd0 b _
theorem se4 (b : (SC 0).Carrier) : ev ((sδ 0).toFun b) (4 : Fin 6) = ev b (3 : Fin 4) - ev b (1 : Fin 4) := cd0 b _
theorem se5 (b : (SC 0).Carrier) : ev ((sδ 0).toFun b) (5 : Fin 6) = ev b (3 : Fin 4) - ev b (2 : Fin 4) := cd0 b _

theorem st0 (b : (SC 1).Carrier) : ev ((sδ 1).toFun b) (0 : Fin 4) =
    ev b (3 : Fin 6) - ev b (1 : Fin 6) + ev b (0 : Fin 6) := cd1 b _
theorem st1 (b : (SC 1).Carrier) : ev ((sδ 1).toFun b) (1 : Fin 4) =
    ev b (4 : Fin 6) - ev b (2 : Fin 6) + ev b (0 : Fin 6) := cd1 b _
theorem st2 (b : (SC 1).Carrier) : ev ((sδ 1).toFun b) (2 : Fin 4) =
    ev b (5 : Fin 6) - ev b (2 : Fin 6) + ev b (1 : Fin 6) := cd1 b _
theorem st3 (b : (SC 1).Carrier) : ev ((sδ 1).toFun b) (3 : Fin 4) =
    ev b (5 : Fin 6) - ev b (4 : Fin 6) + ev b (3 : Fin 6) := cd1 b _

def circH1 : AbIso (CechCohomGrp circleNerve (constPresheaf circleNerve IntAbGrp) 1) IntAbGrp :=
  quotToB
    ⟨fun x => ev x.val (0 : Fin 3) - ev x.val (1 : Fin 3) + ev x.val (2 : Fin 3), fun x y => by
      show (ev x.val (0 : Fin 3) + ev y.val (0 : Fin 3)) - (ev x.val (1 : Fin 3) + ev y.val (1 : Fin 3)) +
          (ev x.val (2 : Fin 3) + ev y.val (2 : Fin 3)) =
        (ev x.val (0 : Fin 3) - ev x.val (1 : Fin 3) + ev x.val (2 : Fin 3)) +
        (ev y.val (0 : Fin 3) - ev y.val (1 : Fin 3) + ev y.val (2 : Fin 3))
      omega⟩
    ⟨fun n => ⟨mk (N := circleNerve) (p := 1) (fun s : Fin 3 => if s.val = 0 then n else 0), funext fun s => Empty.elim s⟩,
      fun m n => Subtype.ext (ev_ext fun s => by
        show (if (s : Fin 3).val = 0 then m + n else 0) =
          (if (s : Fin 3).val = 0 then m else 0) + (if (s : Fin 3).val = 0 then n else 0)
        split <;> simp)⟩
    (fun x ⟨b, hb⟩ => by
      have k0 : ev ((cδ 0).toFun b) (0 : Fin 3) = ev x.val (0 : Fin 3) := congrArg (fun (u : (CC 1).Carrier) => ev u (0 : Fin 3)) hb
      have k1 : ev ((cδ 0).toFun b) (1 : Fin 3) = ev x.val (1 : Fin 3) := congrArg (fun (u : (CC 1).Carrier) => ev u (1 : Fin 3)) hb
      have k2 : ev ((cδ 0).toFun b) (2 : Fin 3) = ev x.val (2 : Fin 3) := congrArg (fun (u : (CC 1).Carrier) => ev u (2 : Fin 3)) hb
      have e0 := ce0 b
      have e1 := ce1 b
      have e2 := ce2 b
      show ev x.val (0 : Fin 3) - ev x.val (1 : Fin 3) + ev x.val (2 : Fin 3) = 0
      omega)
    (fun n => by
      show (if (0 : Fin 3).val = 0 then n else 0) - (if (1 : Fin 3).val = 0 then n else 0) +
        (if (2 : Fin 3).val = 0 then n else 0) = n
      simp)
    (fun x => ⟨mk (N := circleNerve) (p := 1) (fun s : Fin 3 => if s.val = 0 then 0 else if s.val = 1 then
        ev x.val (2 : Fin 3) - ev x.val (1 : Fin 3) else -ev x.val (1 : Fin 3)), by
      refine ev_ext (fin3 ?_ ?_ ?_)
      · refine (ce0 _).trans ?_
        show (ev x.val (2 : Fin 3) - ev x.val (1 : Fin 3)) - 0 =
          (ev x.val (0 : Fin 3) - ev x.val (1 : Fin 3) + ev x.val (2 : Fin 3)) + -ev x.val (0 : Fin 3)
        omega
      · refine (ce1 _).trans ?_
        show (-ev x.val (1 : Fin 3)) - 0 = 0 + -ev x.val (1 : Fin 3)
        omega
      · refine (ce2 _).trans ?_
        show (-ev x.val (1 : Fin 3)) - (ev x.val (2 : Fin 3) - ev x.val (1 : Fin 3)) = 0 + -ev x.val (2 : Fin 3)
        omega⟩)

def circH0 : AbIso (CechCohomGrp circleNerve (constPresheaf circleNerve IntAbGrp) 0) IntAbGrp :=
  quotToB
    ⟨fun x => ev x.val (0 : Fin 3), fun x y => rfl⟩
    ⟨fun n => ⟨mk (fun _ => n), ev_ext fun s => by
        refine (cd0 _ s).trans ?_
        show n - n = 0
        exact sub_self n⟩,
      fun m n => Subtype.ext (ev_ext fun s => rfl)⟩
    (fun x hx => by
      show ev x.val (0 : Fin 3) = 0
      exact congrArg (fun (u : (CC 0).Carrier) => ev u (0 : Fin 3)) hx)
    (fun n => rfl)
    (fun x => by
      have z0 : ev ((cδ 0).toFun x.val) (0 : Fin 3) = 0 := congrArg (fun (u : (CC 1).Carrier) => ev u (0 : Fin 3)) x.property
      have z1 : ev ((cδ 0).toFun x.val) (1 : Fin 3) = 0 := congrArg (fun (u : (CC 1).Carrier) => ev u (1 : Fin 3)) x.property
      have e0 := ce0 x.val
      have e1 := ce1 x.val
      show _ = _
      refine ev_ext (fin3 ?_ ?_ ?_)
      · show ev x.val (0 : Fin 3) + -ev x.val (0 : Fin 3) = 0
        omega
      · show ev x.val (0 : Fin 3) + -ev x.val (1 : Fin 3) = 0
        omega
      · show ev x.val (0 : Fin 3) + -ev x.val (2 : Fin 3) = 0
        omega)

def circH2 : AbIso (CechCohomGrp circleNerve (constPresheaf circleNerve IntAbGrp) 2) ZeroAbGrp :=
  isoZero _ (fun q => by
    induction q using Quot.ind
    apply Quot.sound
    exact ⟨0, funext fun s => Empty.elim s⟩)

def sphH2 : AbIso (CechCohomGrp sphereNerve (constPresheaf sphereNerve IntAbGrp) 2) IntAbGrp :=
  quotToB
    ⟨fun x => ev x.val (0 : Fin 4) - ev x.val (1 : Fin 4) + ev x.val (2 : Fin 4) - ev x.val (3 : Fin 4),
      fun x y => by
      show (ev x.val (0 : Fin 4) + ev y.val (0 : Fin 4)) - (ev x.val (1 : Fin 4) + ev y.val (1 : Fin 4)) +
          (ev x.val (2 : Fin 4) + ev y.val (2 : Fin 4)) - (ev x.val (3 : Fin 4) + ev y.val (3 : Fin 4)) =
        (ev x.val (0 : Fin 4) - ev x.val (1 : Fin 4) + ev x.val (2 : Fin 4) - ev x.val (3 : Fin 4)) +
        (ev y.val (0 : Fin 4) - ev y.val (1 : Fin 4) + ev y.val (2 : Fin 4) - ev y.val (3 : Fin 4))
      omega⟩
    ⟨fun n => ⟨mk (N := sphereNerve) (p := 2) (fun s : Fin 4 => if s.val = 0 then n else 0), funext fun s => Empty.elim s⟩,
      fun m n => Subtype.ext (ev_ext fun s => by
        show (if (s : Fin 4).val = 0 then m + n else 0) =
          (if (s : Fin 4).val = 0 then m else 0) + (if (s : Fin 4).val = 0 then n else 0)
        split <;> simp)⟩
    (fun x ⟨b, hb⟩ => by
      have k0 : ev ((sδ 1).toFun b) (0 : Fin 4) = ev x.val (0 : Fin 4) := congrArg (fun (u : (SC 2).Carrier) => ev u (0 : Fin 4)) hb
      have k1 : ev ((sδ 1).toFun b) (1 : Fin 4) = ev x.val (1 : Fin 4) := congrArg (fun (u : (SC 2).Carrier) => ev u (1 : Fin 4)) hb
      have k2 : ev ((sδ 1).toFun b) (2 : Fin 4) = ev x.val (2 : Fin 4) := congrArg (fun (u : (SC 2).Carrier) => ev u (2 : Fin 4)) hb
      have k3 : ev ((sδ 1).toFun b) (3 : Fin 4) = ev x.val (3 : Fin 4) := congrArg (fun (u : (SC 2).Carrier) => ev u (3 : Fin 4)) hb
      have e0 := st0 b
      have e1 := st1 b
      have e2 := st2 b
      have e3 := st3 b
      show ev x.val (0 : Fin 4) - ev x.val (1 : Fin 4) + ev x.val (2 : Fin 4) - ev x.val (3 : Fin 4) = 0
      omega)
    (fun n => by
      show (if (0 : Fin 4).val = 0 then n else 0) - (if (1 : Fin 4).val = 0 then n else 0) +
        (if (2 : Fin 4).val = 0 then n else 0) - (if (3 : Fin 4).val = 0 then n else 0) = n
      simp)
    (fun x => ⟨mk (N := sphereNerve) (p := 1) (fun e : Fin 6 => if e.val = 3 then -ev x.val (1 : Fin 4) + ev x.val (2 : Fin 4) - ev x.val (3 : Fin 4)
        else if e.val = 4 then -ev x.val (1 : Fin 4) else if e.val = 5 then -ev x.val (2 : Fin 4) else 0), by
      refine ev_ext (fin4 ?_ ?_ ?_ ?_)
      · refine (st0 _).trans ?_
        show (-ev x.val (1 : Fin 4) + ev x.val (2 : Fin 4) - ev x.val (3 : Fin 4)) - 0 + 0 =
          (ev x.val (0 : Fin 4) - ev x.val (1 : Fin 4) + ev x.val (2 : Fin 4) - ev x.val (3 : Fin 4)) +
            -ev x.val (0 : Fin 4)
        omega
      · refine (st1 _).trans ?_
        show (-ev x.val (1 : Fin 4)) - 0 + 0 = 0 + -ev x.val (1 : Fin 4)
        omega
      · refine (st2 _).trans ?_
        show (-ev x.val (2 : Fin 4)) - 0 + 0 = 0 + -ev x.val (2 : Fin 4)
        omega
      · refine (st3 _).trans ?_
        show (-ev x.val (2 : Fin 4)) - (-ev x.val (1 : Fin 4)) +
            (-ev x.val (1 : Fin 4) + ev x.val (2 : Fin 4) - ev x.val (3 : Fin 4)) = 0 + -ev x.val (3 : Fin 4)
        omega⟩)

def sphH1 : AbIso (CechCohomGrp sphereNerve (constPresheaf sphereNerve IntAbGrp) 1) ZeroAbGrp :=
  isoZero _ (fun q => by
    induction q using Quot.ind with
    | _ a =>
    apply Quot.sound
    have z0 : ev ((sδ 1).toFun a.val) (0 : Fin 4) = 0 := congrArg (fun (u : (SC 2).Carrier) => ev u (0 : Fin 4)) a.property
    have z1 : ev ((sδ 1).toFun a.val) (1 : Fin 4) = 0 := congrArg (fun (u : (SC 2).Carrier) => ev u (1 : Fin 4)) a.property
    have z2 : ev ((sδ 1).toFun a.val) (2 : Fin 4) = 0 := congrArg (fun (u : (SC 2).Carrier) => ev u (2 : Fin 4)) a.property
    have e0 := st0 a.val
    have e1 := st1 a.val
    have e2 := st2 a.val
    refine ⟨mk (N := sphereNerve) (p := 0) (fun v : Fin 4 => if v.val = 0 then 0 else if v.val = 1 then -ev a.val (0 : Fin 6)
      else if v.val = 2 then -ev a.val (1 : Fin 6) else -ev a.val (2 : Fin 6)), ?_⟩
    refine ev_ext (fin6 ?_ ?_ ?_ ?_ ?_ ?_)
    · refine (se0 _).trans ?_
      show (-ev a.val (0 : Fin 6)) - 0 = 0 + -ev a.val (0 : Fin 6)
      omega
    · refine (se1 _).trans ?_
      show (-ev a.val (1 : Fin 6)) - 0 = 0 + -ev a.val (1 : Fin 6)
      omega
    · refine (se2 _).trans ?_
      show (-ev a.val (2 : Fin 6)) - 0 = 0 + -ev a.val (2 : Fin 6)
      omega
    · refine (se3 _).trans ?_
      show (-ev a.val (1 : Fin 6)) - (-ev a.val (0 : Fin 6)) = 0 + -ev a.val (3 : Fin 6)
      omega
    · refine (se4 _).trans ?_
      show (-ev a.val (2 : Fin 6)) - (-ev a.val (0 : Fin 6)) = 0 + -ev a.val (4 : Fin 6)
      omega
    · refine (se5 _).trans ?_
      show (-ev a.val (2 : Fin 6)) - (-ev a.val (1 : Fin 6)) = 0 + -ev a.val (5 : Fin 6)
      omega)

def sphH0 : AbIso (CechCohomGrp sphereNerve (constPresheaf sphereNerve IntAbGrp) 0) IntAbGrp :=
  quotToB
    ⟨fun x => ev x.val (0 : Fin 4), fun x y => rfl⟩
    ⟨fun n => ⟨mk (fun _ => n), ev_ext fun s => by
        refine (cd0 _ s).trans ?_
        show n - n = 0
        exact sub_self n⟩,
      fun m n => Subtype.ext (ev_ext fun s => rfl)⟩
    (fun x hx => by
      show ev x.val (0 : Fin 4) = 0
      exact congrArg (fun (u : (SC 0).Carrier) => ev u (0 : Fin 4)) hx)
    (fun n => rfl)
    (fun x => by
      have z0 : ev ((sδ 0).toFun x.val) (0 : Fin 6) = 0 := congrArg (fun (u : (SC 1).Carrier) => ev u (0 : Fin 6)) x.property
      have z1 : ev ((sδ 0).toFun x.val) (1 : Fin 6) = 0 := congrArg (fun (u : (SC 1).Carrier) => ev u (1 : Fin 6)) x.property
      have z2 : ev ((sδ 0).toFun x.val) (2 : Fin 6) = 0 := congrArg (fun (u : (SC 1).Carrier) => ev u (2 : Fin 6)) x.property
      have e0 := se0 x.val
      have e1 := se1 x.val
      have e2 := se2 x.val
      show _ = _
      refine ev_ext (fin4 ?_ ?_ ?_ ?_)
      · show ev x.val (0 : Fin 4) + -ev x.val (0 : Fin 4) = 0
        omega
      · show ev x.val (0 : Fin 4) + -ev x.val (1 : Fin 4) = 0
        omega
      · show ev x.val (0 : Fin 4) + -ev x.val (2 : Fin 4) = 0
        omega
      · show ev x.val (0 : Fin 4) + -ev x.val (3 : Fin 4) = 0
        omega)

end OMA.P_mo_259930

theorem OMA.solution : type_of% @OMA.S_mo_259930.main := by
  refine ⟨fun N F p c => OMA.P_mo_259930.part1 F p c, fun N F => OMA.P_mo_259930.part2 N F,
    ⟨OMA.P_mo_259930.circH1⟩, ⟨OMA.P_mo_259930.circH0⟩, ⟨OMA.P_mo_259930.circH2⟩,
    ⟨OMA.P_mo_259930.sphH2⟩, ⟨OMA.P_mo_259930.sphH1⟩, ⟨OMA.P_mo_259930.sphH0⟩⟩
