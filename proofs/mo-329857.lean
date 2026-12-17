import OMAStatements.S_mo_329857
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_329857

namespace OMA.P_mo_329857

variable {T : Type} (C : CRing T)

lemma right_zero (x : T) : C.add x C.zero = x := by rw [C.add_comm, C.zero_add]

lemma mul_zero' (x : T) : C.mul x C.zero = C.zero := by
  have h := C.left_distrib x C.zero C.zero
  rw [C.zero_add] at h
  have e := congrArg (fun t => C.add t (C.neg (C.mul x C.zero))) h
  rw [C.add_neg_cancel, C.add_assoc, C.add_neg_cancel, right_zero] at e
  exact e.symm

lemma zero_mul' (x : T) : C.mul C.zero x = C.zero := by rw [C.mul_comm, mul_zero']

lemma mul_one' (x : T) : C.mul x C.one = x := by rw [C.mul_comm, C.one_mul]

lemma sum_zero (m : Nat) (f : Nat → T) (h : ∀ i, i < m → f i = C.zero) :
    sumNat C m f = C.zero := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumNat, ih (fun i hi => h i (by omega)), h m (by omega), C.zero_add]

lemma sum_single (m k : Nat) (f : Nat → T) (h : ∀ i, i < m → i ≠ k → f i = C.zero) :
    sumNat C m f = if k < m then f k else C.zero := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih =>
    rw [sumNat, ih (fun i hi => h i (by omega))]
    by_cases e : m = k
    · subst k
      simp [C.zero_add]
    · rw [h m (by omega) e, right_zero]
      have he : k < m + 1 ↔ k < m := by omega
      simp only [he]

lemma mono_mul (s : T) (k : Nat) (f : PowerSeries T) (n : Nat) :
    psMul C (fun i => if i = k then s else C.zero) f n =
      if k ≤ n then C.mul s (f (n - k)) else C.zero := by
  unfold psMul
  rw [sum_single C _ k _ (fun i _ hi => by simp [hi, zero_mul' C])]
  simp [Nat.lt_succ_iff]

lemma zero_ps (f : PowerSeries T) (n : Nat) : psMul C (psZero C) f n = C.zero :=
  sum_zero C _ _ (fun _ _ => zero_mul' C _)

lemma lead (f g : PowerSeries T) (n : Nat) (h : ∀ i, i < n → f i = C.zero) :
    psMul C f g n = C.mul (f n) (g 0) := by
  change C.add (sumNat C n (fun i => C.mul (f i) (g (n - i)))) (C.mul (f n) (g (n - n))) = _
  rw [sum_zero C _ _ (fun i hi => by rw [h i hi, zero_mul']), C.zero_add, Nat.sub_self]

section Products

variable {r : Nat} {R : Fin r → Type} (D : ∀ i, CRing (R i))

lemma embed_same (i : Fin r) (x : R i) : embed D i x i = x := by simp [embed]

lemma piece (J : Ideal (prodCRing D)) (x : ProdRing r R) (hx : J.mem x) (i : Fin r) :
    (projIdeal J i).mem (x i) := by
  have h := J.mul_mem_left (embed D i (D i).one) hx
  have e : (prodCRing D).mul (embed D i (D i).one) x = embed D i (x i) := by
    funext j
    change (D j).mul (embed D i (D i).one j) (x j) = embed D i (x i) j
    by_cases he : j = i
    · subst j
      simp [embed, (D i).one_mul]
    · simp [embed, he, zero_mul' (D j)]
  change J.mem (embed D i (x i))
  rwa [← e]

lemma collect (J : Ideal (prodCRing D)) (x : ProdRing r R)
    (hx : ∀ i, (projIdeal J i).mem (x i)) : J.mem x := by
  classical
  let cut (s : Finset (Fin r)) : ProdRing r R := fun j => if j ∈ s then x j else (D j).zero
  have hc (s : Finset (Fin r)) : J.mem (cut s) := by
    induction s using Finset.induction_on with
    | empty =>
      convert J.zero_mem using 1
      funext j
      simp [cut, prodCRing]
    | @insert i s hi ih =>
      have e : (prodCRing D).add (embed D i (x i)) (cut s) = cut (insert i s) := by
        funext j
        change (D j).add (embed D i (x i) j) (cut s j) = cut (insert i s) j
        by_cases he : j = i
        · subst j
          simp [cut, embed, hi, right_zero (D i)]
        · simp [cut, embed, he, (D j).zero_add]
      exact e ▸ J.add_mem (hx i) ih
  convert hc Finset.univ using 1
  funext j
  simp [cut]

lemma proj_product (I : ∀ i, Ideal (D i)) (i : Fin r) : IdealEq (projIdeal (prodIdeal I) i) (I i) := by
  intro x
  change (∀ j, (I j).mem (embed D i x j)) ↔ (I i).mem x
  constructor
  · intro h
    simpa [embed] using h i
  · intro hx j
    by_cases e : j = i
    · subst j
      simpa [embed] using hx
    · simpa [embed, e] using (I j).zero_mem

lemma proj_principal (J : Ideal (prodCRing D)) (h : IsPrincipal J) (i : Fin r) :
    IsPrincipal (projIdeal J i) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g i, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨y, hy⟩ := (hg (embed D i x)).mp hx
    exact ⟨y i, by simpa [embed, prodCRing] using congrFun hy i⟩
  · rintro ⟨y, rfl⟩
    have hgmem : J.mem g := (hg g).mpr ⟨(prodCRing D).one, by
      funext j
      exact (mul_one' (D j) (g j)).symm⟩
    simpa only [(D i).mul_comm y (g i)] using
      (projIdeal J i).mul_mem_left y (piece D J g hgmem i)

lemma product_principal (I : ∀ i, Ideal (D i)) :
    IsPrincipal (prodIdeal I) ↔ ∀ i, IsPrincipal (I i) := by
  classical
  constructor
  · intro h i
    obtain ⟨g, hg⟩ := proj_principal D (prodIdeal I) h i
    exact ⟨g, fun x => (proj_product D I i x).symm.trans (hg x)⟩
  · intro h
    choose g hg using h
    refine ⟨g, fun x => ⟨?_, ?_⟩⟩
    · intro hx
      have hh : ∀ i, ∃ y, x i = (D i).mul (g i) y := fun i => (hg i (x i)).mp (hx i)
      choose y hy using hh
      exact ⟨y, funext hy⟩
    · rintro ⟨y, rfl⟩ i
      exact (hg i _).mpr ⟨y i, rfl⟩

lemma sum_eq {m : Nat} (n : Fin m → Nat) : (∑ i, n i) = finSumNat n := by
  induction m with
  | zero => simp [finSumNat]
  | succ m ih => rw [Fin.sum_univ_castSucc, finSumNat, ih]

lemma product_free {S : Type} {B : CRing S} (A : ∀ i, Algebra B (D i))
    (I : ∀ i, Ideal (D i)) (n : Fin r → Nat)
    (h : ∀ i, HasFreeQuotient (A i) (I i) (n i)) :
    HasFreeQuotient (prodAlgebra A) (prodIdeal I) (finSumNat n) := by
  classical
  choose nf hz ha hs hv hk using h
  let e := finSigmaFinEquiv.trans (finCongr (sum_eq n))
  refine ⟨fun x k => nf (e.symm k).1 (x (e.symm k).1) (e.symm k).2,
    fun k => hz _ _, fun x y k => ha _ _ _ _, fun s x k => hs _ _ _ _, ?_, ?_⟩
  · intro v
    choose x hx using fun i => hv i (fun j => v (e ⟨i, j⟩))
    exact ⟨x, fun k => (hx _ _).trans (congrArg v (e.apply_symm_apply k))⟩
  · intro x
    change (∀ i, (I i).mem (x i)) ↔ _
    simp only [hk]
    refine ⟨fun h k => h _ _, fun h i j => ?_⟩
    have hh := h (e ⟨i, j⟩)
    change nf (e.symm (e ⟨i, j⟩)).1 _ (e.symm (e ⟨i, j⟩)).2 = _ at hh
    rwa [e.symm_apply_apply] at hh

end Products

def branch (x : NodeRing T) (b : Bool) : PowerSeries T :=
  if b then x.val.2 else x.val.1

lemma branch_add (x y : NodeRing T) (b : Bool) (n : Nat) :
    branch ((nodeCRing C).add x y) b n = C.add (branch x b n) (branch y b n) := by
  cases b <;> rfl

lemma branch_mul (x y : NodeRing T) (b : Bool) (n : Nat) :
    branch ((nodeCRing C).mul x y) b n = psMul C (branch x b) (branch y b) n := by
  cases b <;> rfl

lemma branch_const (s : T) (b : Bool) :
    branch ((nodeAlg C).map s) b = psConst C s := by cases b <;> rfl

lemma branch_zero (x : NodeRing T) (b : Bool) : branch x b 0 = x.val.1 0 := by
  cases b
  · rfl
  · exact x.property.symm

lemma scalar_coeff (s : T) (x : NodeRing T) (b : Bool) (n : Nat) :
    branch ((nodeCRing C).mul ((nodeAlg C).map s) x) b n = C.mul s (branch x b n) := by
  rw [branch_mul, branch_const]
  change psMul C (fun i => if i = 0 then s else C.zero) (branch x b) n = _
  simpa using mono_mul C s 0 (branch x b) n

lemma node_ext (x y : NodeRing T) (h : ∀ b n, branch x b n = branch y b n) : x = y :=
  Subtype.ext (Prod.ext (funext (h false)) (funext (h true)))

lemma node_cross : (nodeCRing C).mul (nodeU C) (nodeV C) = (nodeCRing C).zero := by
  apply node_ext
  intro b n
  cases b
  · change psMul C (psVar C) (psZero C) n = C.zero
    rw [show psMul C (psVar C) (psZero C) = psMul C (psZero C) (psVar C) from (psCRing C).mul_comm _ _]
    exact zero_ps C _ _
  · exact zero_ps C _ _

lemma pow_mem (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (nodeNonPrincIdeal C a b).mem (nodePowU C a ha) ∧
    (nodeNonPrincIdeal C a b).mem (nodePowV C b hb) := by
  change ((∀ i, i < a → psPowVar C a i = C.zero) ∧ _) ∧ (_ ∧ (∀ i, i < b → psPowVar C b i = C.zero))
  exact ⟨⟨fun i hi => by simp [psPowVar, ne_of_lt hi], fun _ _ => rfl⟩,
    ⟨fun _ _ => rfl, fun i hi => by simp [psPowVar, ne_of_lt hi]⟩⟩

lemma pow_span (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) (x : NodeRing T) :
    (nodeNonPrincIdeal C a b).mem x ↔
      ∃ y z, x = (nodeCRing C).add ((nodeCRing C).mul (nodePowU C a ha) y)
        ((nodeCRing C).mul (nodePowV C b hb) z) := by
  constructor
  · intro hx
    change (∀ i, i < a → x.val.1 i = C.zero) ∧ (∀ i, i < b → x.val.2 i = C.zero) at hx
    let y : NodeRing T := ⟨(fun i => x.val.1 (i + a), fun _ => x.val.1 a), by simp⟩
    let z : NodeRing T := ⟨(fun _ => x.val.2 b, fun i => x.val.2 (i + b)), by simp⟩
    refine ⟨y, z, node_ext _ _ (fun side n => ?_)⟩
    cases side
    · change x.val.1 n = C.add (psMul C (psPowVar C a) y.val.1 n) (psMul C (psZero C) z.val.1 n)
      rw [zero_ps, right_zero]
      change x.val.1 n = psMul C (fun i => if i = a then C.one else C.zero) y.val.1 n
      rw [mono_mul]
      split
      · rename_i hn
        simp [y, C.one_mul, Nat.sub_add_cancel hn]
      · exact hx.1 n (by omega)
    · change x.val.2 n = C.add (psMul C (psZero C) y.val.2 n) (psMul C (psPowVar C b) z.val.2 n)
      rw [zero_ps, C.zero_add]
      change x.val.2 n = psMul C (fun i => if i = b then C.one else C.zero) z.val.2 n
      rw [mono_mul]
      split
      · rename_i hn
        simp [z, C.one_mul, Nat.sub_add_cancel hn]
      · exact hx.2 n (by omega)
  · rintro ⟨y, z, rfl⟩
    let I := nodeNonPrincIdeal C a b
    obtain ⟨hu, hv⟩ := pow_mem C a b ha hb
    rw [(nodeCRing C).mul_comm (nodePowU C a ha) y, (nodeCRing C).mul_comm (nodePowV C b hb) z]
    exact I.add_mem (I.mul_mem_left y hu) (I.mul_mem_left z hv)

lemma pow_free (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    HasFreeQuotient (nodeAlg C) (nodeNonPrincIdeal C a b) (a + b - 1) := by
  let e := (@finSumFinEquiv a (b - 1)).trans (finCongr (show a + (b - 1) = a + b - 1 by omega))
  let ev (x : NodeRing T) : Fin a ⊕ Fin (b - 1) → T :=
    Sum.elim (fun i => x.val.1 i) (fun j => x.val.2 (j + 1))
  refine ⟨fun x k => ev x (e.symm k), ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    change ev _ (e.symm k) = _
    cases e.symm k <;> rfl
  · intro x y k
    change ev _ (e.symm k) = C.add (ev x (e.symm k)) (ev y (e.symm k))
    cases e.symm k <;> rfl
  · intro s x k
    change ev _ (e.symm k) = C.mul s (ev x (e.symm k))
    rcases e.symm k with i | j
    · exact scalar_coeff C s x false i
    · exact scalar_coeff C s x true (j + 1)
  · intro v
    let f (n : Nat) := if hn : n < a then v (e (.inl ⟨n, hn⟩)) else C.zero
    let g (n : Nat) := if n = 0 then f 0 else
      if hn : n - 1 < b - 1 then v (e (.inr ⟨n - 1, hn⟩)) else C.zero
    refine ⟨⟨(f, g), by simp [g]⟩, fun k => ?_⟩
    have h : ∀ j, ev ⟨(f, g), by simp [g]⟩ j = v (e j) := by
      rintro (i | j)
      · simp [ev, f, i.isLt]
      · simp [ev, g, j.isLt]
    exact (h _).trans (congrArg v (e.apply_symm_apply k))
  · intro x
    change ((∀ i, i < a → x.val.1 i = C.zero) ∧ (∀ i, i < b → x.val.2 i = C.zero)) ↔ _
    constructor
    · rintro ⟨hl, hr⟩ k
      change ev x (e.symm k) = C.zero
      rcases e.symm k with i | j
      · exact hl i i.isLt
      · exact hr (j + 1) (by have := j.isLt; omega)
    · intro h
      have hh (j) : ev x j = C.zero := by simpa using h (e j)
      refine ⟨fun i hi => hh (.inl ⟨i, hi⟩), fun i hi => ?_⟩
      cases i with
      | zero => exact x.property.symm.trans (hh (.inl ⟨0, ha⟩))
      | succ i => exact hh (.inr ⟨i, by omega⟩)

variable {F : Type} (K : OMA.S_mo_329857.Field F)

lemma no_zero_product (x y : F) (hx : x ≠ K.zero) (h : K.mul x y = K.zero) : y = K.zero := by
  have e := congrArg (fun z => K.mul (K.inv x) z) h
  rwa [← K.mul_assoc, K.mul_comm (K.inv x) x, K.mul_inv_cancel x hx,
    K.one_mul, mul_zero' K.toCRing] at e

lemma pow_not_principal (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ¬ IsPrincipal (nodeNonPrincIdeal K.toCRing a b) := by
  rintro ⟨g, hg⟩
  let C := K.toCRing
  have hgmem := (hg g).mpr ⟨(nodeCRing C).one, (mul_one' (nodeCRing C) g).symm⟩
  change (∀ i, i < a → g.val.1 i = C.zero) ∧ (∀ i, i < b → g.val.2 i = C.zero) at hgmem
  obtain ⟨hu, hv⟩ := pow_mem C a b ha hb
  obtain ⟨y, hy⟩ := (hg _).mp hu
  obtain ⟨z, hz⟩ := (hg _).mp hv
  have hy1 := congrArg (fun x : NodeRing F => branch x false a) hy
  have hy2 := congrArg (fun x : NodeRing F => branch x true b) hy
  have hz2 := congrArg (fun x : NodeRing F => branch x true b) hz
  rw [branch_mul] at hy1 hy2 hz2
  change psPowVar C a a = psMul C g.val.1 y.val.1 a at hy1
  change C.zero = psMul C g.val.2 y.val.2 b at hy2
  change psPowVar C b b = psMul C g.val.2 z.val.2 b at hz2
  rw [lead C _ _ _ hgmem.1] at hy1
  rw [lead C _ _ _ hgmem.2] at hy2 hz2
  change psPowVar C a a = C.mul (g.val.1 a) (y.val.1 0) at hy1
  change C.zero = C.mul (g.val.2 b) (y.val.2 0) at hy2
  change psPowVar C b b = C.mul (g.val.2 b) (z.val.2 0) at hz2
  simp only [psPowVar, ite_true] at hy1 hz2
  have hn : g.val.2 b ≠ K.zero := by
    intro h
    rw [h, zero_mul'] at hz2
    exact K.one_ne_zero hz2
  have hy0 := no_zero_product K _ _ hn hy2.symm
  rw [y.property, hy0, mul_zero'] at hy1
  exact K.one_ne_zero hy1

lemma max_eq (a : NodeRing T) : (nodeMaxIdeal C).mem a ↔ (nodeNonPrincIdeal C 1 1).mem a := by
  change a.val.1 0 = C.zero ↔ (∀ i, i < 1 → a.val.1 i = C.zero) ∧ (∀ i, i < 1 → a.val.2 i = C.zero)
  exact ⟨fun h => ⟨fun i hi => by rwa [show i = 0 by omega],
    fun i hi => by rwa [show i = 0 by omega, ← a.property]⟩, fun h => h.1 0 (by omega)⟩

lemma length_one (I : Ideal (nodeCRing K.toCRing))
    (hm : ∀ x, I.mem x → (nodeMaxIdeal K.toCRing).mem x)
    (hf : HasFreeQuotient (nodeAlg K.toCRing) I 1) :
    IdealEq I (nodeNonPrincIdeal K.toCRing 1 1) ∧ ¬ IsPrincipal I := by
  let C := K.toCRing
  let B := nodeCRing C
  obtain ⟨nf, h0, hadd, hsm, hsurj, hker⟩ := hf
  have hfin (k : Fin 1) : k = 0 := Subsingleton.elim _ _
  have hn : nf B.one 0 ≠ C.zero := by
    intro e
    exact K.one_ne_zero (hm B.one ((hker _).mpr (fun k => by rwa [hfin k])))
  have he : IdealEq I (nodeNonPrincIdeal C 1 1) := by
    intro x
    refine (show I.mem x ↔ (nodeMaxIdeal C).mem x from ⟨hm x, ?_⟩).trans (max_eq C x)
    intro hx
    change x.val.1 0 = C.zero at hx
    let q := nf B.one 0
    let s := C.mul (C.neg (nf x 0)) (K.inv q)
    have hs : C.mul s q = C.neg (nf x 0) := by
      dsimp only [s]
      rw [C.mul_assoc, C.mul_comm (K.inv q), K.mul_inv_cancel q hn, mul_one']
    have hmap : nf ((nodeAlg C).map s) 0 = C.mul s q := by
      rw [← mul_one' B ((nodeAlg C).map s)]
      exact hsm s B.one 0
    have hsum : I.mem (B.add x ((nodeAlg C).map s)) := by
      apply (hker _).mpr
      intro k
      rw [hfin k, hadd, hmap, hs, C.add_neg_cancel]
    have hz := hm _ hsum
    change C.add (x.val.1 0) (psConst C s 0) = C.zero at hz
    simp [hx, psConst, C.zero_add] at hz
    rw [hz, zero_mul'] at hs
    apply (hker x).mpr
    intro k
    rw [hfin k]
    have hh := C.add_neg_cancel (nf x 0)
    rwa [← hs, right_zero] at hh
  refine ⟨he, fun ⟨g, hg⟩ => pow_not_principal K 1 1 (by omega) (by omega) ⟨g, fun x => ?_⟩⟩
  exact (he x).symm.trans (hg x)

end OMA.P_mo_329857

open OMA.P_mo_329857

theorem OMA.solution : type_of% @OMA.S_mo_329857.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r R D
    exact ⟨fun J x => ⟨collect D J x, fun h i => piece D J x h i⟩,
      proj_product D, product_principal D, fun _ _ A I n => product_free D A I n⟩
  · intro F K
    exact ⟨node_cross K.toCRing, fun a b ha hb => ⟨pow_span K.toCRing a b ha hb,
      pow_free K.toCRing a b ha hb, pow_not_principal K a b ha hb⟩, length_one K⟩
  · intro F K r n ⟨i, hi⟩ J hm hf
    have hh := hf i
    rw [hi] at hh
    have hp := (length_one K (projIdeal J i) (hm i) hh).2
    exact ⟨fun h => hp (proj_principal _ J h i), fun h => hp (h i)⟩
  · intro F K
    refine ⟨⟨fun _ => nodeNonPrincIdeal K.toCRing 1 1, fun _ => ⟨fun x h => (max_eq K.toCRing x).mpr h,
      pow_free K.toCRing 1 1 (by omega) (by omega)⟩⟩, ?_⟩
    rintro ⟨I, hI, hp⟩
    exact (length_one K (I 0) (hI 0).1 (hI 0).2).2 (hp 0)
