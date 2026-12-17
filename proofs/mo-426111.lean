import OMAStatements.S_mo_426111
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring

open OMA.S_mo_426111

namespace OMA.P_mo_426111

/-- Wrapper type around `k.Carrier` so typeclass resolution finds `Field (K k)`. -/
def K (k : FieldK) : Type := k.Carrier

private def toK {k : FieldK} (a : k.Carrier) : K k := a
private def ofK {k : FieldK} (a : K k) : k.Carrier := a

instance instDecidableEqK (k : FieldK) : DecidableEq (K k) := k.decEq

private lemma k_add_left_cancel {k : FieldK} {a b c : k.Carrier}
    (h : k.add a b = k.add a c) : b = c := by
  have h1 : k.add (k.neg a) (k.add a b) = k.add (k.neg a) (k.add a c) := congrArg (k.add (k.neg a)) h
  rw [← k.add_assoc, ← k.add_assoc, k.add_comm (k.neg a) a, k.add_neg_cancel, k.zero_add, k.zero_add] at h1
  exact h1

private lemma k_zero_mul (k : FieldK) (a : k.Carrier) : k.mul k.zero a = k.zero := by
  have h : k.add (k.mul k.zero a) (k.mul k.zero a) = k.add (k.mul k.zero a) k.zero := by
    rw [k.mul_comm k.zero a, ← k.left_distrib, k.zero_add, k.add_comm _ k.zero, k.zero_add]
  exact k_add_left_cancel h

private lemma k_neg_one_ne_zero (k : FieldK) : k.neg k.one ≠ k.zero := by
  intro h
  have h1 : k.one = k.zero := by
    calc k.one = k.add k.one k.zero := by rw [k.add_comm, k.zero_add]
      _ = k.add k.one (k.neg k.one) := by rw [← h]
      _ = k.zero := k.add_neg_cancel k.one
  exact k.one_ne_zero h1

private lemma k_add_zero (k : FieldK) (a : k.Carrier) : k.add a k.zero = a := by
  rw [k.add_comm, k.zero_add]

private lemma k_neg_add_cancel (k : FieldK) (a : k.Carrier) : k.add (k.neg a) a = k.zero := by
  rw [k.add_comm]; exact k.add_neg_cancel a

private lemma k_right_distrib (k : FieldK) (a b c : k.Carrier) :
    k.mul (k.add a b) c = k.add (k.mul a c) (k.mul b c) := by
  rw [k.mul_comm, k.left_distrib, k.mul_comm a c, k.mul_comm b c]

private lemma k_mul_zero (k : FieldK) (a : k.Carrier) : k.mul a k.zero = k.zero := by
  rw [k.mul_comm]; exact k_zero_mul k a

private lemma k_mul_one (k : FieldK) (a : k.Carrier) : k.mul a k.one = a := by
  rw [k.mul_comm]; exact k.one_mul a

noncomputable instance instFieldK (k : FieldK) : Field (K k) where
  add := fun a b => toK (k.add (ofK a) (ofK b))
  add_assoc := k.add_assoc
  zero := toK k.zero
  zero_add := k.zero_add
  add_zero := k_add_zero k
  nsmul := @nsmulRec (K k) ⟨toK k.zero⟩ ⟨fun a b => toK (k.add (ofK a) (ofK b))⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  neg := fun a => toK (k.neg (ofK a))
  zsmul := @zsmulRec (K k) ⟨toK k.zero⟩ ⟨fun a b => toK (k.add (ofK a) (ofK b))⟩ ⟨fun a => toK (k.neg (ofK a))⟩
    (@nsmulRec (K k) ⟨toK k.zero⟩ ⟨fun a b => toK (k.add (ofK a) (ofK b))⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := k_neg_add_cancel k
  add_comm := k.add_comm
  mul := fun a b => toK (k.mul (ofK a) (ofK b))
  left_distrib := k.left_distrib
  right_distrib := k_right_distrib k
  zero_mul := k_zero_mul k
  mul_zero := k_mul_zero k
  mul_assoc := k.mul_assoc
  one := toK k.one
  one_mul := k.one_mul
  mul_one := k_mul_one k
  npow := @npowRec (K k) ⟨toK k.one⟩ ⟨fun a b => toK (k.mul (ofK a) (ofK b))⟩
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl
  mul_comm := k.mul_comm
  exists_pair_ne := ⟨toK k.one, toK k.zero, k.one_ne_zero⟩
  inv := fun a => if (k.decEq (ofK a) k.zero).decide then toK k.zero else toK (k.inv (ofK a))
  mul_inv_cancel := fun a ha => by
    have hf : (k.decEq (ofK a) k.zero).decide = false :=
      Bool.eq_false_iff.mpr (fun h => ha (of_decide_eq_true h))
    change k.mul (ofK a) (if (k.decEq (ofK a) k.zero).decide then k.zero else k.inv (ofK a)) = k.one
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact k.mul_inv_cancel (ofK a) ha
  inv_zero := by
    change (if (k.decEq k.zero k.zero).decide then k.zero else k.inv k.zero) = k.zero
    simp
  nnqsmul := _
  qsmul := _

/-- Convert `Poly k` to `Polynomial (K k)`. -/
noncomputable def toPoly {k : FieldK} : Poly k → Polynomial (K k)
  | [] => 0
  | a :: as => Polynomial.C (toK a) + Polynomial.X * toPoly as

/-- Convert `Polynomial (K k)` to canonical `Poly k`. -/
noncomputable def ofPoly {k : FieldK} (P : Polynomial (K k)) : Poly k :=
  @ite (Poly k) (P = 0) (Classical.propDecidable (P = 0)) []
    ((List.range (P.natDegree + 1)).map (fun i => ofK (P.coeff i)))

lemma ofPoly_zero {k : FieldK} : ofPoly (k := k) 0 = [] := by
  unfold ofPoly
  exact if_pos rfl

lemma ofPoly_of_ne_zero {k : FieldK} {P : Polynomial (K k)} (h : P ≠ 0) :
    ofPoly P = (List.range (P.natDegree + 1)).map (fun i => ofK (P.coeff i)) := by
  unfold ofPoly
  exact if_neg h

lemma coeff_toPoly {k : FieldK} (f : Poly k) (i : Nat) :
    (toPoly f).coeff i = toK (polyCoeff f i) := by
  induction f generalizing i with
  | nil => simp [toPoly, polyCoeff]; rfl
  | cons a as ih =>
    cases i with
    | zero => simp [toPoly, polyCoeff]
    | succ n => simp [toPoly, polyCoeff, Polynomial.coeff_X_mul, ih n]

lemma polyEq_iff_toPoly_eq {k : FieldK} (f g : Poly k) :
    PolyEq f g ↔ toPoly f = toPoly g := by
  rw [Polynomial.ext_iff]
  constructor
  · intro h i
    rw [coeff_toPoly, coeff_toPoly]
    exact congrArg toK (h i)
  · intro h i
    have hi := h i
    rw [coeff_toPoly, coeff_toPoly] at hi
    exact hi

lemma toPoly_polyZero (k : FieldK) : toPoly (polyZero k) = 0 := rfl

lemma toPoly_polyOne (k : FieldK) : toPoly (polyOne k) = 1 := by
  simp [polyOne, toPoly]; rfl

lemma toPoly_polyX (k : FieldK) : toPoly (polyX k) = Polynomial.X := by
  change Polynomial.C (0 : K k) + Polynomial.X * (Polynomial.C (1 : K k) + Polynomial.X * 0) = Polynomial.X
  simp

private lemma polyCoeff_polyAdd {k : FieldK} (f g : Poly k) (i : Nat) :
    polyCoeff (polyAdd f g) i = k.add (polyCoeff f i) (polyCoeff g i) := by
  induction f generalizing g i with
  | nil =>
    simp [polyAdd, polyCoeff]
    exact (k.zero_add _).symm
  | cons a as ih =>
    cases g with
    | nil =>
      simp [polyAdd, polyCoeff]
      change polyCoeff (a :: as) i = k.add (polyCoeff (a :: as) i) k.zero
      rw [k.add_comm, k.zero_add]
    | cons b bs =>
      cases i with
      | zero => rfl
      | succ n => exact ih bs n

lemma toPoly_polyAdd {k : FieldK} (f g : Poly k) :
    toPoly (polyAdd f g) = toPoly f + toPoly g := by
  ext i
  rw [coeff_toPoly, Polynomial.coeff_add, coeff_toPoly, coeff_toPoly]
  exact polyCoeff_polyAdd f g i

private lemma polyCoeff_polyScale {k : FieldK} (c : k.Carrier) (f : Poly k) (i : Nat) :
    polyCoeff (polyScale c f) i = k.mul c (polyCoeff f i) := by
  induction f generalizing i with
  | nil =>
    simp [polyScale, polyCoeff]
    change k.zero = k.mul c k.zero
    rw [k.mul_comm, k_zero_mul]
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ n => exact ih n

lemma toPoly_polyScale {k : FieldK} (c : k.Carrier) (f : Poly k) :
    toPoly (polyScale c f) = Polynomial.C (toK c) * toPoly f := by
  ext i
  rw [coeff_toPoly, Polynomial.coeff_C_mul, coeff_toPoly]
  exact polyCoeff_polyScale c f i

lemma toPoly_polyMul {k : FieldK} (f g : Poly k) :
    toPoly (polyMul f g) = toPoly f * toPoly g := by
  induction f with
  | nil => simp [polyMul, toPoly]
  | cons a as ih =>
    simp only [polyMul, toPoly_polyAdd, toPoly_polyScale]
    have hcons : toPoly (k.zero :: polyMul as g) = Polynomial.X * toPoly (polyMul as g) := by
      simp only [toPoly]
      have hz : toK k.zero = (0 : K k) := rfl
      rw [hz, Polynomial.C_0, zero_add]
    rw [hcons, ih]
    simp only [toPoly]
    ring

lemma toPoly_polyPow {k : FieldK} (f : Poly k) (n : Nat) :
    toPoly (polyPow f n) = (toPoly f) ^ n := by
  induction n with
  | zero => simp [polyPow, toPoly_polyOne]
  | succ m ih => simp [polyPow, toPoly_polyMul, ih, pow_succ']

lemma toPoly_polyTrim {k : FieldK} (f : Poly k) :
    toPoly (polyTrim f) = toPoly f := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    simp only [polyTrim]
    cases h : polyTrim cs with
    | nil =>
      dsimp only
      have hcs : toPoly cs = 0 := by rw [← ih, h, toPoly]
      by_cases hc : (k.decEq c k.zero).decide = true
      · have hcz : c = k.zero := of_decide_eq_true hc
        simp only [hc, ↓reduceIte, toPoly]
        rw [hcs, mul_zero, add_zero, hcz]
        exact (Polynomial.C_0 : Polynomial.C (0 : K k) = 0).symm
      · have hcf : (k.decEq c k.zero).decide = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, toPoly]
        rw [hcs, mul_zero, add_zero]
    | cons r rs =>
      dsimp only
      change Polynomial.C (toK c) + Polynomial.X * toPoly (r :: rs) =
        Polynomial.C (toK c) + Polynomial.X * toPoly cs
      rw [← h, ih]

private lemma polyTrim_last?_ne {k : FieldK} (f : Poly k) :
    (polyTrim f).getLast? ≠ some k.zero := by
  induction f with
  | nil => simp [polyTrim]
  | cons c cs ih =>
    simp only [polyTrim]
    cases h : polyTrim cs with
    | nil =>
      dsimp only
      by_cases hc : (k.decEq c k.zero).decide = true
      · simp [hc]
      · have hcne : c ≠ k.zero := fun heq => hc (decide_eq_true heq)
        simp [hc, hcne]
    | cons r rs =>
      dsimp only
      change (r :: rs).getLast? ≠ some k.zero
      rw [← h]
      exact ih

private lemma polyTrim_last_ne {k : FieldK} (f : Poly k) :
    polyTrim f = [] ∨ ∃ h : polyTrim f ≠ [], (polyTrim f).getLast h ≠ k.zero := by
  by_cases h : polyTrim f = []
  · exact Or.inl h
  · refine Or.inr ⟨h, fun hzero => polyTrim_last?_ne f ?_⟩
    rw [List.getLast?_eq_some_getLast h, hzero]

private lemma polyCoeff_eq_getElem {k : FieldK} (l : Poly k) (i : Nat) (hi : i < l.length) :
    polyCoeff l i = l[i] := by
  induction l generalizing i with
  | nil => cases hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ n => exact ih n (Nat.lt_of_succ_lt_succ hi)

private lemma polyCoeff_eq_zero_of_le {k : FieldK} (l : Poly k) (i : Nat) (hi : l.length ≤ i) :
    polyCoeff l i = k.zero := by
  induction l generalizing i with
  | nil => rfl
  | cons a as ih =>
    cases i with
    | zero => cases hi
    | succ n => exact ih n (Nat.le_of_succ_le_succ hi)

lemma polyTrim_of_toPoly_eq {k : FieldK} (l : Poly k)
    (hl : l = [] ∨ ∃ h : l ≠ [], l.getLast h ≠ k.zero) :
    l = ofPoly (toPoly l) := by
  rcases hl with rfl | ⟨hne, hlast⟩
  · rw [toPoly, ofPoly_zero]
  · have hlen : 0 < l.length := List.length_pos_of_ne_nil hne
    have hcoeff_last : (toPoly l).coeff (l.length - 1) ≠ 0 := by
      rw [coeff_toPoly, polyCoeff_eq_getElem l (l.length - 1) (Nat.sub_lt hlen Nat.one_pos)]
      rwa [← List.getLast_eq_getElem hne]
    have hne0 : toPoly l ≠ 0 := fun hz => hcoeff_last (by simp [hz])
    have hdeg_le : (toPoly l).natDegree ≤ l.length - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_toPoly]
      exact congrArg toK (polyCoeff_eq_zero_of_le l N (by omega))
    have hle_deg : l.length - 1 ≤ (toPoly l).natDegree :=
      Polynomial.le_natDegree_of_ne_zero hcoeff_last
    have hdeg : (toPoly l).natDegree = l.length - 1 := le_antisymm hdeg_le hle_deg
    rw [ofPoly_of_ne_zero hne0]
    apply List.ext_getElem
    · rw [List.length_map, List.length_range, hdeg, Nat.sub_add_cancel hlen]
    · intro i hi1 _
      rw [List.getElem_map, List.getElem_range]
      rw [← polyCoeff_eq_getElem l i hi1]
      have hci := coeff_toPoly l i
      exact hci.symm

lemma polyTrim_eq_ofPoly_toPoly {k : FieldK} (f : Poly k) :
    polyTrim f = ofPoly (toPoly f) := by
  have h := polyTrim_of_toPoly_eq (polyTrim f) (polyTrim_last_ne f)
  rwa [toPoly_polyTrim] at h

lemma coeff_ofPoly {k : FieldK} (P : Polynomial (K k)) (i : Nat) :
    toK (polyCoeff (ofPoly P) i) = P.coeff i := by
  by_cases hP : P = 0
  · subst hP; rw [ofPoly_zero]; rfl
  · rw [ofPoly_of_ne_zero hP]
    by_cases hi : i < P.natDegree + 1
    · have hi' : i < ((List.range (P.natDegree + 1)).map (fun j => ofK (P.coeff j))).length := by
        rw [List.length_map, List.length_range]; exact hi
      rw [polyCoeff_eq_getElem _ i hi', List.getElem_map, List.getElem_range]
      rfl
    · have hle : ((List.range (P.natDegree + 1)).map (fun j => ofK (P.coeff j))).length ≤ i := by
        rw [List.length_map, List.length_range]; exact Nat.le_of_not_lt hi
      rw [polyCoeff_eq_zero_of_le _ i hle]
      symm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge fun h => hi (Nat.lt_succ_of_le h))

lemma toPoly_ofPoly {k : FieldK} (P : Polynomial (K k)) :
    toPoly (ofPoly P) = P := by
  ext i
  rw [coeff_toPoly]
  exact coeff_ofPoly P i

lemma polyTrim_ofPoly {k : FieldK} (P : Polynomial (K k)) :
    polyTrim (ofPoly P) = ofPoly P := by
  rw [polyTrim_eq_ofPoly_toPoly, toPoly_ofPoly]

lemma polyDeg_eq_natDegree {k : FieldK} (f : Poly k) :
    polyDeg f = (toPoly f).natDegree := by
  rw [polyDeg, polyTrim_eq_ofPoly_toPoly]
  by_cases h : toPoly f = 0
  · rw [h, ofPoly_zero]; simp
  · rw [ofPoly_of_ne_zero h, List.length_map, List.length_range]
    simp

lemma isNonzero_iff {k : FieldK} (f : Poly k) :
    IsNonzero f ↔ toPoly f ≠ 0 := by
  unfold IsNonzero
  rw [polyEq_iff_toPoly_eq, toPoly_polyZero]

lemma polyDivides_iff {k : FieldK} (d f : Poly k) :
    PolyDivides d f ↔ toPoly d ∣ toPoly f := by
  constructor
  · rintro ⟨q, hq⟩
    rw [polyEq_iff_toPoly_eq, toPoly_polyMul] at hq
    exact ⟨toPoly q, hq.symm⟩
  · rintro ⟨Q, hQ⟩
    refine ⟨ofPoly Q, ?_⟩
    rw [polyEq_iff_toPoly_eq, toPoly_polyMul, toPoly_ofPoly]
    exact hQ.symm

lemma isMonic_iff {k : FieldK} (f : Poly k) :
    IsMonic f ↔ (toPoly f).Monic := by
  unfold IsMonic
  rw [polyDeg_eq_natDegree]
  constructor
  · rintro ⟨h1, _⟩
    change (toPoly f).coeff (toPoly f).natDegree = 1
    rw [coeff_toPoly]
    exact congrArg toK h1
  · intro hm
    refine ⟨?_, ?_⟩
    · have hc : (toPoly f).coeff (toPoly f).natDegree = (1 : K k) := hm
      rw [coeff_toPoly] at hc
      exact hc
    · intro i hi
      have hc := Polynomial.coeff_eq_zero_of_natDegree_lt hi
      rw [coeff_toPoly] at hc
      exact hc

lemma isIrred_iff {k : FieldK} (p : Poly k) :
    IsIrred p ↔ Irreducible (toPoly p) := by
  unfold IsIrred
  rw [polyDeg_eq_natDegree]
  constructor
  · rintro ⟨hdeg, hdiv⟩
    have hp0 : toPoly p ≠ 0 := fun hz => by simp [hz] at hdeg
    refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
    · have h0 : (toPoly p).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · have hmul := hdiv (ofPoly A) (ofPoly B) ?_
      · rw [polyDeg_eq_natDegree, toPoly_ofPoly, polyDeg_eq_natDegree, toPoly_ofPoly] at hmul
        have hA0 : A ≠ 0 := fun hz => hp0 (by simp [hAB, hz])
        have hB0 : B ≠ 0 := fun hz => hp0 (by simp [hAB, hz])
        rcases hmul with hA | hB
        · left
          exact Polynomial.isUnit_iff.mpr ⟨A.coeff 0, isUnit_iff_ne_zero.mpr (by
            have := Polynomial.eq_C_of_natDegree_eq_zero hA
            rw [this] at hA0
            exact Polynomial.C_ne_zero.mp hA0), (Polynomial.eq_C_of_natDegree_eq_zero hA).symm⟩
        · right
          exact Polynomial.isUnit_iff.mpr ⟨B.coeff 0, isUnit_iff_ne_zero.mpr (by
            have := Polynomial.eq_C_of_natDegree_eq_zero hB
            rw [this] at hB0
            exact Polynomial.C_ne_zero.mp hB0), (Polynomial.eq_C_of_natDegree_eq_zero hB).symm⟩
      · rw [polyEq_iff_toPoly_eq, toPoly_polyMul, toPoly_ofPoly, toPoly_ofPoly, hAB]
  · intro hirr
    have hp0 : toPoly p ≠ 0 := hirr.ne_zero
    refine ⟨?_, fun a b hab => ?_⟩
    · by_contra hlt
      have h0 : (toPoly p).natDegree = 0 := by omega
      have hu : IsUnit (toPoly p) := Polynomial.isUnit_iff.mpr
        ⟨(toPoly p).coeff 0, isUnit_iff_ne_zero.mpr (by
          have heq := Polynomial.eq_C_of_natDegree_eq_zero h0
          rw [heq] at hp0
          exact Polynomial.C_ne_zero.mp hp0), (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩
      exact hirr.not_isUnit hu
    · rw [polyEq_iff_toPoly_eq, toPoly_polyMul] at hab
      rcases hirr.isUnit_or_isUnit hab.symm with hu | hu
      · left; rw [polyDeg_eq_natDegree]; exact Polynomial.natDegree_eq_zero_of_isUnit hu
      · right; rw [polyDeg_eq_natDegree]; exact Polynomial.natDegree_eq_zero_of_isUnit hu

lemma hasOrdAt_iff {k : FieldK} (p f : Poly k) (n : Nat) :
    HasOrdAt p f n ↔ (toPoly p) ^ n ∣ toPoly f ∧ ¬ (toPoly p) ^ (n + 1) ∣ toPoly f := by
  unfold HasOrdAt
  rw [polyDivides_iff, polyDivides_iff, toPoly_polyPow, toPoly_polyPow]

lemma monicIrred_ext_toPoly {k : FieldK} {p₁ p₂ : MonicIrred k}
    (h : toPoly p₁.val = toPoly p₂.val) : p₁ = p₂ := by
  apply Subtype.ext
  rw [← p₁.2.1, ← p₂.2.1, polyTrim_eq_ofPoly_toPoly, polyTrim_eq_ofPoly_toPoly, h]

noncomputable def polyXIrred (k : FieldK) : MonicIrred k :=
  ⟨polyX k, by
    have hc1 : (k.decEq k.one k.zero).decide = false :=
      Bool.eq_false_iff.mpr (fun h => k.one_ne_zero (of_decide_eq_true h))
    have h1 : polyTrim [k.one] = [k.one] := by
      unfold polyTrim
      rw [show polyTrim (k := k) [] = [] from rfl]
      simp [hc1]
    unfold polyX polyTrim
    rw [h1],
    (isMonic_iff (polyX k)).mpr (by rw [toPoly_polyX]; exact Polynomial.monic_X),
    (isIrred_iff (polyX k)).mpr (by rw [toPoly_polyX]; exact Polynomial.irreducible_X)⟩

lemma polyXIrred_val (k : FieldK) : (polyXIrred k).val = polyX k := rfl

lemma monicIrred_prime {k : FieldK} (p : MonicIrred k) : Prime (toPoly p.val) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp ((isIrred_iff p.val).mp p.2.2.2)

lemma monicIrred_dvd_iff_eq {k : FieldK} {p₁ p₂ : MonicIrred k} :
    toPoly p₁.val ∣ toPoly p₂.val ↔ p₁ = p₂ := by
  constructor
  · intro hdvd
    have hirr1 := (isIrred_iff p₁.val).mp p₁.2.2.2
    have hirr2 := (isIrred_iff p₂.val).mp p₂.2.2.2
    rcases hdvd with ⟨q, hq⟩
    have hassoc : Associated (toPoly p₁.val) (toPoly p₂.val) := by
      rcases hirr2.isUnit_or_isUnit hq with hu | hu
      · exact absurd hu hirr1.not_isUnit
      · exact ⟨hu.unit, by rw [hq, IsUnit.unit_spec]⟩
    have hm1 := (isMonic_iff p₁.val).mp p₁.2.2.1
    have hm2 := (isMonic_iff p₂.val).mp p₂.2.2.1
    exact monicIrred_ext_toPoly (Polynomial.eq_of_monic_of_associated hm1 hm2 hassoc)
  · rintro rfl; exact dvd_rfl

-- Part 1 helpers
lemma embedU1_inj (k : FieldK) (p₁ p₂ : MonicIrred k)
    (h : embedU1 p₁ = embedU1 p₂) : p₁ = p₂ := by
  by_cases h1 : p₁.val = polyX k <;> by_cases h2 : p₂.val = polyX k
  · exact Subtype.ext (h1.trans h2.symm)
  · simp [embedU1, h1, h2] at h
  · simp [embedU1, h1, h2] at h
  · simp [embedU1, h1, h2] at h; exact h

lemma embedU2_inj (k : FieldK) (p₁ p₂ : MonicIrred k)
    (h : embedU2 p₁ = embedU2 p₂) : p₁ = p₂ := by
  by_cases h1 : p₁.val = polyX k <;> by_cases h2 : p₂.val = polyX k
  · exact Subtype.ext (h1.trans h2.symm)
  · simp [embedU2, h1, h2] at h
  · simp [embedU2, h1, h2] at h
  · simp [embedU2, h1, h2] at h; exact h

lemma embedU1_covering (k : FieldK) (q : DoubleOriginPt k) :
    (∃ p, embedU1 p = q) ∨ (∃ p, embedU2 p = q) := by
  cases q with
  | q1 => exact Or.inl ⟨polyXIrred k, by simp [embedU1, polyXIrred_val]⟩
  | q2 => exact Or.inr ⟨polyXIrred k, by simp [embedU2, polyXIrred_val]⟩
  | away p h => exact Or.inl ⟨p, by simp [embedU1, h]⟩

noncomputable def globalSectionEquiv (k : FieldK) : GlobalSection k ≃ CanonicalPoly k where
  toFun s := ⟨s.1.1, s.2.1⟩
  invFun f := ⟨(f.1, f.1), f.2, f.2, 0, fun _ => rfl⟩
  left_inv s := by
    rcases s with ⟨⟨f1, f2⟩, h1, h2, n, hn⟩
    dsimp only at h1 h2 hn
    apply Subtype.ext
    dsimp only
    refine Prod.ext rfl ?_
    rw [polyEq_iff_toPoly_eq, toPoly_polyMul, toPoly_polyMul, toPoly_polyPow, toPoly_polyX] at hn
    have hxn : (Polynomial.X : Polynomial (K k)) ^ n ≠ 0 := pow_ne_zero n Polynomial.X_ne_zero
    have heq : toPoly f1 = toPoly f2 := mul_left_cancel₀ hxn hn
    change f1 = f2
    rw [← h1, ← h2, polyTrim_eq_ofPoly_toPoly, polyTrim_eq_ofPoly_toPoly, heq]
  right_inv _ := Subtype.ext rfl

-- Part 2 helpers
private lemma list_prod_monic {k : FieldK} (L : List (MonicIrred k)) :
    (L.map (fun p => toPoly p.val)).prod.Monic := by
  induction L with
  | nil => simp [Polynomial.monic_one]
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact ((isMonic_iff p.val).mp p.2.2.1).mul ih

lemma exists_monicIrred_not_mem (k : FieldK) (L : List (MonicIrred k)) :
    ∃ p : MonicIrred k, p ∉ L := by
  let P : Polynomial (K k) := (L.map (fun p => toPoly p.val)).prod
  let Q : Polynomial (K k) := Polynomial.X * P + 1
  have hPmon : P.Monic := list_prod_monic L
  have hXPmon : (Polynomial.X * P).Monic := Polynomial.monic_X.mul hPmon
  have hXP_deg : 0 < (Polynomial.X * P).natDegree := by
    rw [Polynomial.natDegree_X_mul hPmon.ne_zero]
    omega
  have hdeg_lt : (1 : Polynomial (K k)).degree < (Polynomial.X * P).degree := by
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hXPmon.ne_zero]
    exact WithBot.coe_lt_coe.mpr hXP_deg
  have hQmon : Q.Monic := hXPmon.add_of_left hdeg_lt
  have hQdeg : 0 < Q.natDegree := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_lt]
    exact hXP_deg
  obtain ⟨r, hrirr, hrdvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hQdeg
  let u : K k := r.leadingCoeff⁻¹
  have hu : u ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hrirr.ne_zero)
  have hu_unit : IsUnit (Polynomial.C u) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hu)
  let r' : Polynomial (K k) := Polynomial.C u * r
  have hr'mon : r'.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    change r.leadingCoeff⁻¹ * r.leadingCoeff = 1
    exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hrirr.ne_zero)
  have hr'irr : Irreducible r' := Associated.irreducible ⟨hu_unit.unit, by simp [r', mul_comm]⟩ hrirr
  have hr'dvd : r' ∣ Q := dvd_trans ⟨Polynomial.C r.leadingCoeff, by
    symm
    change r' * Polynomial.C r.leadingCoeff = r
    simp only [r', u]
    rw [mul_assoc, mul_comm r (Polynomial.C r.leadingCoeff), ← mul_assoc, ← Polynomial.C_mul,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hrirr.ne_zero), Polynomial.C_1, one_mul]⟩ hrdvd
  let p : MonicIrred k :=
    ⟨ofPoly r', polyTrim_ofPoly r',
      (isMonic_iff (ofPoly r')).mpr (by rw [toPoly_ofPoly]; exact hr'mon),
      (isIrred_iff (ofPoly r')).mpr (by rw [toPoly_ofPoly]; exact hr'irr)⟩
  refine ⟨p, fun hpL => ?_⟩
  have hpdvdP : toPoly p.val ∣ P := List.dvd_prod (List.mem_map.mpr ⟨p, hpL, rfl⟩)
  have hpdvdQ : toPoly p.val ∣ Q := by simpa [p, toPoly_ofPoly] using hr'dvd
  have hpdvd1 : toPoly p.val ∣ 1 := by
    have := dvd_sub hpdvdQ (dvd_mul_of_dvd_right hpdvdP Polynomial.X)
    simpa [Q] using this
  exact ((isIrred_iff p.val).mp p.2.2.2).not_isUnit (isUnit_of_dvd_one hpdvd1)

private lemma open_cofinite {k : FieldK} (U : DoubleOriginPt k → Prop)
    (hU : IsZariskiOpen U) (hne : ∃ q, U q) :
    (∃ L1 : List (MonicIrred k), ∀ p, ¬ U (embedU1 p) → p ∈ L1) ∧
    (∃ L2 : List (MonicIrred k), ∀ p, ¬ U (embedU2 p) → p ∈ L2) := by
  rcases hU with ⟨h1, h2⟩
  have hnot1 : ¬ ∀ p, ¬ U (embedU1 p) := by
    intro hall1
    rcases h2 with hall2 | ⟨L2, hL2⟩
    · rcases hne with ⟨q, hq⟩
      rcases embedU1_covering k q with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact hall1 p hq
      · exact hall2 p hq
    · obtain ⟨p, hp⟩ := exists_monicIrred_not_mem k (polyXIrred k :: L2)
      have hpX' : p ≠ polyXIrred k := fun heq => hp (heq ▸ List.mem_cons_self ..)
      have hpne : p.val ≠ polyX k := fun heq => hpX' (Subtype.ext heq)
      have heq : embedU1 p = embedU2 p := by simp [embedU1, embedU2, hpne]
      have h1p : ¬ U (embedU2 p) := by
        have := hall1 p
        rwa [heq] at this
      have hmem : p ∈ L2 := hL2 p h1p
      exact hp (List.mem_cons_of_mem _ hmem)
  have hnot2 : ¬ ∀ p, ¬ U (embedU2 p) := by
    intro hall2
    rcases h1 with hall1 | ⟨L1, hL1⟩
    · rcases hne with ⟨q, hq⟩
      rcases embedU1_covering k q with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact hall1 p hq
      · exact hall2 p hq
    · obtain ⟨p, hp⟩ := exists_monicIrred_not_mem k (polyXIrred k :: L1)
      have hpX' : p ≠ polyXIrred k := fun heq => hp (heq ▸ List.mem_cons_self ..)
      have hpne : p.val ≠ polyX k := fun heq => hpX' (Subtype.ext heq)
      have heq : embedU2 p = embedU1 p := by simp [embedU1, embedU2, hpne]
      have h2p : ¬ U (embedU1 p) := by
        have := hall2 p
        rwa [heq] at this
      have hmem : p ∈ L1 := hL1 p h2p
      exact hp (List.mem_cons_of_mem _ hmem)
  exact ⟨h1.resolve_left hnot1, h2.resolve_left hnot2⟩

lemma open_inter_nonempty {k : FieldK} (U V : DoubleOriginPt k → Prop)
    (hU : IsZariskiOpen U) (hV : IsZariskiOpen V)
    (hUne : ∃ q, U q) (hVne : ∃ q, V q) : ∃ q, U q ∧ V q := by
  obtain ⟨⟨LU, hLU⟩, _⟩ := open_cofinite U hU hUne
  obtain ⟨⟨LV, hLV⟩, _⟩ := open_cofinite V hV hVne
  obtain ⟨p, hp⟩ := exists_monicIrred_not_mem k (polyXIrred k :: (LU ++ LV))
  have hpX' : p ≠ polyXIrred k := fun heq => hp (heq ▸ List.mem_cons_self ..)
  have hpne : p.val ≠ polyX k := fun heq => hpX' (Subtype.ext heq)
  have heq : embedU1 p = DoubleOriginPt.away p hpne := by simp [embedU1, hpne]
  refine ⟨DoubleOriginPt.away p hpne, ?_, ?_⟩
  · by_contra hnu
    exact hp (List.mem_cons_of_mem _ (List.mem_append_left _ (hLU p (by rw [heq]; exact hnu))))
  · by_contra hnv
    exact hp (List.mem_cons_of_mem _ (List.mem_append_right _ (hLV p (by rw [heq]; exact hnv))))

lemma chartU1_open_not_closed (k : FieldK) :
    IsZariskiOpen (fun q : DoubleOriginPt k => ∃ p, embedU1 p = q) ∧
    ¬ IsZariskiClosed (fun q : DoubleOriginPt k => ∃ p, embedU1 p = q) := by
  refine ⟨⟨Or.inr ⟨[], fun p hp => absurd ⟨p, rfl⟩ hp⟩, Or.inr ⟨[polyXIrred k], fun p hp => ?_⟩⟩, ?_⟩
  · by_cases hpx : p.val = polyX k
    · exact List.mem_singleton.mpr (Subtype.ext hpx)
    · exfalso; apply hp; exact ⟨p, by simp [embedU1, embedU2, hpx]⟩
  · rintro ⟨_, hall | ⟨L, hL⟩⟩
    · obtain ⟨p, hp⟩ := hall (polyXIrred k)
      have heq : embedU2 (polyXIrred k) = DoubleOriginPt.q2 := by simp [embedU2, polyXIrred_val]
      rw [heq] at hp
      unfold embedU1 at hp
      split_ifs at hp <;> cases hp
    · obtain ⟨p, hp⟩ := exists_monicIrred_not_mem k (polyXIrred k :: L)
      have hpX' : p ≠ polyXIrred k := fun heq => hp (heq ▸ List.mem_cons_self ..)
      have hpne : p.val ≠ polyX k := fun heq => hpX' (Subtype.ext heq)
      have hmem : p ∈ L := hL p ⟨p, by simp [embedU1, embedU2, hpne]⟩
      exact hp (List.mem_cons_of_mem _ hmem)

lemma chartU2_open_not_closed (k : FieldK) :
    IsZariskiOpen (fun q : DoubleOriginPt k => ∃ p, embedU2 p = q) ∧
    ¬ IsZariskiClosed (fun q : DoubleOriginPt k => ∃ p, embedU2 p = q) := by
  refine ⟨⟨Or.inr ⟨[polyXIrred k], fun p hp => ?_⟩, Or.inr ⟨[], fun p hp => absurd ⟨p, rfl⟩ hp⟩⟩, ?_⟩
  · by_cases hpx : p.val = polyX k
    · exact List.mem_singleton.mpr (Subtype.ext hpx)
    · exfalso; apply hp; exact ⟨p, by simp [embedU1, embedU2, hpx]⟩
  · rintro ⟨hall | ⟨L, hL⟩, _⟩
    · obtain ⟨p, hp⟩ := hall (polyXIrred k)
      have heq : embedU1 (polyXIrred k) = DoubleOriginPt.q1 := by simp [embedU1, polyXIrred_val]
      rw [heq] at hp
      unfold embedU2 at hp
      split_ifs at hp <;> cases hp
    · obtain ⟨p, hp⟩ := exists_monicIrred_not_mem k (polyXIrred k :: L)
      have hpX' : p ≠ polyXIrred k := fun heq => hp (heq ▸ List.mem_cons_self ..)
      have hpne : p.val ≠ polyX k := fun heq => hpX' (Subtype.ext heq)
      have hmem : p ∈ L := hL p ⟨p, by simp [embedU1, embedU2, hpne]⟩
      exact hp (List.mem_cons_of_mem _ hmem)

lemma closed_inf_eq_univ {k : FieldK} (Z : DoubleOriginPt k → Prop)
    (hZ : IsZariskiClosed Z)
    (hinf : ¬ ∃ L : List (DoubleOriginPt k), ∀ q, Z q → q ∈ L) :
    ∀ q, Z q := by
  rcases hZ with ⟨h1, h2⟩
  have hall1 : ∀ p, Z (embedU1 p) := by
    rcases h1 with hall | ⟨L1, hL1⟩
    · exact hall
    · rcases h2 with hall2 | ⟨L2, hL2⟩
      · exfalso
        obtain ⟨p, hp⟩ := exists_monicIrred_not_mem k (polyXIrred k :: L1)
        have hpX' : p ≠ polyXIrred k := fun heq => hp (heq ▸ List.mem_cons_self ..)
        have hpne : p.val ≠ polyX k := fun heq => hpX' (Subtype.ext heq)
        have heq : embedU1 p = embedU2 p := by simp [embedU1, embedU2, hpne]
        have h2p : Z (embedU2 p) := hall2 p
        rw [← heq] at h2p
        exact hp (List.mem_cons_of_mem _ (hL1 p h2p))
      · exfalso
        apply hinf
        refine ⟨L1.map embedU1 ++ L2.map embedU2, fun q hq => ?_⟩
        rcases embedU1_covering k q with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hL1 p hq, rfl⟩)
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hL2 p hq, rfl⟩)
  have hall2 : ∀ p, Z (embedU2 p) := by
    rcases h2 with hall | ⟨L2, hL2⟩
    · exact hall
    · exfalso
      obtain ⟨p, hp⟩ := exists_monicIrred_not_mem k (polyXIrred k :: L2)
      have hpX' : p ≠ polyXIrred k := fun heq => hp (heq ▸ List.mem_cons_self ..)
      have hpne : p.val ≠ polyX k := fun heq => hpX' (Subtype.ext heq)
      have heq : embedU2 p = embedU1 p := by simp [embedU1, embedU2, hpne]
      have h1p : Z (embedU1 p) := hall1 p
      rw [← heq] at h1p
      exact hp (List.mem_cons_of_mem _ (hL2 p h1p))
  intro q
  rcases embedU1_covering k q with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact hall1 p
  · exact hall2 p

-- Part 3 helpers
lemma hasOrdAt_unique {k : FieldK} {p f : Poly k} {n₁ n₂ : Nat}
    (h₁ : HasOrdAt p f n₁) (h₂ : HasOrdAt p f n₂) : n₁ = n₂ := by
  rw [hasOrdAt_iff] at h₁ h₂
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact h₁.2 (dvd_trans (pow_dvd_pow (toPoly p) hlt) h₂.1)
  · exact h₂.2 (dvd_trans (pow_dvd_pow (toPoly p) hlt) h₁.1)

private lemma polyListEqb_iff {k : FieldK} (l₁ l₂ : Poly k) :
    polyListEqb l₁ l₂ = true ↔ l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [polyListEqb]
  | cons a as ih =>
    cases l₂ with
    | nil => simp [polyListEqb]
    | cons b bs =>
      simp only [polyListEqb, Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq]
      constructor
      · rintro ⟨hab, hbs⟩
        exact ⟨hab, (ih bs).mp hbs⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, (ih _).mpr rfl⟩

lemma ptEqb_iff {k : FieldK} (q₁ q₂ : DoubleOriginPt k) :
    ptEqb q₁ q₂ = true ↔ q₁ = q₂ := by
  cases q₁ <;> cases q₂ <;> simp [ptEqb]
  case away.away p1 h1 p2 h2 =>
    rw [polyListEqb_iff]
    constructor
    · intro h; have : p1 = p2 := Subtype.ext h; subst this; rfl
    · intro h; cases h; rfl

instance instDecidableEqDoubleOriginPt (k : FieldK) : DecidableEq (DoubleOriginPt k) :=
  fun a b => decidable_of_iff (ptEqb a b = true) (ptEqb_iff a b)

lemma zcCoeff_zcZero (k : FieldK) (q : DoubleOriginPt k) : zcCoeff (zcZero (k := k)) q = 0 := rfl

lemma zcCoeff_zcPoint {k : FieldK} (q' q : DoubleOriginPt k) :
    zcCoeff (zcPoint q') q = if q' = q then 1 else 0 := by
  simp only [zcPoint, zcCoeff, Int.add_zero]
  by_cases h : q' = q
  · have hb : ptEqb q' q = true := (ptEqb_iff q' q).mpr h
    rw [if_pos h, if_pos hb]
  · have hb : ptEqb q' q = false :=
      Bool.eq_false_iff.mpr (mt (ptEqb_iff q' q).mp h)
    rw [if_neg h, hb]
    rfl

lemma zcCoeff_zcAdd {k : FieldK} (z₁ z₂ : ZeroCycle k) (q : DoubleOriginPt k) :
    zcCoeff (zcAdd z₁ z₂) q = zcCoeff z₁ q + zcCoeff z₂ q := by
  induction z₁ with
  | nil => simp [zcAdd, zcCoeff]
  | cons e rest ih =>
    rcases e with ⟨q', c⟩
    change (if ptEqb q' q then c else 0) + zcCoeff (zcAdd rest z₂) q =
      ((if ptEqb q' q then c else 0) + zcCoeff rest q) + zcCoeff z₂ q
    rw [ih]
    ring

lemma zcCoeff_zcNeg {k : FieldK} (z : ZeroCycle k) (q : DoubleOriginPt k) :
    zcCoeff (zcNeg z) q = - zcCoeff z q := by
  induction z with
  | nil => simp [zcNeg, zcCoeff]
  | cons e rest ih =>
    rcases e with ⟨q', c⟩
    change (if ptEqb q' q then -c else 0) + zcCoeff (zcNeg rest) q =
      -((if ptEqb q' q then c else 0) + zcCoeff rest q)
    rw [ih]
    split_ifs <;> ring

lemma zcCoeff_zcSmul {k : FieldK} (n : Int) (z : ZeroCycle k) (q : DoubleOriginPt k) :
    zcCoeff (zcSmul n z) q = n * zcCoeff z q := by
  induction z with
  | nil => simp [zcSmul, zcCoeff]
  | cons e rest ih =>
    rcases e with ⟨q', c⟩
    change (if ptEqb q' q then n * c else 0) + zcCoeff (zcSmul n rest) q =
      n * ((if ptEqb q' q then c else 0) + zcCoeff rest q)
    rw [ih]
    split_ifs <;> ring

def zcDeg {k : FieldK} (z : ZeroCycle k) : Int :=
  zcCoeff z DoubleOriginPt.q1 - zcCoeff z DoubleOriginPt.q2

lemma zcDeg_zcZero (k : FieldK) : zcDeg (zcZero (k := k)) = 0 := rfl

lemma zcDeg_q1 (k : FieldK) : zcDeg (zcPoint (DoubleOriginPt.q1 (k := k))) = 1 := by
  unfold zcDeg
  rw [zcCoeff_zcPoint, zcCoeff_zcPoint, if_pos rfl, if_neg (fun h => by cases h)]
  rfl

lemma zcDeg_q2 (k : FieldK) : zcDeg (zcPoint (DoubleOriginPt.q2 (k := k))) = -1 := by
  unfold zcDeg
  rw [zcCoeff_zcPoint, zcCoeff_zcPoint, if_neg (fun h => by cases h), if_pos rfl]
  rfl

lemma zcDeg_away {k : FieldK} (p : MonicIrred k) (h : p.val ≠ polyX k) :
    zcDeg (zcPoint (DoubleOriginPt.away p h)) = 0 := by
  unfold zcDeg
  rw [zcCoeff_zcPoint, zcCoeff_zcPoint, if_neg (fun h => by cases h), if_neg (fun h => by cases h)]
  rfl

lemma zcDeg_zcAdd {k : FieldK} (z₁ z₂ : ZeroCycle k) :
    zcDeg (zcAdd z₁ z₂) = zcDeg z₁ + zcDeg z₂ := by
  simp [zcDeg, zcCoeff_zcAdd]; ring

lemma zcDeg_zcNeg {k : FieldK} (z : ZeroCycle k) :
    zcDeg (zcNeg z) = - zcDeg z := by
  simp [zcDeg, zcCoeff_zcNeg]; ring

lemma zcDeg_zcSmul {k : FieldK} (n : Int) (z : ZeroCycle k) :
    zcDeg (zcSmul n z) = n * zcDeg z := by
  simp [zcDeg, zcCoeff_zcSmul]; ring

lemma ratEquiv_zcDeg {k : FieldK} {z₁ z₂ : ZeroCycle k} (h : RatEquiv z₁ z₂) :
    zcDeg z₁ = zcDeg z₂ := by
  rcases h with ⟨r, hr⟩
  obtain ⟨a1, b1, ha1, hb1, hc1⟩ := hr DoubleOriginPt.q1
  obtain ⟨a2, b2, ha2, hb2, hc2⟩ := hr DoubleOriginPt.q2
  have ha : a1 = a2 := hasOrdAt_unique ha1 ha2
  have hb : b1 = b2 := hasOrdAt_unique hb1 hb2
  have h12 : zcCoeff (zcAdd z₁ (zcNeg z₂)) DoubleOriginPt.q1 =
      zcCoeff (zcAdd z₁ (zcNeg z₂)) DoubleOriginPt.q2 := by
    rw [hc1, hc2, ha, hb]
  rw [zcCoeff_zcAdd, zcCoeff_zcNeg, zcCoeff_zcAdd, zcCoeff_zcNeg] at h12
  unfold zcDeg
  omega

private noncomputable def ptIrred (k : FieldK) : DoubleOriginPt k → MonicIrred k
  | .q1 => polyXIrred k
  | .q2 => polyXIrred k
  | .away p _ => p

private lemma ptIrred_val {k : FieldK} (q : DoubleOriginPt k) :
    (ptIrred k q).val = ptPoly q := by
  cases q <;> rfl

private def irredCoeff {k : FieldK} (z : ZeroCycle k) (p : MonicIrred k) : Int :=
  if h : p.val = polyX k then zcCoeff z DoubleOriginPt.q1 else zcCoeff z (DoubleOriginPt.away p h)

private lemma irredCoeff_ptIrred {k : FieldK} {z : ZeroCycle k}
    (hq : zcCoeff z DoubleOriginPt.q1 = zcCoeff z DoubleOriginPt.q2)
    (q : DoubleOriginPt k) : irredCoeff z (ptIrred k q) = zcCoeff z q := by
  cases q with
  | q1 => simp [ptIrred, irredCoeff, polyXIrred_val]
  | q2 => simp [ptIrred, irredCoeff, polyXIrred_val, hq]
  | away p h => simp [ptIrred, irredCoeff, h]

private lemma zcCoeff_mem_of_ne_zero {k : FieldK} (z : ZeroCycle k) (q : DoubleOriginPt k)
    (h : zcCoeff z q ≠ 0) : ∃ c, (q, c) ∈ z := by
  induction z with
  | nil => simp [zcCoeff] at h
  | cons e rest ih =>
    rcases e with ⟨q', c⟩
    simp only [zcCoeff] at h
    by_cases hq : ptEqb q' q = true
    · have heq : q' = q := (ptEqb_iff q' q).mp hq
      subst heq
      exact ⟨c, List.mem_cons_self ..⟩
    · have hfalse : ptEqb q' q = false := Bool.eq_false_iff.mpr hq
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, zero_add] at h
      obtain ⟨c', hc'⟩ := ih h
      exact ⟨c', List.mem_cons_of_mem _ hc'⟩

private lemma ord_finset_prod {k : FieldK} (S : Finset (MonicIrred k)) (e : MonicIrred k → Nat)
    (p₀ : MonicIrred k) :
    (toPoly p₀.val) ^ (if p₀ ∈ S then e p₀ else 0) ∣ Finset.prod S (fun p => (toPoly p.val) ^ e p) ∧
    ¬ (toPoly p₀.val) ^ ((if p₀ ∈ S then e p₀ else 0) + 1) ∣ Finset.prod S (fun p => (toPoly p.val) ^ e p) := by
  have hprime := monicIrred_prime p₀
  have hp0_ne : toPoly p₀.val ≠ 0 := hprime.ne_zero
  have hnot_dvd : ∀ T : Finset (MonicIrred k), p₀ ∉ T →
      ¬ toPoly p₀.val ∣ Finset.prod T (fun p => (toPoly p.val) ^ e p) := by
    intro T hT hdvd
    rw [hprime.dvd_finsetProd_iff] at hdvd
    rcases hdvd with ⟨p, hpT, hp_dvd⟩
    have hpdvd1 : toPoly p₀.val ∣ toPoly p.val := hprime.dvd_of_dvd_pow hp_dvd
    have heq : p₀ = p := monicIrred_dvd_iff_eq.mp hpdvd1
    exact hT (heq ▸ hpT)
  by_cases hpS : p₀ ∈ S
  · simp only [if_pos hpS]
    have hsplit : Finset.prod S (fun p => (toPoly p.val) ^ e p) =
        (toPoly p₀.val) ^ e p₀ * Finset.prod (S.erase p₀) (fun p => (toPoly p.val) ^ e p) :=
      (Finset.mul_prod_erase S (fun p => (toPoly p.val) ^ e p) hpS).symm
    rw [hsplit]
    refine ⟨dvd_mul_right _ _, fun hdvd => ?_⟩
    rw [pow_succ] at hdvd
    have hpow_ne : (toPoly p₀.val) ^ e p₀ ≠ 0 := pow_ne_zero _ hp0_ne
    have h1 : toPoly p₀.val ∣ Finset.prod (S.erase p₀) (fun p => (toPoly p.val) ^ e p) :=
      (mul_dvd_mul_iff_left hpow_ne).mp hdvd
    exact hnot_dvd (S.erase p₀) (Finset.notMem_erase p₀ S) h1
  · simp only [if_neg hpS, pow_zero, zero_add, pow_one, one_dvd, true_and]
    exact hnot_dvd S hpS

private lemma toNat_sub_neg_toNat (c : Int) : (c.toNat : Int) - ((-c).toNat : Int) = c := by
  cases c with
  | ofNat n => simp
  | negSucc n => simp [Int.negSucc_eq]

lemma principalDivisor_of_zcDeg_zero {k : FieldK} (z : ZeroCycle k)
    (hz : zcCoeff z DoubleOriginPt.q1 = zcCoeff z DoubleOriginPt.q2) :
    ∃ r : RatFun k, IsPrincipalDivisor r z := by
  let S : Finset (MonicIrred k) := (z.map (fun e => ptIrred k e.1)).toFinset
  let numP : Polynomial (K k) := Finset.prod S (fun p => (toPoly p.val) ^ (irredCoeff z p).toNat)
  let denP : Polynomial (K k) := Finset.prod S (fun p => (toPoly p.val) ^ (- irredCoeff z p).toNat)
  have hnum_ne : numP ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p _
    exact pow_ne_zero _ (monicIrred_prime p).ne_zero
  have hden_ne : denP ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p _
    exact pow_ne_zero _ (monicIrred_prime p).ne_zero
  let r : RatFun k :=
    { num := ofPoly numP
      den := ofPoly denP
      num_ne := (isNonzero_iff (ofPoly numP)).mpr (by rw [toPoly_ofPoly]; exact hnum_ne)
      den_ne := (isNonzero_iff (ofPoly denP)).mpr (by rw [toPoly_ofPoly]; exact hden_ne) }
  refine ⟨r, fun q => ?_⟩
  let p₀ := ptIrred k q
  let a := if p₀ ∈ S then (irredCoeff z p₀).toNat else 0
  let b := if p₀ ∈ S then (- irredCoeff z p₀).toNat else 0
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [hasOrdAt_iff, ← ptIrred_val q]
    change (toPoly p₀.val) ^ a ∣ toPoly (ofPoly numP) ∧ ¬ (toPoly p₀.val) ^ (a + 1) ∣ toPoly (ofPoly numP)
    rw [toPoly_ofPoly]
    dsimp only [a, numP]
    exact ord_finset_prod S (fun p => (irredCoeff z p).toNat) p₀
  · rw [hasOrdAt_iff, ← ptIrred_val q]
    change (toPoly p₀.val) ^ b ∣ toPoly (ofPoly denP) ∧ ¬ (toPoly p₀.val) ^ (b + 1) ∣ toPoly (ofPoly denP)
    rw [toPoly_ofPoly]
    dsimp only [b, denP]
    exact ord_finset_prod S (fun p => (- irredCoeff z p).toNat) p₀
  · have hc_eq : zcCoeff z q = irredCoeff z p₀ := (irredCoeff_ptIrred hz q).symm
    rw [hc_eq]
    by_cases hpS : p₀ ∈ S
    · simp only [a, b, if_pos hpS]
      exact (toNat_sub_neg_toNat (irredCoeff z p₀)).symm
    · simp only [a, b, if_neg hpS]
      have hcz : irredCoeff z p₀ = 0 := by
        by_contra hne
        apply hpS
        simp only [S, List.mem_toFinset, List.mem_map]
        by_cases hpx : p₀.val = polyX k
        · have hq1 : zcCoeff z DoubleOriginPt.q1 ≠ 0 := by
            simpa [irredCoeff, hpx] using hne
          obtain ⟨c, hc⟩ := zcCoeff_mem_of_ne_zero z DoubleOriginPt.q1 hq1
          refine ⟨(DoubleOriginPt.q1, c), hc, ?_⟩
          exact Subtype.ext (by simp [ptIrred, polyXIrred_val, hpx])
        · have hqaw : zcCoeff z (DoubleOriginPt.away p₀ hpx) ≠ 0 := by
            simpa [irredCoeff, hpx] using hne
          obtain ⟨c, hc⟩ := zcCoeff_mem_of_ne_zero z (DoubleOriginPt.away p₀ hpx) hqaw
          exact ⟨(DoubleOriginPt.away p₀ hpx, c), hc, rfl⟩
      simp [hcz]

lemma ratEquiv_of_zcDeg_eq {k : FieldK} {z₁ z₂ : ZeroCycle k}
    (h : zcDeg z₁ = zcDeg z₂) : RatEquiv z₁ z₂ := by
  have hz : zcCoeff (zcAdd z₁ (zcNeg z₂)) DoubleOriginPt.q1 =
      zcCoeff (zcAdd z₁ (zcNeg z₂)) DoubleOriginPt.q2 := by
    rw [zcCoeff_zcAdd, zcCoeff_zcNeg, zcCoeff_zcAdd, zcCoeff_zcNeg]
    unfold zcDeg at h
    omega
  exact principalDivisor_of_zcDeg_zero (zcAdd z₁ (zcNeg z₂)) hz

noncomputable def a0Phi (k : FieldK) : A0 k → Int :=
  Quot.lift zcDeg (fun _ _ h => ratEquiv_zcDeg h)

def a0Psi (k : FieldK) (n : Int) : A0 k :=
  classOf [(DoubleOriginPt.q1, n)]

lemma a0Phi_a0Psi (k : FieldK) (n : Int) : a0Phi k (a0Psi k n) = n := by
  simp [a0Phi, a0Psi, classOf, zcDeg, zcCoeff]
  have h1 : ptEqb (DoubleOriginPt.q1 (k := k)) DoubleOriginPt.q1 = true := rfl
  have h2 : ptEqb (DoubleOriginPt.q1 (k := k)) DoubleOriginPt.q2 = false := rfl
  simp [h1, h2]

lemma a0Psi_a0Phi (k : FieldK) (x : A0 k) : a0Psi k (a0Phi k x) = x := by
  rcases Quot.exists_rep x with ⟨z, rfl⟩
  change a0Psi k (a0Phi k (classOf z)) = classOf z
  apply Quot.sound
  apply ratEquiv_of_zcDeg_eq
  have heq : a0Phi k (classOf z) = zcDeg z := rfl
  rw [heq]
  have h1 : ptEqb (DoubleOriginPt.q1 (k := k)) DoubleOriginPt.q1 = true := rfl
  have h2 : ptEqb (DoubleOriginPt.q1 (k := k)) DoubleOriginPt.q2 = false := rfl
  simp [zcDeg, zcCoeff, h1, h2]

lemma a0Psi_zero (k : FieldK) : a0Psi k 0 = classOf (zcZero (k := k)) := by
  rw [← a0Psi_a0Phi k (classOf zcZero)]
  rfl

lemma part4_witness (k : FieldK) : ∃ p : MonicIrred k, p.val ≠ polyX k := by
  let Q : Polynomial (K k) := Polynomial.X - 1
  have hmon : Q.Monic := Polynomial.monic_X_sub_C 1
  have hirr : Irreducible Q := Polynomial.irreducible_X_sub_C 1
  let p : MonicIrred k :=
    ⟨ofPoly Q, polyTrim_ofPoly Q,
      (isMonic_iff (ofPoly Q)).mpr (by rw [toPoly_ofPoly]; exact hmon),
      (isIrred_iff (ofPoly Q)).mpr (by rw [toPoly_ofPoly]; exact hirr)⟩
  refine ⟨p, fun h => ?_⟩
  have htp := congrArg toPoly h
  rw [toPoly_ofPoly, toPoly_polyX] at htp
  have h10 : (1 : Polynomial (K k)) = 0 := by
    calc (1 : Polynomial (K k)) = Polynomial.X - Q := by simp [Q]
      _ = Polynomial.X - Polynomial.X := by rw [htp]
      _ = 0 := sub_self _
  exact one_ne_zero h10

-- Part 5 concrete fields
def fieldF2 : FieldK where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  decEq := inferInstance
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg_cancel := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  one_ne_zero := by decide
  mul_inv_cancel := by decide

def fieldRat : FieldK where
  Carrier := ℚ
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  decEq := inferInstance
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := left_distrib
  one_ne_zero := one_ne_zero
  mul_inv_cancel := fun a ha => mul_inv_cancel₀ ha

private lemma fieldNatCast_rat (n : Nat) : fieldNatCast fieldRat n = (n : ℚ) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change fieldRat.add (fieldNatCast fieldRat m) fieldRat.one = ((m + 1 : Nat) : ℚ)
    rw [ih]
    change (m : ℚ) + 1 = ((m + 1 : Nat) : ℚ)
    push_cast
    rfl

end OMA.P_mo_426111

theorem OMA.solution : type_of% @OMA.S_mo_426111.main := by
  refine ⟨fun k => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- Part 1
    refine ⟨OMA.P_mo_426111.embedU1_inj k, OMA.P_mo_426111.embedU2_inj k, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp [embedU1, embedU2, hp]
    · exact OMA.P_mo_426111.embedU1_covering k
    · intro h; cases h
    · exact ⟨OMA.P_mo_426111.globalSectionEquiv k, fun _ => rfl⟩
  · -- Part 2
    refine ⟨OMA.P_mo_426111.open_inter_nonempty, ?_, ?_, ?_, OMA.P_mo_426111.closed_inf_eq_univ⟩
    · intro U V hU hV hUq1 hVq2
      exact OMA.P_mo_426111.open_inter_nonempty U V hU hV ⟨DoubleOriginPt.q1, hUq1⟩ ⟨DoubleOriginPt.q2, hVq2⟩
    · exact OMA.P_mo_426111.chartU1_open_not_closed k
    · exact OMA.P_mo_426111.chartU2_open_not_closed k
  · -- Part 3
    let phi := OMA.P_mo_426111.a0Phi k
    let psi := OMA.P_mo_426111.a0Psi k
    let a0Add : A0 k → A0 k → A0 k := fun x y => psi (phi x + phi y)
    let a0Neg : A0 k → A0 k := fun x => psi (- phi x)
    let a0Smul : Int → A0 k → A0 k := fun n x => psi (n * phi x)
    let e : ChowRing k ≃ DualNumbersZ :=
      { toFun := fun x => (x.1, phi x.2)
        invFun := fun y => (y.1, psi y.2)
        left_inv := fun x => Prod.ext rfl (OMA.P_mo_426111.a0Psi_a0Phi k x.2)
        right_inv := fun y => Prod.ext rfl (OMA.P_mo_426111.a0Phi_a0Psi k y.2) }
    let c1 : PicX k ≃ A0 k :=
      { toFun := Quot.lift (fun u => psi u.2) (fun u v h => by
          rcases h with ⟨_, _, _, hu⟩; rw [hu])
        invFun := fun x => Quot.mk (@PicRel k) (⟨k.one, k.one_ne_zero⟩, phi x)
        left_inv := fun u => by
          rcases Quot.exists_rep u with ⟨v, rfl⟩
          apply Quot.sound
          change PicRel (⟨k.one, k.one_ne_zero⟩, OMA.P_mo_426111.a0Phi k (OMA.P_mo_426111.a0Psi k v.2)) v
          refine ⟨v.1, ⟨k.one, k.one_ne_zero⟩, ?_, ?_⟩
          · rw [k.one_mul, k.mul_comm, k.one_mul]
          · exact OMA.P_mo_426111.a0Phi_a0Psi k v.2
        right_inv := fun x => OMA.P_mo_426111.a0Psi_a0Phi k x }
    refine ⟨a0Add, a0Neg, a0Smul, e, c1, ?_⟩
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z₁ z₂
      change psi (phi (classOf z₁) + phi (classOf z₂)) = classOf (zcAdd z₁ z₂)
      have h1 : phi (classOf z₁) = OMA.P_mo_426111.zcDeg z₁ := rfl
      have h2 : phi (classOf z₂) = OMA.P_mo_426111.zcDeg z₂ := rfl
      rw [h1, h2, ← OMA.P_mo_426111.zcDeg_zcAdd]
      exact OMA.P_mo_426111.a0Psi_a0Phi k (classOf (zcAdd z₁ z₂))
    · intro z
      change psi (- phi (classOf z)) = classOf (zcNeg z)
      have h1 : phi (classOf z) = OMA.P_mo_426111.zcDeg z := rfl
      rw [h1, ← OMA.P_mo_426111.zcDeg_zcNeg]
      exact OMA.P_mo_426111.a0Psi_a0Phi k (classOf (zcNeg z))
    · intro n z
      change psi (n * phi (classOf z)) = classOf (zcSmul n z)
      have h1 : phi (classOf z) = OMA.P_mo_426111.zcDeg z := rfl
      rw [h1, ← OMA.P_mo_426111.zcDeg_zcSmul]
      exact OMA.P_mo_426111.a0Psi_a0Phi k (classOf (zcSmul n z))
    · simp [e, phi, OMA.P_mo_426111.a0Phi, classOf, OMA.P_mo_426111.zcDeg_zcZero, dualOne]
    · simp [e, phi, OMA.P_mo_426111.a0Phi, ptClass, classOf, OMA.P_mo_426111.zcDeg_q1, dualEps]
    · simp [e, phi, OMA.P_mo_426111.a0Phi, ptClass, classOf, OMA.P_mo_426111.zcDeg_q2, dualNeg, dualEps]
    · intro p hp
      simp [e, phi, OMA.P_mo_426111.a0Phi, ptClass, classOf, OMA.P_mo_426111.zcDeg_away, dualZero]
    · intro x y
      refine Prod.ext rfl ?_
      change OMA.P_mo_426111.a0Phi k (OMA.P_mo_426111.a0Psi k
        (OMA.P_mo_426111.a0Phi k x.2 + OMA.P_mo_426111.a0Phi k y.2)) =
        OMA.P_mo_426111.a0Phi k x.2 + OMA.P_mo_426111.a0Phi k y.2
      exact OMA.P_mo_426111.a0Phi_a0Psi k _
    · intro x y
      refine Prod.ext rfl ?_
      change OMA.P_mo_426111.a0Phi k (OMA.P_mo_426111.a0Psi k
        (OMA.P_mo_426111.a0Phi k (OMA.P_mo_426111.a0Psi k (x.1 * OMA.P_mo_426111.a0Phi k y.2)) +
         OMA.P_mo_426111.a0Phi k (OMA.P_mo_426111.a0Psi k (y.1 * OMA.P_mo_426111.a0Phi k x.2)))) =
        x.1 * OMA.P_mo_426111.a0Phi k y.2 + OMA.P_mo_426111.a0Phi k x.2 * y.1
      rw [OMA.P_mo_426111.a0Phi_a0Psi, OMA.P_mo_426111.a0Phi_a0Psi, OMA.P_mo_426111.a0Phi_a0Psi]
      ring
    · simp only [a0Add, phi, psi, OMA.P_mo_426111.a0Phi, ptClass, classOf,
        OMA.P_mo_426111.zcDeg_q1, OMA.P_mo_426111.zcDeg_q2]
      exact OMA.P_mo_426111.a0Psi_zero k
    · intro p hp
      have heq : phi (ptClass (DoubleOriginPt.away p hp)) = phi (classOf zcZero) := by
        simp [phi, OMA.P_mo_426111.a0Phi, ptClass, classOf, OMA.P_mo_426111.zcDeg_away,
          OMA.P_mo_426111.zcDeg_zcZero]
      have hpsi := congrArg psi heq
      simpa [phi, psi, OMA.P_mo_426111.a0Psi_a0Phi] using hpsi
    · intro n hn hzero
      have hphi := congrArg phi hzero
      have h1 : phi (ptClass (DoubleOriginPt.q1 (k := k))) = 1 := OMA.P_mo_426111.zcDeg_q1 k
      have h0 : phi (classOf (zcZero (k := k))) = 0 := OMA.P_mo_426111.zcDeg_zcZero k
      change phi (psi (n * phi (ptClass (DoubleOriginPt.q1 (k := k))))) = phi (classOf (zcZero (k := k))) at hphi
      rw [h1, h0, mul_one] at hphi
      exact hn ((OMA.P_mo_426111.a0Phi_a0Psi k n).symm.trans hphi)
    · refine Prod.ext (by ring) ?_
      have h1 : phi (ptClass (DoubleOriginPt.q1 (k := k))) = 1 := OMA.P_mo_426111.zcDeg_q1 k
      change psi (phi (psi (0 * phi (ptClass (DoubleOriginPt.q1 (k := k))))) +
        phi (psi (0 * phi (ptClass (DoubleOriginPt.q1 (k := k)))))) = classOf zcZero
      rw [h1]
      simp only [zero_mul, phi, psi, OMA.P_mo_426111.a0Phi_a0Psi, add_zero]
      exact OMA.P_mo_426111.a0Psi_zero k
    · intro u
      simp [c1, a0Smul, phi, psi, OMA.P_mo_426111.a0Phi, ptClass, classOf, OMA.P_mo_426111.zcDeg_q1]
  · -- Part 4
    exact OMA.P_mo_426111.part4_witness k
  · -- Part 5a
    exact ⟨OMA.P_mo_426111.fieldF2, rfl⟩
  · -- Part 5b
    refine ⟨OMA.P_mo_426111.fieldRat, fun n => ?_⟩
    rw [OMA.P_mo_426111.fieldNatCast_rat]
    change ((n + 1 : Nat) : ℚ) ≠ 0
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
