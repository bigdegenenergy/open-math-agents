import OMAStatements.S_mo_268164

open OMA.S_mo_268164

namespace OMA.P_mo_268164

/-! ## Section 1: CommRingData basic lemmas -/

lemma r_add_zero (R : CommRingData) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

lemma r_add_right_neg (R : CommRingData) (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

lemma r_add_cancel_right (R : CommRingData) {a b c : R.Carrier}
    (h : R.add a c = R.add b c) : a = b := by
  have h1 := congrArg (fun x => R.add x (R.neg c)) h
  rw [R.add_assoc, R.add_assoc, r_add_right_neg, r_add_zero, r_add_zero] at h1
  exact h1

lemma r_mul_one (R : CommRingData) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

lemma r_right_distrib (R : CommRingData) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

lemma r_mul_zero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add R.zero (R.mul a R.zero) := by
    rw [← R.left_distrib, R.zero_add, R.zero_add]
  exact r_add_cancel_right R h

lemma r_zero_mul (R : CommRingData) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

lemma r_neg_zero (R : CommRingData) : R.neg R.zero = R.zero := by
  rw [← r_add_zero R (R.neg R.zero), R.add_left_neg]

/-! ## Section 2: Finite sums in CommRingData and GradedSMod -/

def rFinSum (R : CommRingData) : (k : Nat) → (Fin k → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | k + 1, f => R.add (rFinSum R k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨k, Nat.lt_succ_self k⟩)

lemma rFinSum_unique (R : CommRingData) {N : Nat} (k : Nat) (hk : k ≤ N)
    (i0 : Fin N) (f : Fin N → R.Carrier)
    (hf : ∀ i : Fin N, i ≠ i0 → f i = R.zero) :
    rFinSum R k (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) =
      if i0.val < k then f i0 else R.zero := by
  induction k with
  | zero =>
    simp [rFinSum]
  | succ k ih =>
    have hk' : k ≤ N := Nat.le_of_lt hk
    have ih' := ih hk'
    dsimp only [rFinSum]
    rw [ih']
    by_cases hlt : i0.val < k
    · have hne : (⟨k, hk⟩ : Fin N) ≠ i0 := by
        intro heq
        have hv : k = i0.val := congrArg Fin.val heq
        omega
      rw [if_pos hlt, hf _ hne, r_add_zero, if_pos (Nat.lt_succ_of_lt hlt)]
    · rw [if_neg hlt]
      by_cases heq : i0.val = k
      · have hfin : (⟨k, hk⟩ : Fin N) = i0 := Fin.ext heq.symm
        rw [hfin, R.zero_add, if_pos (by omega)]
      · have hne : (⟨k, hk⟩ : Fin N) ≠ i0 := by
          intro h
          exact heq (congrArg Fin.val h).symm
        rw [hf _ hne, R.zero_add, if_neg (by omega)]

lemma rFinSum_unique_self (R : CommRingData) {N : Nat} (i0 : Fin N) (f : Fin N → R.Carrier)
    (hf : ∀ i : Fin N, i ≠ i0 → f i = R.zero) :
    rFinSum R N f = f i0 := by
  have h := rFinSum_unique R N (Nat.le_refl N) i0 f hf
  rw [if_pos i0.isLt] at h
  exact h

/-! ## Section 3: intModFin arithmetic -/

lemma intModFin_eq_iff (N : Nat) (hN : 0 < N) (a b : Int) :
    intModFin N hN a = intModFin N hN b ↔ a % (N : Int) = b % (N : Int) := by
  simp only [intModFin, Fin.ext_iff]
  have ha0 : 0 ≤ a % (N : Int) := Int.emod_nonneg a (by omega)
  have hb0 : 0 ≤ b % (N : Int) := Int.emod_nonneg b (by omega)
  omega

lemma intModFin_add_one (N : Nat) (hN : 0 < N) (z : Int) :
    intModFin N hN (z + 1) = ⟨((intModFin N hN z).val + 1) % N, Nat.mod_lt _ hN⟩ := by
  apply Fin.ext
  dsimp only [intModFin]
  have hN0 : (0 : Int) < (N : Int) := by omega
  have hz0 : 0 ≤ z % (N : Int) := Int.emod_nonneg z (by omega)
  have hzN : z % (N : Int) < (N : Int) := Int.emod_lt_of_pos z hN0
  have h1 : (z + 1) % (N : Int) = (z % (N : Int) + 1) % (N : Int) := by
    rw [Int.add_emod]
    by_cases hN1 : N = 1
    · subst hN1
      simp
    · have hmod1 : (1 : Int) % (N : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod1]
  rw [h1]
  by_cases hwrap : z % (N : Int) + 1 < (N : Int)
  · rw [Int.emod_eq_of_lt (by omega) hwrap]
    have hnat : (z % (N : Int)).toNat + 1 < N := by omega
    rw [Nat.mod_eq_of_lt hnat]
    omega
  · have hwrap_eq : z % (N : Int) + 1 = (N : Int) := by omega
    rw [hwrap_eq, Int.emod_self]
    have hnat : (z % (N : Int)).toNat + 1 = N := by omega
    rw [hnat, Nat.mod_self]
    rfl

lemma intModFin_succ_eq_iff (N : Nat) (hN : 0 < N) (i : Fin N) (z : Int) :
    intModFin N hN (z + 1) = ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩ ↔
      intModFin N hN z = i := by
  rw [intModFin_add_one N hN z, Fin.ext_iff, Fin.ext_iff]
  dsimp only
  have hk : (intModFin N hN z).val < N := (intModFin N hN z).isLt
  have hi : i.val < N := i.isLt
  constructor
  · intro h
    by_cases h1 : (intModFin N hN z).val + 1 < N <;> by_cases h2 : i.val + 1 < N
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
      omega
    · have hi' : i.val + 1 = N := by omega
      rw [Nat.mod_eq_of_lt h1, hi', Nat.mod_self] at h
      omega
    · have hk' : (intModFin N hN z).val + 1 = N := by omega
      rw [hk', Nat.mod_self, Nat.mod_eq_of_lt h2] at h
      omega
    · omega
  · intro h
    rw [h]

lemma intModFin_eq_zero_of_neg_lt (N : Nat) (hN : 0 < N) (a b : Nat)
    (ha : a < N) (hb : b < N) :
    intModFin N hN (-(N : Int) + (a : Int)) = intModFin N hN (-(b : Int)) ↔
      a = N - b ∨ (b = 0 ∧ a = 0) := by
  rw [intModFin_eq_iff]
  have h1 : (-(N : Int) + (a : Int)) % (N : Int) = (a : Int) := by
    have : -(N : Int) + (a : Int) = (a : Int) + (-1) * (N : Int) := by omega
    rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [h1]
  by_cases hb0 : b = 0
  · subst hb0
    have hz : (-((0 : Nat) : Int)) = 0 := rfl
    rw [hz, Int.zero_emod]
    omega
  · have h2 : (-(b : Int)) % (N : Int) = (N : Int) - (b : Int) := by
      have : -(b : Int) = ((N : Int) - (b : Int)) + (-1) * (N : Int) := by omega
      rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [h2]
    omega

/-! ## Section 4: LaurentPoly operations and lemmas -/

lemma laurent_ext {R : CommRingData} {f g : LaurentPoly R}
    (h : ∀ n : Int, lCoeff f n = lCoeff g n) : f = g := by
  induction f using Quotient.ind with
  | _ a =>
    induction g using Quotient.ind with
    | _ b =>
      exact Quotient.sound (fun n => h n)

lemma lCoeff_lZero (R : CommRingData) (n : Int) : lCoeff (lZero R) n = R.zero := rfl

lemma lCoeff_lAdd {R : CommRingData} (f g : LaurentPoly R) (n : Int) :
    lCoeff (lAdd f g) n = R.add (lCoeff f n) (lCoeff g n) := by
  induction f using Quotient.ind with
  | _ a =>
    induction g using Quotient.ind with
    | _ b => rfl

lemma lCoeff_lShift {R : CommRingData} (k : Int) (f : LaurentPoly R) (n : Int) :
    lCoeff (lShift k f) n = lCoeff f (n - k) := by
  induction f using Quotient.ind with
  | _ a => rfl

lemma lAdd_lZero_left {R : CommRingData} (f : LaurentPoly R) : lAdd (lZero R) f = f := by
  apply laurent_ext
  intro n
  rw [lCoeff_lAdd, lCoeff_lZero, R.zero_add]

lemma lAdd_lZero_right {R : CommRingData} (f : LaurentPoly R) : lAdd f (lZero R) = f := by
  apply laurent_ext
  intro n
  rw [lCoeff_lAdd, lCoeff_lZero, r_add_zero]

lemma lAdd_assoc {R : CommRingData} (f g h : LaurentPoly R) :
    lAdd (lAdd f g) h = lAdd f (lAdd g h) := by
  apply laurent_ext
  intro n
  simp only [lCoeff_lAdd, R.add_assoc]

lemma lAdd_comm {R : CommRingData} (f g : LaurentPoly R) :
    lAdd f g = lAdd g f := by
  apply laurent_ext
  intro n
  simp only [lCoeff_lAdd, R.add_comm]

lemma lShift_lShift {R : CommRingData} (a b : Int) (f : LaurentPoly R) :
    lShift a (lShift b f) = lShift (a + b) f := by
  apply laurent_ext
  intro n
  simp only [lCoeff_lShift]
  have : n - a - b = n - (a + b) := by omega
  rw [this]

lemma lShift_zero {R : CommRingData} (f : LaurentPoly R) : lShift 0 f = f := by
  apply laurent_ext
  intro n
  simp only [lCoeff_lShift, Int.sub_zero]

lemma lShift_lZero {R : CommRingData} (k : Int) : lShift k (lZero R) = lZero R := by
  apply laurent_ext
  intro n
  rw [lCoeff_lShift, lCoeff_lZero, lCoeff_lZero]

lemma lShift_lAdd {R : CommRingData} (k : Int) (f g : LaurentPoly R) :
    lShift k (lAdd f g) = lAdd (lShift k f) (lShift k g) := by
  apply laurent_ext
  intro n
  simp only [lCoeff_lShift, lCoeff_lAdd]

def lNeg {R : CommRingData} (f : LaurentPoly R) : LaurentPoly R :=
  Quotient.lift
    (fun a : RawLaurent R => Quotient.mk (laurentSetoid R)
      ⟨fun n => R.neg (a.coeff n), a.lo, a.hi,
       fun n hn => by rw [a.zero_below n hn, r_neg_zero],
       fun n hn => by rw [a.zero_above n hn, r_neg_zero]⟩)
    (fun _ _ (hf : ∀ m, _) => Quotient.sound fun n => by dsimp only; rw [hf n])
    f

lemma lCoeff_lNeg {R : CommRingData} (f : LaurentPoly R) (n : Int) :
    lCoeff (lNeg f) n = R.neg (lCoeff f n) := by
  induction f using Quotient.ind with
  | _ a => rfl

lemma lAdd_lNeg_left {R : CommRingData} (f : LaurentPoly R) :
    lAdd (lNeg f) f = lZero R := by
  apply laurent_ext
  intro n
  rw [lCoeff_lAdd, lCoeff_lNeg, lCoeff_lZero, R.add_left_neg]

def lSmul {R : CommRingData} (c : R.Carrier) (f : LaurentPoly R) : LaurentPoly R :=
  Quotient.lift
    (fun a : RawLaurent R => Quotient.mk (laurentSetoid R)
      ⟨fun n => R.mul c (a.coeff n), a.lo, a.hi,
       fun n hn => by rw [a.zero_below n hn, r_mul_zero],
       fun n hn => by rw [a.zero_above n hn, r_mul_zero]⟩)
    (fun _ _ (hf : ∀ m, _) => Quotient.sound fun n => by dsimp only; rw [hf n])
    f

lemma lCoeff_lSmul {R : CommRingData} (c : R.Carrier) (f : LaurentPoly R) (n : Int) :
    lCoeff (lSmul c f) n = R.mul c (lCoeff f n) := by
  induction f using Quotient.ind with
  | _ a => rfl

def lProj {R : CommRingData} (N : Nat) (hN : 0 < N) (i : Fin N) (f : LaurentPoly R) :
    LaurentPoly R :=
  Quotient.lift
    (fun a : RawLaurent R => Quotient.mk (laurentSetoid R)
      ⟨fun n => if intModFin N hN n = i then a.coeff n else R.zero, a.lo, a.hi,
       fun n hn => by split <;> first | exact a.zero_below n hn | rfl,
       fun n hn => by split <;> first | exact a.zero_above n hn | rfl⟩)
    (fun _ _ (hf : ∀ m, _) => Quotient.sound fun n => by
      dsimp only
      split
      · exact hf n
      · rfl)
    f

lemma lCoeff_lProj {R : CommRingData} (N : Nat) (hN : 0 < N) (i : Fin N)
    (f : LaurentPoly R) (n : Int) :
    lCoeff (lProj N hN i f) n = if intModFin N hN n = i then lCoeff f n else R.zero := by
  induction f using Quotient.ind with
  | _ a => rfl

def lSingle (R : CommRingData) (k : Int) (c : R.Carrier) : LaurentPoly R :=
  Quotient.mk (laurentSetoid R)
    ⟨fun n => if n = k then c else R.zero, k, k,
     fun n hn => if_neg (by omega),
     fun n hn => if_neg (by omega)⟩

lemma lCoeff_lSingle (R : CommRingData) (k : Int) (c : R.Carrier) (n : Int) :
    lCoeff (lSingle R k c) n = if n = k then c else R.zero := rfl

def lWindow (R : CommRingData) (lo hi : Int) (val : Int → R.Carrier) : LaurentPoly R :=
  Quotient.mk (laurentSetoid R)
    ⟨fun n => if lo ≤ n ∧ n ≤ hi then val n else R.zero, lo, hi,
     fun n hn => if_neg (by omega),
     fun n hn => if_neg (by omega)⟩

lemma lCoeff_lWindow (R : CommRingData) (lo hi : Int) (val : Int → R.Carrier) (n : Int) :
    lCoeff (lWindow R lo hi val) n = if lo ≤ n ∧ n ≤ hi then val n else R.zero := rfl

/-! ## Section 5: Canonical GradedSMod instances W2 and KShift -/

def w2Mod (R : CommRingData) (N : Nat) (hN : 0 < N) (m2 : Nat) : GradedSMod R N hN where
  Carrier := { p : LaurentPoly R × LaurentPoly R // InW2 m2 p }
  zero := ⟨(lZero R, lZero R), fun _ _ => rfl, fun _ _ => rfl⟩
  add x y := ⟨(lAdd x.val.1 y.val.1, lAdd x.val.2 y.val.2),
    fun n hn => by rw [lCoeff_lAdd, x.property.1 n hn, y.property.1 n hn, R.zero_add],
    fun n hn => by rw [lCoeff_lAdd, x.property.2 n hn, y.property.2 n hn, R.zero_add]⟩
  neg x := ⟨(lNeg x.val.1, lNeg x.val.2),
    fun n hn => by rw [lCoeff_lNeg, x.property.1 n hn, r_neg_zero],
    fun n hn => by rw [lCoeff_lNeg, x.property.2 n hn, r_neg_zero]⟩
  smul c x := ⟨(lSmul c x.val.1, lSmul c x.val.2),
    fun n hn => by rw [lCoeff_lSmul, x.property.1 n hn, r_mul_zero],
    fun n hn => by rw [lCoeff_lSmul, x.property.2 n hn, r_mul_zero]⟩
  actU x := ⟨(lShift 1 x.val.1, lShift 1 x.val.2),
    fun n hn => by rw [lCoeff_lShift]; exact x.property.1 (n - 1) (by omega),
    fun n hn => by rw [lCoeff_lShift]; exact x.property.2 (n - 1) (by omega)⟩
  proj i x := ⟨(lProj N hN i x.val.1, lProj N hN i x.val.2),
    fun n hn => by
      rw [lCoeff_lProj]
      split
      · exact x.property.1 n hn
      · rfl,
    fun n hn => by
      rw [lCoeff_lProj]
      split
      · exact x.property.2 n hn
      · rfl⟩
  add_assoc x y z := by
    apply Subtype.ext; apply Prod.ext <;> exact lAdd_assoc _ _ _
  zero_add x := by
    apply Subtype.ext; apply Prod.ext <;> exact lAdd_lZero_left _
  add_comm x y := by
    apply Subtype.ext; apply Prod.ext <;> exact lAdd_comm _ _
  add_left_neg x := by
    apply Subtype.ext; apply Prod.ext <;> exact lAdd_lNeg_left _
  smul_add c x y := by
    apply Subtype.ext; apply Prod.ext <;>
    · apply laurent_ext; intro n
      simp only [lCoeff_lSmul, lCoeff_lAdd, R.left_distrib]
  smul_one x := by
    apply Subtype.ext; apply Prod.ext <;>
    · apply laurent_ext; intro n
      simp only [lCoeff_lSmul, R.one_mul]
  smul_mul a b x := by
    apply Subtype.ext; apply Prod.ext <;>
    · apply laurent_ext; intro n
      simp only [lCoeff_lSmul, R.mul_assoc]
  actU_add x y := by
    apply Subtype.ext; apply Prod.ext <;> exact lShift_lAdd 1 _ _
  actU_smul c x := by
    apply Subtype.ext; apply Prod.ext <;>
    · apply laurent_ext; intro n
      simp only [lCoeff_lShift, lCoeff_lSmul]
  proj_add i x y := by
    apply Subtype.ext; apply Prod.ext <;>
    · apply laurent_ext; intro n
      simp only [lCoeff_lProj, lCoeff_lAdd]
      split
      · rfl
      · rw [R.zero_add]
  proj_smul i c x := by
    apply Subtype.ext; apply Prod.ext <;>
    · apply laurent_ext; intro n
      simp only [lCoeff_lProj, lCoeff_lSmul]
      split
      · rfl
      · rw [r_mul_zero]
  proj_idem i j x := by
    apply Subtype.ext; apply Prod.ext <;>
    · apply laurent_ext; intro n
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        dsimp only
        simp only [lCoeff_lProj]
        by_cases hn : intModFin N hN n = i
        · simp only [if_pos hn]
        · simp only [if_neg hn]
      · rw [if_neg hij]
        dsimp only
        simp only [lCoeff_lProj]
        by_cases hnj : intModFin N hN n = j
        · rw [if_pos hnj, if_neg (by rw [hnj]; exact Ne.symm hij)]; rfl
        · rw [if_neg hnj]; rfl
  proj_actU i x := by
    apply Subtype.ext; apply Prod.ext <;>
    · apply laurent_ext; intro n
      simp only [lCoeff_lProj, lCoeff_lShift]
      have hiff := intModFin_succ_eq_iff N hN i (n - 1)
      have hsub : n - 1 + 1 = n := by omega
      rw [hsub] at hiff
      by_cases hn : intModFin N hN (n - 1) = i
      · rw [if_pos (hiff.mpr hn), if_pos hn]
      · have hn' : intModFin N hN n ≠ ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩ :=
          fun h => hn (hiff.mp h)
        rw [if_neg hn', if_neg hn]

lemma w2Mod_isW2ModWith (R : CommRingData) (N : Nat) (hN : 0 < N) (m2 : Nat) :
    IsW2ModWith R N hN m2 (w2Mod R N hN m2) rfl := by
  refine ⟨rfl, fun _ _ => rfl, fun c x n => ⟨?_, ?_⟩, fun _ => rfl, fun i x n => ⟨?_, ?_⟩⟩
  · exact lCoeff_lSmul c x.val.1 n
  · exact lCoeff_lSmul c x.val.2 n
  · exact lCoeff_lProj N hN i x.val.1 n
  · exact lCoeff_lProj N hN i x.val.2 n

lemma w2Mod_modFinSum_coeff (R : CommRingData) (N : Nat) (hN : 0 < N) (m2 : Nat)
    (k : Nat) (f : Fin k → (w2Mod R N hN m2).Carrier) (n : Int) :
    lCoeff (modFinSum (w2Mod R N hN m2) k f).val.1 n =
      rFinSum R k (fun i => lCoeff (f i).val.1 n) ∧
    lCoeff (modFinSum (w2Mod R N hN m2) k f).val.2 n =
      rFinSum R k (fun i => lCoeff (f i).val.2 n) := by
  induction k with
  | zero =>
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    have ih' := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    dsimp only [modFinSum, rFinSum]
    have hadd1 : lCoeff ((w2Mod R N hN m2).add
        (modFinSum (w2Mod R N hN m2) k fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (f ⟨k, Nat.lt_succ_self k⟩)).val.1 n =
        R.add (lCoeff (modFinSum (w2Mod R N hN m2) k fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val.1 n)
          (lCoeff (f ⟨k, Nat.lt_succ_self k⟩).val.1 n) := lCoeff_lAdd _ _ _
    have hadd2 : lCoeff ((w2Mod R N hN m2).add
        (modFinSum (w2Mod R N hN m2) k fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (f ⟨k, Nat.lt_succ_self k⟩)).val.2 n =
        R.add (lCoeff (modFinSum (w2Mod R N hN m2) k fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val.2 n)
          (lCoeff (f ⟨k, Nat.lt_succ_self k⟩).val.2 n) := lCoeff_lAdd _ _ _
    rw [hadd1, hadd2, ih'.1, ih'.2]
    exact ⟨rfl, rfl⟩

lemma w2Mod_decomposed (R : CommRingData) (N : Nat) (hN : 0 < N) (m2 : Nat) :
    IsGradedDecomposed (w2Mod R N hN m2) := by
  intro x
  apply Subtype.ext; apply Prod.ext <;>
  · apply laurent_ext; intro n
    have hc := w2Mod_modFinSum_coeff R N hN m2 N (fun i => (w2Mod R N hN m2).proj i x) n
    first | rw [hc.1] | rw [hc.2]
    have huniq := rFinSum_unique R N (Nat.le_refl N) (intModFin N hN n)
      (fun i => lCoeff ((w2Mod R N hN m2).proj i x).val.1 n)
    have huniq2 := rFinSum_unique R N (Nat.le_refl N) (intModFin N hN n)
      (fun i => lCoeff ((w2Mod R N hN m2).proj i x).val.2 n)
    first
    | (rw [huniq (fun i hi => by
          dsimp only [w2Mod]
          rw [lCoeff_lProj, if_neg (Ne.symm hi)])]
       rw [if_pos (intModFin N hN n).isLt]
       dsimp only [w2Mod]
       rw [lCoeff_lProj, if_pos rfl])
    | (rw [huniq2 (fun i hi => by
          dsimp only [w2Mod]
          rw [lCoeff_lProj, if_neg (Ne.symm hi)])]
       rw [if_pos (intModFin N hN n).isLt]
       dsimp only [w2Mod]
       rw [lCoeff_lProj, if_pos rfl])

def kShiftMod (R : CommRingData) (N : Nat) (hN : 0 < N) (m2 : Nat) (s : Int) :
    GradedSMod R N hN where
  Carrier := kShiftCarrier R m2
  zero _ := R.zero
  add x y j := R.add (x j) (y j)
  neg x j := R.neg (x j)
  smul c x j := R.mul c (x j)
  actU x j := if h : 0 < j.val then x ⟨j.val - 1, by omega⟩ else R.zero
  proj i x j :=
    if intModFin N hN (-(N : Int) + s + (j.val : Int)) = i then x j else R.zero
  add_assoc x y z := funext fun j => R.add_assoc (x j) (y j) (z j)
  zero_add x := funext fun j => R.zero_add (x j)
  add_comm x y := funext fun j => R.add_comm (x j) (y j)
  add_left_neg x := funext fun j => R.add_left_neg (x j)
  smul_add c x y := funext fun j => R.left_distrib c (x j) (y j)
  smul_one x := funext fun j => R.one_mul (x j)
  smul_mul a b x := funext fun j => R.mul_assoc a b (x j)
  actU_add x y := funext fun j => by
    dsimp only
    split
    · rfl
    · rw [R.zero_add]
  actU_smul c x := funext fun j => by
    dsimp only
    split
    · rfl
    · rw [r_mul_zero]
  proj_add i x y := funext fun j => by
    dsimp only
    split
    · rfl
    · rw [R.zero_add]
  proj_smul i c x := funext fun j => by
    dsimp only
    split
    · rfl
    · rw [r_mul_zero]
  proj_idem i1 i2 x := by
    let p1 : kShiftCarrier R m2 :=
      fun j => if intModFin N hN (-(N : Int) + s + (j.val : Int)) = i1 then x j else R.zero
    let z0 : kShiftCarrier R m2 := fun _ => R.zero
    by_cases hij : i1 = i2
    · subst hij
      refine Eq.trans ?_ (if_pos (rfl : i1 = i1) (t := p1) (e := z0)).symm
      funext j
      dsimp only [p1]
      by_cases h : intModFin N hN (-(N : Int) + s + (j.val : Int)) = i1
      · simp only [if_pos h]
      · simp only [if_neg h]
    · refine Eq.trans ?_ (if_neg hij (t := p1) (e := z0)).symm
      funext j
      dsimp only [p1, z0]
      by_cases h2 : intModFin N hN (-(N : Int) + s + (j.val : Int)) = i2
      · have h1 : intModFin N hN (-(N : Int) + s + (j.val : Int)) ≠ i1 := by
          rw [h2]; exact Ne.symm hij
        simp only [if_pos h2, if_neg h1]
      · simp only [if_neg h2]
  proj_actU i x := funext fun j => by
    dsimp only
    by_cases hj : 0 < j.val
    · rw [dif_pos hj, dif_pos hj]
      have hsucc : -(N : Int) + s + (j.val : Int) =
          (-(N : Int) + s + ((j.val - 1 : Nat) : Int)) + 1 := by omega
      have hiff := intModFin_succ_eq_iff N hN i (-(N : Int) + s + ((j.val - 1 : Nat) : Int))
      rw [← hsucc] at hiff
      by_cases h1 : intModFin N hN (-(N : Int) + s + ((j.val - 1 : Nat) : Int)) = i
      · rw [if_pos (hiff.mpr h1), if_pos h1]
      · have h2 : intModFin N hN (-(N : Int) + s + (j.val : Int)) ≠
            ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩ := fun h => h1 (hiff.mp h)
        rw [if_neg h2, if_neg h1]
    · rw [dif_neg hj, dif_neg hj]
      split <;> rfl

lemma kShiftMod_isKShiftMod (R : CommRingData) (N : Nat) (hN : 0 < N) (m2 : Nat) (s : Int) :
    IsKShiftMod R N hN m2 s (kShiftMod R N hN m2 s) :=
  ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

lemma kShift_modFinSum_eval {R : CommRingData} {N : Nat} {hN : 0 < N} {m2 : Nat} {s : Int}
    (K : GradedSMod R N hN) (hCK : K.Carrier = kShiftCarrier R m2)
    (hZero : ∀ j : Fin m2, (hCK ▸ K.zero) j = R.zero)
    (hAdd : ∀ x y : K.Carrier, ∀ j : Fin m2,
      (hCK ▸ K.add x y) j = R.add ((hCK ▸ x) j) ((hCK ▸ y) j))
    (k : Nat) (f : Fin k → K.Carrier) (j : Fin m2) :
    (hCK ▸ modFinSum K k f) j = rFinSum R k (fun i => (hCK ▸ f i) j) := by
  induction k with
  | zero =>
    exact hZero j
  | succ k ih =>
    dsimp only [modFinSum, rFinSum]
    rw [hAdd, ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

lemma kShift_decomposed {R : CommRingData} {N : Nat} {hN : 0 < N} {m2 : Nat} {s : Int}
    (K : GradedSMod R N hN) (hK : IsKShiftMod R N hN m2 s K) :
    IsGradedDecomposed K := by
  rcases hK with ⟨hCK, hZero, hAdd, _, _, hProj⟩
  rcases K with ⟨CK, zero, add, neg, smul, actU, proj,
    k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13⟩
  dsimp only at hCK hZero hAdd hProj
  subst hCK
  dsimp only at hZero hAdd hProj
  let K' : GradedSMod R N hN :=
    { Carrier := kShiftCarrier R m2,
      zero := zero, add := add, neg := neg, smul := smul, actU := actU, proj := proj,
      add_assoc := k1, zero_add := k2, add_comm := k3, add_left_neg := k4,
      smul_add := k5, smul_one := k6, smul_mul := k7, actU_add := k8, actU_smul := k9,
      proj_add := k10, proj_smul := k11, proj_idem := k12, proj_actU := k13 }
  have hsum := kShift_modFinSum_eval (s := s) K' rfl hZero hAdd
  dsimp only at hsum
  intro x
  change modFinSum K' N (fun i => K'.proj i x) = x
  funext j
  rw [hsum]
  dsimp only [K']
  let i0 := intModFin N hN (-(N : Int) + s + (j.val : Int))
  rw [rFinSum_unique_self R i0 (fun i => proj i x j)
    (fun i hi => by rw [hProj, if_neg (Ne.symm hi)])]
  rw [hProj, if_pos rfl]

/-! ## Section 6: Canonical surjective morphism W2 -> Ks when s = N - m2 -/

lemma mkSurjHom {R : CommRingData} {N m2 : Nat} (hN : 0 < N) (_hm2_pos : 0 < m2) (_hm2_lt : m2 < N)
    (W2 : GradedSMod R N hN)
    (hCW : W2.Carrier = { p : LaurentPoly R × LaurentPoly R // InW2 m2 p })
    (hW2 : IsW2ModWith R N hN m2 W2 hCW)
    (Ks : GradedSMod R N hN)
    (hKs : IsKShiftMod R N hN m2 ((N : Int) - (m2 : Int)) Ks) :
    ∃ pi : GradedSHom W2 Ks,
      (∀ y : Ks.Carrier, ∃ x : W2.Carrier, pi.toFun x = y) ∧
      (∀ x : W2.Carrier, pi.toFun x = Ks.zero ↔ InW m2 (hCW ▸ x).val) := by
  rcases hKs with ⟨hCK, hKZero, hKAdd, hKSmul, hKActU, hKProj⟩
  rcases W2 with ⟨CW, wZero, wAdd, wNeg, wSmul, wActU, wProj,
    w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13⟩
  rcases Ks with ⟨CK, kZero, kAdd, kNeg, kSmul, kActU, kProj,
    k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13⟩
  dsimp only at hCW hW2 hCK hKZero hKAdd hKSmul hKActU hKProj
  subst hCW hCK
  rcases hW2 with ⟨hWZero, hWAdd, hWSmul, hWActU, hWProj⟩
  dsimp only at hWZero hWAdd hWSmul hWActU hWProj hKZero hKAdd hKSmul hKActU hKProj
  let f : { p : LaurentPoly R × LaurentPoly R // InW2 m2 p } → kShiftCarrier R m2 :=
    fun x j => lCoeff x.val.1 (-(m2 : Int) + (j.val : Int))
  have h_zero : f wZero = kZero := by
    funext j
    rw [hKZero]
    dsimp only [f]
    rw [hWZero, lCoeff_lZero]
  have h_add : ∀ x y : { p : LaurentPoly R × LaurentPoly R // InW2 m2 p },
      f (wAdd x y) = kAdd (f x) (f y) := by
    intro x y
    funext j
    rw [hKAdd]
    dsimp only [f]
    rw [hWAdd, lCoeff_lAdd]
  have h_smul : ∀ (c : R.Carrier) (x : { p : LaurentPoly R × LaurentPoly R // InW2 m2 p }),
      f (wSmul c x) = kSmul c (f x) := by
    intro c x
    funext j
    rw [hKSmul]
    dsimp only [f]
    rw [(hWSmul c x _).1]
  have h_actU : ∀ x : { p : LaurentPoly R × LaurentPoly R // InW2 m2 p },
      f (wActU x) = kActU (f x) := by
    intro x
    funext j
    rw [hKActU]
    dsimp only [f]
    rw [hWActU, lCoeff_lShift]
    by_cases hj : 0 < j.val
    · rw [dif_pos hj]
      have hidx : -(m2 : Int) + (j.val : Int) - 1 = -(m2 : Int) + ((j.val - 1 : Nat) : Int) := by
        omega
      rw [hidx]
    · rw [dif_neg hj]
      exact x.property.1 (-(m2 : Int) + (j.val : Int) - 1) (by omega)
  have h_proj : ∀ (i : Fin N) (x : { p : LaurentPoly R × LaurentPoly R // InW2 m2 p }),
      f (wProj i x) = kProj i (f x) := by
    intro i x
    funext j
    rw [hKProj]
    dsimp only [f]
    rw [(hWProj i x _).1]
    have heq : -(N : Int) + ((N : Int) - (m2 : Int)) + (j.val : Int) =
        -(m2 : Int) + (j.val : Int) := by omega
    rw [heq]
  refine ⟨⟨f, h_zero, h_add, h_smul, h_actU, h_proj⟩, ?_, ?_⟩
  · intro y
    let val : Int → R.Carrier := fun n =>
      if h : -(m2 : Int) ≤ n ∧ n < 0 then y ⟨(n + (m2 : Int)).toNat, by omega⟩ else R.zero
    let p1 := lWindow R (-(m2 : Int)) (-1) val
    have hp1 : InW2 m2 (p1, lZero R) := by
      refine ⟨fun n hn => ?_, fun n _ => rfl⟩
      rw [lCoeff_lWindow, if_neg (by omega)]
    refine ⟨⟨(p1, lZero R), hp1⟩, funext fun j => ?_⟩
    dsimp only [f]
    rw [lCoeff_lWindow, if_pos (by omega)]
    dsimp only [val]
    rw [dif_pos (by omega)]
    have hidx : (⟨(-(m2 : Int) + (j.val : Int) + (m2 : Int)).toNat, by omega⟩ : Fin m2) = j :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]
  · intro x
    dsimp only
    constructor
    · intro hx
      change f x = kZero at hx
      refine ⟨fun n hn => ?_, x.property.2⟩
      by_cases hlt : n < -(m2 : Int)
      · exact x.property.1 n hlt
      · have hjlt : (n + (m2 : Int)).toNat < m2 := by omega
        have hfx := congrFun hx ⟨(n + (m2 : Int)).toNat, hjlt⟩
        dsimp only [f] at hfx
        rw [hKZero] at hfx
        have heq : -(m2 : Int) + ((n + (m2 : Int)).toNat : Int) = n := by omega
        rw [heq] at hfx
        exact hfx
    · intro hx
      funext j
      dsimp only [f]
      rw [hKZero]
      exact hx.1 (-(m2 : Int) + (j.val : Int)) (by omega)

/-! ## Section 7: Proof of Pillar 1 -/

lemma prove_pillar1 : Pillar1ExactSurjectionAndKernelW := by
  intro R N m2 hN hm2_pos hm2_lt
  let W2 := w2Mod R N hN m2
  let Ktrue := kShiftMod R N hN m2 ((N : Int) - (m2 : Int))
  have hW2With : IsW2ModWith R N hN m2 W2 rfl := w2Mod_isW2ModWith R N hN m2
  have hKtrue : IsKShiftMod R N hN m2 ((N : Int) - (m2 : Int)) Ktrue :=
    kShiftMod_isKShiftMod R N hN m2 ((N : Int) - (m2 : Int))
  obtain ⟨pi, hsurj, hker⟩ := mkSurjHom hN hm2_pos hm2_lt W2 rfl hW2With Ktrue hKtrue
  refine ⟨W2, Ktrue, pi, rfl, w2Mod_decomposed R N hN m2, kShift_decomposed Ktrue hKtrue,
    hW2With, hKtrue, hsurj, hker, ?_, ?_, ?_⟩
  · intro p hp
    exact ⟨hp.1, fun n hn => hp.2 n (by omega)⟩
  · intro p hp
    exact ⟨fun n hn => hp.1 n (by omega), hp.2⟩
  · intro p
    constructor
    · intro hp
      refine ⟨(p.1, lZero R), (lZero R, lShift (m2 : Int) p.2), ?_, ?_, ?_⟩
      · exact ⟨hp.1, fun _ _ => rfl⟩
      · refine ⟨fun _ _ => rfl, fun n hn => ?_⟩
        rw [lCoeff_lShift]
        exact hp.2 (n - (m2 : Int)) (by omega)
      · apply Prod.ext
        · rw [lShift_lZero, lAdd_lZero_right]
        · rw [lAdd_lZero_left, lShift_lShift]
          have h0 : -(m2 : Int) + (m2 : Int) = 0 := by omega
          rw [h0, lShift_zero]
    · rintro ⟨a, b, ha, hb, rfl⟩
      refine ⟨fun n hn => ?_, fun n hn => ?_⟩
      · rw [lCoeff_lAdd, lCoeff_lShift, ha.1 n hn, hb.1 (n - -(m2 : Int)) (by omega), R.zero_add]
      · rw [lCoeff_lAdd, lCoeff_lShift, ha.2 n (by omega), hb.2 (n - -(m2 : Int)) (by omega),
          R.zero_add]

/-! ## Section 8: Proof of Pillar 2 -/

lemma inv_shift_above_neg_N {R : CommRingData} {N : Nat} {a : Int}
    (ha_gt : -(N : Int) < a)
    {f : LaurentPoly R} (hS : InShiftedS a f) (hG : IsGammaInvariant N f) :
    InShiftedS 0 f := by
  intro n hn
  by_cases hlt : n < a
  · exact hS n hlt
  · apply hG n
    have h1 : n = (n + (N : Int)) + (-1) * (N : Int) := by omega
    have hmod : n % (N : Int) = n + (N : Int) := by
      calc n % (N : Int)
          = ((n + (N : Int)) + (-1) * (N : Int)) % (N : Int) := congrArg (· % (N : Int)) h1
        _ = (n + (N : Int)) % (N : Int) := Int.add_mul_emod_self_right _ _ _
        _ = n + (N : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    omega

lemma inv_shift_zero {R : CommRingData} {N m2 : Nat} (hm2_lt : m2 < N)
    {f : LaurentPoly R} (hS : InShiftedS (-(m2 : Int)) f) (hG : IsGammaInvariant N f) :
    InShiftedS 0 f :=
  inv_shift_above_neg_N (by omega) hS hG

lemma inv_shift_N {R : CommRingData} {N : Nat} {a : Int} (ha_pos : 0 < a)
    {f : LaurentPoly R} (hS : InShiftedS a f) (hG : IsGammaInvariant N f) :
    InShiftedS (N : Int) f := by
  intro n hn
  by_cases hlt : n < a
  · exact hS n hlt
  · apply hG n
    have hmod : n % (N : Int) = n := Int.emod_eq_of_lt (by omega) hn
    omega

lemma prove_pillar2 : Pillar2BiswasParabolicCorrespondence := by
  intro R N m2 hm2_pos hm2_lt
  refine ⟨?_, ?_, ?_⟩
  · intro p
    constructor
    · rintro ⟨hw, hg1, hg2⟩
      exact ⟨hw.1, hg1, inv_shift_zero hm2_lt hw.2 hg2, hg2⟩
    · intro hp
      exact ⟨⟨hp.1, fun n hn => hp.2.2.1 n (by omega)⟩, hp.2.1, hp.2.2.2⟩
  · intro a p ha1 ha2
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hg1, hg2⟩
      have hs1 : InShiftedS (a : Int) (lShift (a : Int) w.1) := fun n hn => by
        rw [lCoeff_lShift]; exact hw.1 (n - (a : Int)) (by omega)
      have hs2 : InShiftedS (-(m2 : Int) + (a : Int)) (lShift (a : Int) w.2) := fun n hn => by
        rw [lCoeff_lShift]; exact hw.2 (n - (a : Int)) (by omega)
      refine ⟨inv_shift_N (by omega) hs1 hg1, hg1,
        inv_shift_above_neg_N (by omega) hs2 hg2, hg2⟩
    · intro hp
      refine ⟨⟨(lShift (-(a : Int)) p.1, lShift (-(a : Int)) p.2), ⟨?_, ?_⟩, ?_⟩,
        hp.2.1, hp.2.2.2⟩
      · intro n hn
        rw [lCoeff_lShift]
        exact hp.1 (n - -(a : Int)) (by omega)
      · intro n hn
        rw [lCoeff_lShift]
        exact hp.2.2.1 (n - -(a : Int)) (by omega)
      · apply Prod.ext <;>
        · dsimp only
          rw [lShift_lShift]
          have h0 : (a : Int) + -(a : Int) = 0 := by omega
          rw [h0, lShift_zero]
  · intro a p ha1 ha2
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hg1, hg2⟩
      have hs1 : InShiftedS (a : Int) (lShift (a : Int) w.1) := fun n hn => by
        rw [lCoeff_lShift]; exact hw.1 (n - (a : Int)) (by omega)
      have hs2 : InShiftedS (-(m2 : Int) + (a : Int)) (lShift (a : Int) w.2) := fun n hn => by
        rw [lCoeff_lShift]; exact hw.2 (n - (a : Int)) (by omega)
      exact ⟨inv_shift_N (by omega) hs1 hg1, hg1, inv_shift_N (by omega) hs2 hg2, hg2⟩
    · intro hp
      refine ⟨⟨(lShift (-(a : Int)) p.1, lShift (-(a : Int)) p.2), ⟨?_, ?_⟩, ?_⟩,
        hp.2.1, hp.2.2.2⟩
      · intro n hn
        rw [lCoeff_lShift]
        exact hp.1 (n - -(a : Int)) (by omega)
      · intro n hn
        rw [lCoeff_lShift]
        exact hp.2.2.1 (n - -(a : Int)) (by omega)
      · apply Prod.ext <;>
        · dsimp only
          rw [lShift_lShift]
          have h0 : (a : Int) + -(a : Int) = 0 := by omega
          rw [h0, lShift_zero]

/-! ## Section 9: Equivariant Homomorphism Obstruction (Pillar 3) -/

lemma actUPow_kShift {R : CommRingData} {N : Nat} {hN : 0 < N} {m2 : Nat}
    (K : GradedSMod R N hN) (hCK : K.Carrier = kShiftCarrier R m2)
    (hActU : ∀ x : K.Carrier, ∀ j : Fin m2,
      (hCK ▸ K.actU x) j =
        if h : 0 < j.val then (hCK ▸ x) ⟨j.val - 1, by omega⟩ else R.zero) :
    ∀ (k : Nat) (x : K.Carrier) (j : Fin m2),
      (hCK ▸ actUPow K k x) j =
        if h : k ≤ j.val then (hCK ▸ x) ⟨j.val - k, by omega⟩ else R.zero := by
  intro k
  induction k with
  | zero =>
    intro x j
    rw [dif_pos (Nat.zero_le _)]
    rfl
  | succ k ih =>
    intro x j
    dsimp only [actUPow]
    rw [hActU]
    by_cases hj : 0 < j.val
    · rw [dif_pos hj, ih x ⟨j.val - 1, by omega⟩]
      by_cases hk : k + 1 ≤ j.val
      · have hk' : k ≤ j.val - 1 := by omega
        rw [dif_pos hk', dif_pos hk]
        have hidx : (⟨(⟨j.val - 1, by omega⟩ : Fin m2).val - k, by omega⟩ : Fin m2) =
            ⟨j.val - (k + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]
      · have hk' : ¬ (k ≤ j.val - 1) := by omega
        rw [dif_neg hk', dif_neg hk]
    · rw [dif_neg hj, dif_neg (by omega)]

lemma w2_neg_coeff {R : CommRingData} {N m2 : Nat} {hN : 0 < N}
    (W2 : GradedSMod R N hN)
    (hCW : W2.Carrier = { p : LaurentPoly R × LaurentPoly R // InW2 m2 p })
    (hW2 : IsW2ModWith R N hN m2 W2 hCW)
    (y : W2.Carrier) (n : Int) :
    lCoeff (hCW ▸ W2.neg y).val.1 n = R.neg (lCoeff (hCW ▸ y).val.1 n) ∧
    lCoeff (hCW ▸ W2.neg y).val.2 n = R.neg (lCoeff (hCW ▸ y).val.2 n) := by
  rcases W2 with ⟨CW, wZero, wAdd, wNeg, wSmul, wActU, wProj,
    w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13⟩
  dsimp only at hCW hW2
  subst hCW
  rcases hW2 with ⟨hWZero, hWAdd, _, _, _⟩
  have hneg := w4 y
  have h0 : (wAdd (wNeg y) y).val = (lZero R, lZero R) := by rw [hneg, hWZero]
  rw [hWAdd] at h0
  have h01 := congrArg (fun p => lCoeff p.1 n) h0
  have h02 := congrArg (fun p => lCoeff p.2 n) h0
  rw [lCoeff_lAdd, lCoeff_lZero] at h01 h02
  constructor
  · exact r_add_cancel_right R (by rw [h01, R.add_left_neg])
  · exact r_add_cancel_right R (by rw [h02, R.add_left_neg])

lemma w2_actUPow_basis_coeff {R : CommRingData} {N m2 : Nat} {hN : 0 < N}
    (W2 : GradedSMod R N hN)
    (hCW : W2.Carrier = { p : LaurentPoly R × LaurentPoly R // InW2 m2 p })
    (hW2 : IsW2ModWith R N hN m2 W2 hCW)
    (b : W2.Carrier) (c1 c2 : Int → R.Carrier)
    (hb : ∀ n : Int, lCoeff (hCW ▸ b).val.1 n = c1 n ∧ lCoeff (hCW ▸ b).val.2 n = c2 n)
    (k : Nat) (n : Int) :
    lCoeff (hCW ▸ actUPow W2 k b).val.1 n = c1 (n - (k : Int)) ∧
    lCoeff (hCW ▸ actUPow W2 k b).val.2 n = c2 (n - (k : Int)) := by
  rcases W2 with ⟨CW, wZero, wAdd, wNeg, wSmul, wActU, wProj,
    w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13⟩
  dsimp only at hCW hW2 hb
  subst hCW
  rcases hW2 with ⟨_, _, _, hWActU, _⟩
  induction k generalizing n with
  | zero =>
    simpa [actUPow] using hb n
  | succ k ih =>
    dsimp only [actUPow]
    rw [hWActU, lCoeff_lShift, lCoeff_lShift]
    have ih1 := (ih (n - 1)).1
    have ih2 := (ih (n - 1)).2
    have hsub : n - 1 - (k : Int) = n - ((k + 1 : Nat) : Int) := by omega
    rw [hsub] at ih1 ih2
    exact ⟨ih1, ih2⟩

lemma w2_span_induction {R : CommRingData} {N m2 : Nat} {hN : 0 < N}
    (W2 : GradedSMod R N hN)
    (hCW : W2.Carrier = { p : LaurentPoly R × LaurentPoly R // InW2 m2 p })
    (hW2 : IsW2ModWith R N hN m2 W2 hCW)
    (Ks : GradedSMod R N hN)
    (phi : GradedSHom W2 Ks)
    (P : Ks.Carrier → Prop)
    (hP_zero : P Ks.zero)
    (hP_add : ∀ a b : Ks.Carrier, P a → P b → P (Ks.add a b))
    (hP_smul : ∀ (c : R.Carrier) (a : Ks.Carrier), P a → P (Ks.smul c a))
    (e1 e2 : W2.Carrier)
    (he1 : ∀ n : Int,
      lCoeff (hCW ▸ e1).val.1 n = (if n = -(m2 : Int) then R.one else R.zero) ∧
      lCoeff (hCW ▸ e1).val.2 n = R.zero)
    (he2 : ∀ n : Int,
      lCoeff (hCW ▸ e2).val.1 n = R.zero ∧
      lCoeff (hCW ▸ e2).val.2 n = (if n = -(m2 : Int) then R.one else R.zero))
    (hPe1 : ∀ k : Nat, P (phi.toFun (actUPow W2 k e1)))
    (hPe2 : ∀ k : Nat, P (phi.toFun (actUPow W2 k e2)))
    (x : W2.Carrier) : P (phi.toFun x) := by
  have hneg := w2_neg_coeff W2 hCW hW2
  have hpow1 := w2_actUPow_basis_coeff W2 hCW hW2 e1 _ _ he1
  have hpow2 := w2_actUPow_basis_coeff W2 hCW hW2 e2 _ _ he2
  rcases W2 with ⟨CW, wZero, wAdd, wNeg, wSmul, wActU, wProj,
    w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13⟩
  dsimp only at hCW hW2 hneg he1 he2 hpow1 hpow2
  subst hCW
  rcases hW2 with ⟨hWZero, hWAdd, hWSmul, hWActU, _⟩
  let W2' : GradedSMod R N hN :=
    { Carrier := { p : LaurentPoly R × LaurentPoly R // InW2 m2 p },
      zero := wZero, add := wAdd, neg := wNeg, smul := wSmul, actU := wActU, proj := wProj,
      add_assoc := w1, zero_add := w2, add_comm := w3, add_left_neg := w4,
      smul_add := w5, smul_one := w6, smul_mul := w7, actU_add := w8, actU_smul := w9,
      proj_add := w10, proj_smul := w11, proj_idem := w12, proj_actU := w13 }
  change P (phi.toFun x)
  have hstep : ∀ (B : Nat) (y : W2'.Carrier),
      (∀ n : Int, -(m2 : Int) + (B : Int) ≤ n →
        lCoeff y.val.1 n = R.zero ∧ lCoeff y.val.2 n = R.zero) →
      P (phi.toFun y) := by
    intro B
    induction B with
    | zero =>
      intro y hy
      have hy0 : y = W2'.zero := by
        apply Subtype.ext; apply Prod.ext <;> apply laurent_ext <;> intro n
        · rw [hWZero, lCoeff_lZero]
          by_cases hn : n < -(m2 : Int)
          · exact y.property.1 n hn
          · exact (hy n (by omega)).1
        · rw [hWZero, lCoeff_lZero]
          by_cases hn : n < -(m2 : Int)
          · exact y.property.2 n hn
          · exact (hy n (by omega)).2
      rw [hy0, phi.map_zero]
      exact hP_zero
    | succ B ih =>
      intro y hy
      let c1 := lCoeff y.val.1 (-(m2 : Int) + (B : Int))
      let c2 := lCoeff y.val.2 (-(m2 : Int) + (B : Int))
      let t1 := wSmul c1 (actUPow W2' B e1)
      let t2 := wSmul c2 (actUPow W2' B e2)
      let t := wAdd t1 t2
      let rem := wAdd y (wNeg t)
      have hrem_spec : ∀ n : Int, -(m2 : Int) + ((B + 1 : Nat) : Int) ≤ n →
          lCoeff rem.val.1 n = R.zero ∧ lCoeff rem.val.2 n = R.zero := by
        intro n hn
        dsimp only [rem]
        rw [hWAdd, lCoeff_lAdd, lCoeff_lAdd, (hneg t n).1, (hneg t n).2]
        have ht1 : lCoeff t1.val.1 n = R.zero ∧ lCoeff t1.val.2 n = R.zero := by
          dsimp only [t1]
          rw [(hWSmul c1 _ n).1, (hWSmul c1 _ n).2, (hpow1 B n).1, (hpow1 B n).2]
          rw [if_neg (by omega), r_mul_zero]
          exact ⟨rfl, rfl⟩
        have ht2 : lCoeff t2.val.1 n = R.zero ∧ lCoeff t2.val.2 n = R.zero := by
          dsimp only [t2]
          rw [(hWSmul c2 _ n).1, (hWSmul c2 _ n).2, (hpow2 B n).1, (hpow2 B n).2]
          rw [if_neg (by omega), r_mul_zero]
          exact ⟨rfl, rfl⟩
        have ht : lCoeff t.val.1 n = R.zero ∧ lCoeff t.val.2 n = R.zero := by
          dsimp only [t]
          rw [hWAdd, lCoeff_lAdd, lCoeff_lAdd, ht1.1, ht1.2, ht2.1, ht2.2, R.zero_add]
          exact ⟨rfl, rfl⟩
        rw [ht.1, ht.2, (hy n (by omega)).1, (hy n (by omega)).2, r_neg_zero, R.zero_add]
        exact ⟨rfl, rfl⟩
      have hrem_spec' : ∀ n : Int, -(m2 : Int) + (B : Int) ≤ n →
          lCoeff rem.val.1 n = R.zero ∧ lCoeff rem.val.2 n = R.zero := by
        intro n hn
        by_cases heq : n = -(m2 : Int) + (B : Int)
        · subst heq
          dsimp only [rem]
          rw [hWAdd, lCoeff_lAdd, lCoeff_lAdd, (hneg t _).1, (hneg t _).2]
          have ht1 : lCoeff t1.val.1 (-(m2 : Int) + (B : Int)) = c1 ∧
              lCoeff t1.val.2 (-(m2 : Int) + (B : Int)) = R.zero := by
            dsimp only [t1]
            rw [(hWSmul c1 _ _).1, (hWSmul c1 _ _).2, (hpow1 B _).1, (hpow1 B _).2]
            rw [if_pos (by omega), r_mul_one, r_mul_zero]
            exact ⟨rfl, rfl⟩
          have ht2 : lCoeff t2.val.1 (-(m2 : Int) + (B : Int)) = R.zero ∧
              lCoeff t2.val.2 (-(m2 : Int) + (B : Int)) = c2 := by
            dsimp only [t2]
            rw [(hWSmul c2 _ _).1, (hWSmul c2 _ _).2, (hpow2 B _).1, (hpow2 B _).2]
            rw [if_pos (by omega), r_mul_one, r_mul_zero]
            exact ⟨rfl, rfl⟩
          have ht : lCoeff t.val.1 (-(m2 : Int) + (B : Int)) = c1 ∧
              lCoeff t.val.2 (-(m2 : Int) + (B : Int)) = c2 := by
            dsimp only [t]
            rw [hWAdd, lCoeff_lAdd, lCoeff_lAdd, ht1.1, ht1.2, ht2.1, ht2.2,
              r_add_zero, R.zero_add]
            exact ⟨rfl, rfl⟩
          rw [ht.1, ht.2]
          exact ⟨r_add_right_neg R c1, r_add_right_neg R c2⟩
        · exact hrem_spec n (by omega)
      have hy_eq : y = wAdd rem t := by
        dsimp only [rem]
        rw [w1, w4, w3, w2]
      rw [hy_eq, phi.map_add]
      apply hP_add
      · exact ih rem hrem_spec'
      · dsimp only [t, t1, t2]
        rw [phi.map_add, phi.map_smul, phi.map_smul]
        exact hP_add _ _ (hP_smul _ _ (hPe1 B)) (hP_smul _ _ (hPe2 B))
  rcases x with ⟨⟨f1, f2⟩, hx⟩
  obtain ⟨a1, ha1⟩ := Quotient.exists_rep f1
  obtain ⟨a2, ha2⟩ := Quotient.exists_rep f2
  let hi : Int := if a1.hi ≤ a2.hi then a2.hi else a1.hi
  let B : Nat := (hi + (m2 : Int) + 1).toNat
  apply hstep B ⟨(f1, f2), hx⟩
  intro n hn
  have hn1 : a1.hi < n := by
    have : a1.hi ≤ hi := by dsimp only [hi]; split <;> omega
    omega
  have hn2 : a2.hi < n := by
    have : a2.hi ≤ hi := by dsimp only [hi]; split <;> omega
    omega
  dsimp only
  rw [← ha1, ← ha2]
  exact ⟨a1.zero_above n hn1, a2.zero_above n hn2⟩

lemma w2_proj_single {R : CommRingData} {N m2 : Nat} {hN : 0 < N}
    (W2 : GradedSMod R N hN)
    (hCW : W2.Carrier = { p : LaurentPoly R × LaurentPoly R // InW2 m2 p })
    (hW2 : IsW2ModWith R N hN m2 W2 hCW)
    (e : W2.Carrier) (c1 c2 : Int → R.Carrier)
    (he : ∀ n : Int, lCoeff (hCW ▸ e).val.1 n = c1 n ∧ lCoeff (hCW ▸ e).val.2 n = c2 n)
    (hc1 : ∀ n : Int, n ≠ -(m2 : Int) → c1 n = R.zero)
    (hc2 : ∀ n : Int, n ≠ -(m2 : Int) → c2 n = R.zero) :
    W2.proj (intModFin N hN (-(m2 : Int))) e = e := by
  rcases W2 with ⟨CW, wZero, wAdd, wNeg, wSmul, wActU, wProj,
    w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13⟩
  dsimp only at hCW hW2 he
  subst hCW
  dsimp only at hW2 he
  apply Subtype.ext; apply Prod.ext <;> apply laurent_ext <;> intro n
  · rw [(hW2.2.2.2.2 _ e n).1, (he n).1]
    by_cases hn : n = -(m2 : Int)
    · subst hn; rw [if_pos rfl]
    · rw [hc1 n hn]; split <;> rfl
  · rw [(hW2.2.2.2.2 _ e n).2, (he n).2]
    by_cases hn : n = -(m2 : Int)
    · subst hn; rw [if_pos rfl]
    · rw [hc2 n hn]; split <;> rfl

lemma hom_actUPow {R : CommRingData} {N : Nat} {hN : 0 < N}
    {M1 M2 : GradedSMod R N hN} (phi : GradedSHom M1 M2) (k : Nat) (x : M1.Carrier) :
    phi.toFun (actUPow M1 k x) = actUPow M2 k (phi.toFun x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [actUPow]
    rw [phi.map_actU, ih]

lemma hom_non_surj_or_zero {R : CommRingData} {N m2 : Nat} (hN : 0 < N)
    (hm2_pos : 0 < m2) (hm2_lt : m2 < N)
    (W2 : GradedSMod R N hN)
    (hCW : W2.Carrier = { p : LaurentPoly R × LaurentPoly R // InW2 m2 p })
    (hW2 : IsW2ModWith R N hN m2 W2 hCW)
    (s : Nat) (hs_lt : s < N) (hs_ne : s ≠ N - m2)
    (Ks : GradedSMod R N hN)
    (hKs : IsKShiftMod R N hN m2 (s : Int) Ks)
    (phi : GradedSHom W2 Ks) :
    ¬ (∀ y : Ks.Carrier, ∃ x : W2.Carrier, phi.toFun x = y) := by
  intro hsurj
  rcases hKs with ⟨hCK, hKZero, hKAdd, hKSmul, hKActU, hKProj⟩
  rcases W2 with ⟨CW, wZero, wAdd, wNeg, wSmul, wActU, wProj,
    w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13⟩
  rcases Ks with ⟨CK, kZero, kAdd, kNeg, kSmul, kActU, kProj,
    k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13⟩
  dsimp only at hCW hW2 hCK hKZero hKAdd hKSmul hKActU hKProj
  subst hCW hCK
  dsimp only at hW2 hKZero hKAdd hKSmul hKActU hKProj
  let W2' : GradedSMod R N hN :=
    { Carrier := { p : LaurentPoly R × LaurentPoly R // InW2 m2 p },
      zero := wZero, add := wAdd, neg := wNeg, smul := wSmul, actU := wActU, proj := wProj,
      add_assoc := w1, zero_add := w2, add_comm := w3, add_left_neg := w4,
      smul_add := w5, smul_one := w6, smul_mul := w7, actU_add := w8, actU_smul := w9,
      proj_add := w10, proj_smul := w11, proj_idem := w12, proj_actU := w13 }
  let Ks' : GradedSMod R N hN :=
    { Carrier := kShiftCarrier R m2,
      zero := kZero, add := kAdd, neg := kNeg, smul := kSmul, actU := kActU, proj := kProj,
      add_assoc := k1, zero_add := k2, add_comm := k3, add_left_neg := k4,
      smul_add := k5, smul_one := k6, smul_mul := k7, actU_add := k8, actU_smul := k9,
      proj_add := k10, proj_smul := k11, proj_idem := k12, proj_actU := k13 }
  have hactU_pow := actUPow_kShift Ks' rfl hKActU
  dsimp only at hactU_pow
  have he1_in : InW2 m2 (lSingle R (-(m2 : Int)) R.one, lZero R) :=
    ⟨fun n hn => by rw [lCoeff_lSingle, if_neg (by omega)], fun _ _ => rfl⟩
  have he2_in : InW2 m2 (lZero R, lSingle R (-(m2 : Int)) R.one) :=
    ⟨fun _ _ => rfl, fun n hn => by rw [lCoeff_lSingle, if_neg (by omega)]⟩
  let e1 : W2'.Carrier := ⟨(lSingle R (-(m2 : Int)) R.one, lZero R), he1_in⟩
  let e2 : W2'.Carrier := ⟨(lZero R, lSingle R (-(m2 : Int)) R.one), he2_in⟩
  have he1_coeff : ∀ n : Int,
      lCoeff e1.val.1 n = (if n = -(m2 : Int) then R.one else R.zero) ∧
      lCoeff e1.val.2 n = R.zero := fun _ => ⟨rfl, rfl⟩
  have he2_coeff : ∀ n : Int,
      lCoeff e2.val.1 n = R.zero ∧
      lCoeff e2.val.2 n = (if n = -(m2 : Int) then R.one else R.zero) := fun _ => ⟨rfl, rfl⟩
  let i0 := intModFin N hN (-(m2 : Int))
  have hw2_proj_e1 : W2'.proj i0 e1 = e1 :=
    w2_proj_single W2' rfl hW2 e1 _ _ he1_coeff (fun _ hn => if_neg hn) (fun _ _ => rfl)
  have hw2_proj_e2 : W2'.proj i0 e2 = e2 :=
    w2_proj_single W2' rfl hW2 e2 _ _ he2_coeff (fun _ _ => rfl) (fun _ hn => if_neg hn)
  have hmod_ne : intModFin N hN (-(N : Int) + (s : Int) + ((0 : Nat) : Int)) ≠ i0 := by
    intro heq
    change intModFin N hN (-(N : Int) + (s : Int) + 0) = i0 at heq
    rw [Int.add_zero] at heq
    have hiff := (intModFin_eq_zero_of_neg_lt N hN s m2 hs_lt hm2_lt).mp heq
    rcases hiff with h | ⟨h1, _⟩
    · exact hs_ne h
    · omega
  have he1_at0 : phi.toFun e1 ⟨0, hm2_pos⟩ = R.zero := by
    have hp := congrArg phi.toFun hw2_proj_e1
    change phi.toFun (W2'.proj i0 e1) = phi.toFun e1 at hp
    rw [phi.map_proj] at hp
    change kProj i0 (phi.toFun e1) = phi.toFun e1 at hp
    have hp0 := congrFun hp ⟨0, hm2_pos⟩
    rw [hKProj, if_neg hmod_ne] at hp0
    exact hp0.symm
  have he2_at0 : phi.toFun e2 ⟨0, hm2_pos⟩ = R.zero := by
    have hp := congrArg phi.toFun hw2_proj_e2
    change phi.toFun (W2'.proj i0 e2) = phi.toFun e2 at hp
    rw [phi.map_proj] at hp
    change kProj i0 (phi.toFun e2) = phi.toFun e2 at hp
    have hp0 := congrFun hp ⟨0, hm2_pos⟩
    rw [hKProj, if_neg hmod_ne] at hp0
    exact hp0.symm
  have hphi_actU : ∀ y : W2'.Carrier, phi.toFun (W2'.actU y) = Ks'.actU (phi.toFun y) :=
    phi.map_actU
  have hzero_at0 : ∀ x : W2'.Carrier, phi.toFun x ⟨0, hm2_pos⟩ = R.zero := by
    apply w2_span_induction W2' rfl hW2 Ks' phi (fun z => z ⟨0, hm2_pos⟩ = R.zero)
    · dsimp only [Ks']; exact hKZero ⟨0, hm2_pos⟩
    · intro a b ha hb
      dsimp only [Ks'] at ha hb ⊢
      rw [hKAdd, ha, hb, R.zero_add]
    · intro c a ha
      dsimp only [Ks'] at ha ⊢
      rw [hKSmul, ha]
      exact r_mul_zero R c
    · exact he1_coeff
    · exact he2_coeff
    · intro k
      cases k with
      | zero => exact he1_at0
      | succ k =>
        have hact : phi.toFun (actUPow W2' (k + 1) e1) = actUPow Ks' (k + 1) (phi.toFun e1) :=
          hom_actUPow (M1 := W2') (M2 := Ks') phi (k + 1) e1
        rw [hact, hactU_pow, dif_neg (Nat.not_succ_le_zero k)]
    · intro k
      cases k with
      | zero => exact he2_at0
      | succ k =>
        have hact : phi.toFun (actUPow W2' (k + 1) e2) = actUPow Ks' (k + 1) (phi.toFun e2) :=
          hom_actUPow (M1 := W2') (M2 := Ks') phi (k + 1) e2
        rw [hact, hactU_pow, dif_neg (Nat.not_succ_le_zero k)]
  let y0 : kShiftCarrier R m2 := fun j : Fin m2 => if j.val = 0 then R.one else R.zero
  obtain ⟨x, hx⟩ := hsurj y0
  have hx0 := hzero_at0 x
  rw [hx] at hx0
  exact R.one_ne_zero hx0

lemma kShift_smul_zero {R : CommRingData} {N : Nat} {hN : 0 < N} {m2 : Nat}
    (K : GradedSMod R N hN) (hCK : K.Carrier = kShiftCarrier R m2)
    (hZero : ∀ j : Fin m2, (hCK ▸ K.zero) j = R.zero)
    (hSmul : ∀ (c : R.Carrier) (x : K.Carrier) (j : Fin m2),
      (hCK ▸ K.smul c x) j = R.mul c ((hCK ▸ x) j))
    (c : R.Carrier) : K.smul c K.zero = K.zero := by
  rcases K with ⟨CK, kZero, kAdd, kNeg, kSmul, kActU, kProj,
    k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13⟩
  dsimp only at hCK hZero hSmul
  subst hCK
  dsimp only at hZero hSmul
  change kSmul c kZero = kZero
  funext j
  rw [hSmul c kZero j, hZero j]
  exact r_mul_zero R c

lemma kShift_actU_zero {R : CommRingData} {N : Nat} {hN : 0 < N} {m2 : Nat}
    (K : GradedSMod R N hN) (hCK : K.Carrier = kShiftCarrier R m2)
    (hZero : ∀ j : Fin m2, (hCK ▸ K.zero) j = R.zero)
    (hActU : ∀ (x : K.Carrier) (j : Fin m2),
      (hCK ▸ K.actU x) j = if h : 0 < j.val then (hCK ▸ x) ⟨j.val - 1, by omega⟩ else R.zero) :
    K.actU K.zero = K.zero := by
  rcases K with ⟨CK, kZero, kAdd, kNeg, kSmul, kActU, kProj,
    k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13⟩
  dsimp only at hCK hZero hActU
  subst hCK
  dsimp only at hZero hActU
  change kActU kZero = kZero
  funext j
  rw [hActU kZero j, hZero j]
  split
  · exact hZero _
  · rfl

lemma hom_identically_zero_k1 {R : CommRingData} {N m2 : Nat} (hN : 0 < N)
    (hm2_pos : 0 < m2) (hm2_lt : m2 < N) (hle : 2 * m2 ≤ N)
    (W2 : GradedSMod R N hN)
    (hCW : W2.Carrier = { p : LaurentPoly R × LaurentPoly R // InW2 m2 p })
    (hW2 : IsW2ModWith R N hN m2 W2 hCW)
    (K1 : GradedSMod R N hN)
    (hK1 : IsKShiftMod R N hN m2 0 K1)
    (phi : GradedSHom W2 K1) (x : W2.Carrier) :
    phi.toFun x = K1.zero := by
  rcases hK1 with ⟨hCK, hKZero, hKAdd, hKSmul, hKActU, hKProj⟩
  rcases W2 with ⟨CW, wZero, wAdd, wNeg, wSmul, wActU, wProj,
    w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13⟩
  rcases K1 with ⟨CK, kZero, kAdd, kNeg, kSmul, kActU, kProj,
    k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13⟩
  dsimp only at hCW hW2 hCK hKZero hKAdd hKSmul hKActU hKProj
  subst hCW hCK
  dsimp only at hW2 hKZero hKAdd hKSmul hKActU hKProj
  let W2' : GradedSMod R N hN :=
    { Carrier := { p : LaurentPoly R × LaurentPoly R // InW2 m2 p },
      zero := wZero, add := wAdd, neg := wNeg, smul := wSmul, actU := wActU, proj := wProj,
      add_assoc := w1, zero_add := w2, add_comm := w3, add_left_neg := w4,
      smul_add := w5, smul_one := w6, smul_mul := w7, actU_add := w8, actU_smul := w9,
      proj_add := w10, proj_smul := w11, proj_idem := w12, proj_actU := w13 }
  let K1' : GradedSMod R N hN :=
    { Carrier := kShiftCarrier R m2,
      zero := kZero, add := kAdd, neg := kNeg, smul := kSmul, actU := kActU, proj := kProj,
      add_assoc := k1, zero_add := k2, add_comm := k3, add_left_neg := k4,
      smul_add := k5, smul_one := k6, smul_mul := k7, actU_add := k8, actU_smul := k9,
      proj_add := k10, proj_smul := k11, proj_idem := k12, proj_actU := k13 }
  change phi.toFun x = K1'.zero
  have he1_in : InW2 m2 (lSingle R (-(m2 : Int)) R.one, lZero R) :=
    ⟨fun n hn => by rw [lCoeff_lSingle, if_neg (by omega)], fun _ _ => rfl⟩
  have he2_in : InW2 m2 (lZero R, lSingle R (-(m2 : Int)) R.one) :=
    ⟨fun _ _ => rfl, fun n hn => by rw [lCoeff_lSingle, if_neg (by omega)]⟩
  let e1 : W2'.Carrier := ⟨(lSingle R (-(m2 : Int)) R.one, lZero R), he1_in⟩
  let e2 : W2'.Carrier := ⟨(lZero R, lSingle R (-(m2 : Int)) R.one), he2_in⟩
  have he1_coeff : ∀ n : Int,
      lCoeff e1.val.1 n = (if n = -(m2 : Int) then R.one else R.zero) ∧
      lCoeff e1.val.2 n = R.zero := fun _ => ⟨rfl, rfl⟩
  have he2_coeff : ∀ n : Int,
      lCoeff e2.val.1 n = R.zero ∧
      lCoeff e2.val.2 n = (if n = -(m2 : Int) then R.one else R.zero) := fun _ => ⟨rfl, rfl⟩
  let i0 := intModFin N hN (-(m2 : Int))
  have hw2_proj_e1 : W2'.proj i0 e1 = e1 :=
    w2_proj_single W2' rfl hW2 e1 _ _ he1_coeff (fun _ hn => if_neg hn) (fun _ _ => rfl)
  have hw2_proj_e2 : W2'.proj i0 e2 = e2 :=
    w2_proj_single W2' rfl hW2 e2 _ _ he2_coeff (fun _ _ => rfl) (fun _ hn => if_neg hn)
  have hmod_ne : ∀ j : Fin m2, intModFin N hN (-(N : Int) + 0 + (j.val : Int)) ≠ i0 := by
    intro j heq
    rw [Int.add_zero] at heq
    have hiff := (intModFin_eq_zero_of_neg_lt N hN j.val m2 (by omega) hm2_lt).mp heq
    rcases hiff with h | ⟨h1, _⟩
    · have hjlt : j.val < m2 := j.isLt
      omega
    · omega
  have he1_zero : phi.toFun e1 = K1'.zero := by
    have hp := congrArg phi.toFun hw2_proj_e1
    change phi.toFun (W2'.proj i0 e1) = phi.toFun e1 at hp
    rw [phi.map_proj] at hp
    change kProj i0 (phi.toFun e1) = phi.toFun e1 at hp
    change phi.toFun e1 = kZero
    funext j
    have hpj := congrFun hp j
    rw [hKProj, if_neg (hmod_ne j)] at hpj
    rw [hKZero]
    exact hpj.symm
  have he2_zero : phi.toFun e2 = K1'.zero := by
    have hp := congrArg phi.toFun hw2_proj_e2
    change phi.toFun (W2'.proj i0 e2) = phi.toFun e2 at hp
    rw [phi.map_proj] at hp
    change kProj i0 (phi.toFun e2) = phi.toFun e2 at hp
    change phi.toFun e2 = kZero
    funext j
    have hpj := congrFun hp j
    rw [hKProj, if_neg (hmod_ne j)] at hpj
    rw [hKZero]
    exact hpj.symm
  have hk1_actU_zero : K1'.actU K1'.zero = K1'.zero :=
    kShift_actU_zero K1' rfl hKZero hKActU
  have hk1_add_zero : K1'.add K1'.zero K1'.zero = K1'.zero := K1'.zero_add K1'.zero
  have hk1_smul_zero : ∀ c : R.Carrier, K1'.smul c K1'.zero = K1'.zero :=
    kShift_smul_zero K1' rfl hKZero hKSmul
  have hphi_actU : ∀ y : W2'.Carrier, phi.toFun (W2'.actU y) = K1'.actU (phi.toFun y) :=
    phi.map_actU
  apply w2_span_induction W2' rfl hW2 K1' phi (fun z => z = K1'.zero)
  · rfl
  · intro a b ha hb; rw [ha, hb, hk1_add_zero]
  · intro c a ha; rw [ha, hk1_smul_zero]
  · exact he1_coeff
  · exact he2_coeff
  · intro k
    induction k with
    | zero => exact he1_zero
    | succ k ih =>
      dsimp only [actUPow]
      rw [hphi_actU, ih, hk1_actU_zero]
  · intro k
    induction k with
    | zero => exact he2_zero
    | succ k ih =>
      dsimp only [actUPow]
      rw [hphi_actU, ih, hk1_actU_zero]

lemma prove_pillar3 : Pillar3EquivariantObstructionToK1 := by
  intro R N m2 hN hm2_pos hm2_lt W2 hCW hW2
  refine ⟨?_, ?_, ?_⟩
  · intro s Ks hs_lt hKs
    constructor
    · rintro ⟨phi, hsurj⟩
      by_cases hne : s = N - m2
      · exact hne
      · exact False.elim
          (hom_non_surj_or_zero hN hm2_pos hm2_lt W2 hCW hW2 s hs_lt hne Ks hKs phi hsurj)
    · intro hs_eq
      subst hs_eq
      have hcast : ((N - m2 : Nat) : Int) = (N : Int) - (m2 : Int) := by omega
      rw [hcast] at hKs
      obtain ⟨pi, hsurj, _⟩ := mkSurjHom hN hm2_pos hm2_lt W2 hCW hW2 Ks hKs
      exact ⟨pi, hsurj⟩
  · intro K1 hK1 phi
    have h0_ne : (0 : Nat) ≠ N - m2 := by omega
    exact hom_non_surj_or_zero hN hm2_pos hm2_lt W2 hCW hW2 0 hN h0_ne K1 hK1 phi
  · intro hle K1 hK1 phi x
    exact hom_identically_zero_k1 hN hm2_pos hm2_lt hle W2 hCW hW2 K1 hK1 phi x

/-! ## Section 10: Proof of Pillar 4 -/

lemma prove_pillar4 : Pillar4QuotientLengthSupportAndDeterminant := by
  intro R N m2 hN hm2_pos hm2_lt Ktrue hKtrue
  rcases hKtrue with ⟨hCK, hKZero, hKAdd, hKSmul, hKActU, _⟩
  rcases Ktrue with ⟨CK, kZero, kAdd, kNeg, kSmul, kActU, kProj,
    k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13⟩
  dsimp only at hCK hKZero hKAdd hKSmul hKActU
  subst hCK
  dsimp only at hKZero hKAdd hKSmul hKActU
  let Ktrue' : GradedSMod R N hN :=
    { Carrier := kShiftCarrier R m2,
      zero := kZero, add := kAdd, neg := kNeg, smul := kSmul, actU := kActU, proj := kProj,
      add_assoc := k1, zero_add := k2, add_comm := k3, add_left_neg := k4,
      smul_add := k5, smul_one := k6, smul_mul := k7, actU_add := k8, actU_smul := k9,
      proj_add := k10, proj_smul := k11, proj_idem := k12, proj_actU := k13 }
  have hactU_pow := actUPow_kShift Ktrue' rfl hKActU
  dsimp only at hactU_pow
  have hsum_eval := kShift_modFinSum_eval (s := 0) Ktrue' rfl hKZero hKAdd
  dsimp only at hsum_eval
  refine ⟨?_, ?_, ?_, ?_⟩
  · let basis : Fin m2 → kShiftCarrier R m2 :=
      fun j i => if i = j then R.one else R.zero
    let coord : kShiftCarrier R m2 → Fin m2 → R.Carrier := fun x j => x j
    refine ⟨basis, coord, ?_, ?_⟩
    · intro x
      change modFinSum Ktrue' m2 (fun j => Ktrue'.smul (coord x j) (basis j)) = x
      funext i
      rw [hsum_eval]
      dsimp only [Ktrue']
      rw [rFinSum_unique_self R i
        (fun j => kSmul (coord x j) (basis j) i)
        (fun j hj => by
          rw [hKSmul]
          dsimp only [basis]
          rw [if_neg (Ne.symm hj), r_mul_zero])]
      rw [hKSmul]
      dsimp only [basis, coord]
      rw [if_pos rfl, r_mul_one]
    · intro c j
      change coord (modFinSum Ktrue' m2 (fun i => Ktrue'.smul (c i) (basis i))) j = c j
      dsimp only [coord]
      rw [hsum_eval]
      dsimp only [Ktrue']
      rw [rFinSum_unique_self R j
        (fun i => kSmul (c i) (basis i) j)
        (fun i hi => by
          rw [hKSmul]
          dsimp only [basis]
          rw [if_neg (Ne.symm hi), r_mul_zero])]
      rw [hKSmul]
      dsimp only [basis]
      rw [if_pos rfl, r_mul_one]
  · intro x
    change actUPow Ktrue' m2 x = Ktrue'.zero
    funext j
    rw [hactU_pow, dif_neg (by omega)]
    dsimp only [Ktrue']
    rw [hKZero]
  · let x0 : kShiftCarrier R m2 :=
      fun j : Fin m2 => if j.val = 0 then R.one else R.zero
    refine ⟨x0, ?_⟩
    intro heq
    change actUPow Ktrue' (m2 - 1) x0 = Ktrue'.zero at heq
    have h0 := congrFun heq ⟨m2 - 1, by omega⟩
    rw [hactU_pow, dif_pos (Nat.le_refl _)] at h0
    dsimp only [Ktrue', x0] at h0
    rw [hKZero] at h0
    have hsub : (m2 - 1) - (m2 - 1) = 0 := by omega
    rw [if_pos hsub] at h0
    exact R.one_ne_zero h0
  · intro f1 f2
    constructor
    · intro hf
      refine ⟨lShift (-(m2 : Int)) f1, f2, ⟨?_, hf.2⟩, ?_, rfl⟩
      · intro n hn
        rw [lCoeff_lShift]
        exact hf.1 (n - -(m2 : Int)) (by omega)
      · rw [lShift_lShift]
        have h0 : (m2 : Int) + -(m2 : Int) = 0 := by omega
        rw [h0, lShift_zero]
    · rintro ⟨g1, g2, hg, rfl, rfl⟩
      refine ⟨fun n hn => ?_, hg.2⟩
      rw [lCoeff_lShift]
      exact hg.1 (n - (m2 : Int)) (by omega)

end OMA.P_mo_268164

theorem OMA.solution : type_of% @OMA.S_mo_268164.main :=
  ⟨OMA.P_mo_268164.prove_pillar1,
   OMA.P_mo_268164.prove_pillar2,
   OMA.P_mo_268164.prove_pillar3,
   OMA.P_mo_268164.prove_pillar4⟩
