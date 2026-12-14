import OMAStatements.S_mo_108790

open OMA.S_mo_108790

namespace OMA.P_mo_108790

-- Section 1: Basic algebraic lemmas for CRing, KAlg, KMod

lemma cring_add_zero (K : CRing) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

lemma cring_neg_add (K : CRing) (a : K.Carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg_cancel]

lemma cring_right_distrib (K : CRing) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

lemma cring_mul_one (K : CRing) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

lemma cring_mul_zero (K : CRing) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h2 := congrArg (fun z => K.add z (K.neg (K.mul a K.zero))) h
  rw [K.add_assoc, K.add_neg_cancel, cring_add_zero] at h2
  exact h2

lemma cring_zero_mul (K : CRing) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, cring_mul_zero]

lemma kalg_add_zero (K : CRing) (A : KAlg K) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

lemma kalg_neg_add (K : CRing) (A : KAlg K) (a : A.Carrier) : A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg_cancel]

lemma kalg_mul_zero (K : CRing) (A : KAlg K) (a : A.Carrier) : A.mul a A.zero = A.zero := by
  have h : A.add (A.mul a A.zero) (A.mul a A.zero) = A.mul a A.zero := by
    rw [← A.left_distrib, A.zero_add]
  have h2 := congrArg (fun z => A.add z (A.neg (A.mul a A.zero))) h
  rw [A.add_assoc, A.add_neg_cancel, kalg_add_zero] at h2
  exact h2

lemma kalg_zero_mul (K : CRing) (A : KAlg K) (a : A.Carrier) : A.mul A.zero a = A.zero := by
  have h : A.add (A.mul A.zero a) (A.mul A.zero a) = A.mul A.zero a := by
    rw [← A.right_distrib, A.zero_add]
  have h2 := congrArg (fun z => A.add z (A.neg (A.mul A.zero a))) h
  rw [A.add_assoc, A.add_neg_cancel, kalg_add_zero] at h2
  exact h2

lemma kmod_add_zero (K : CRing) (V : KMod K) (x : V.Carrier) : V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

lemma kmod_neg_add (K : CRing) (V : KMod K) (x : V.Carrier) : V.add (V.neg x) x = V.zero := by
  rw [V.add_comm, V.add_neg_cancel]

lemma kmod_add_cancel_right (K : CRing) (V : KMod K) {x y z : V.Carrier}
    (h : V.add x z = V.add y z) : x = y := by
  have h1 := congrArg (fun w => V.add w (V.neg z)) h
  rw [V.add_assoc, V.add_assoc, V.add_neg_cancel, kmod_add_zero, kmod_add_zero] at h1
  exact h1

lemma kmod_neg_unique (K : CRing) (V : KMod K) {x y : V.Carrier}
    (h : V.add x y = V.zero) : y = V.neg x := by
  have h1 := congrArg (fun w => V.add (V.neg x) w) h
  rw [← V.add_assoc, kmod_neg_add, V.zero_add, kmod_add_zero] at h1
  exact h1

lemma kmod_neg_neg (K : CRing) (V : KMod K) (x : V.Carrier) : V.neg (V.neg x) = x :=
  (kmod_neg_unique K V (kmod_neg_add K V x)).symm

lemma kmod_neg_zero (K : CRing) (V : KMod K) : V.neg V.zero = V.zero :=
  (kmod_neg_unique K V (V.zero_add V.zero)).symm

lemma kmod_neg_add_distrib (K : CRing) (V : KMod K) (x y : V.Carrier) :
    V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  symm
  apply kmod_neg_unique
  rw [V.add_assoc x y, ← V.add_assoc y (V.neg x) (V.neg y), V.add_comm y (V.neg x),
      V.add_assoc (V.neg x) y (V.neg y), V.add_neg_cancel, kmod_add_zero, V.add_neg_cancel]

lemma kmod_smul_zero (K : CRing) (V : KMod K) (c : K.Carrier) : V.smul c V.zero = V.zero :=
  ((linZero K V).map_smul c V.zero).symm

lemma kmod_neg_smul (K : CRing) (V : KMod K) (c : K.Carrier) (w : V.Carrier) :
    V.neg (V.smul c w) = V.smul c (V.neg w) := by
  symm; apply kmod_neg_unique; rw [← V.smul_add, V.add_neg_cancel, kmod_smul_zero]

-- Section 2: LinEnd algebraic lemmas

lemma linEnd_ext (K : CRing) (V : KMod K) {f g : LinEnd K V}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  simp only [LinEnd.mk.injEq]
  exact funext h

lemma linEnd_map_zero (K : CRing) (V : KMod K) (f : LinEnd K V) : f.toFun V.zero = V.zero := by
  have h : V.add (f.toFun V.zero) (f.toFun V.zero) = f.toFun V.zero := by
    rw [← f.map_add, V.zero_add]
  have h1 := congrArg (fun z => V.add z (V.neg (f.toFun V.zero))) h
  rw [V.add_assoc, V.add_neg_cancel, kmod_add_zero] at h1
  exact h1

lemma linEnd_map_neg (K : CRing) (V : KMod K) (f : LinEnd K V) (x : V.Carrier) :
    f.toFun (V.neg x) = V.neg (f.toFun x) := by
  apply kmod_neg_unique
  rw [← f.map_add, V.add_neg_cancel, linEnd_map_zero]

lemma linAdd_assoc (K : CRing) (V : KMod K) (f g h : LinEnd K V) :
    linAdd K V (linAdd K V f g) h = linAdd K V f (linAdd K V g h) := by
  apply linEnd_ext; intro x; exact V.add_assoc _ _ _

lemma linAdd_comm (K : CRing) (V : KMod K) (f g : LinEnd K V) :
    linAdd K V f g = linAdd K V g f := by
  apply linEnd_ext; intro x; exact V.add_comm _ _

lemma linZero_add (K : CRing) (V : KMod K) (f : LinEnd K V) :
    linAdd K V (linZero K V) f = f := by
  apply linEnd_ext; intro x; exact V.zero_add _

lemma linAdd_zero (K : CRing) (V : KMod K) (f : LinEnd K V) :
    linAdd K V f (linZero K V) = f := by
  rw [linAdd_comm, linZero_add]

lemma linAdd_neg (K : CRing) (V : KMod K) (f : LinEnd K V) :
    linAdd K V f (linNeg K V f) = linZero K V := by
  apply linEnd_ext; intro x; exact V.add_neg_cancel _

lemma linNeg_add (K : CRing) (V : KMod K) (f : LinEnd K V) :
    linAdd K V (linNeg K V f) f = linZero K V := by
  rw [linAdd_comm, linAdd_neg]

lemma linNeg_zero (K : CRing) (V : KMod K) :
    linNeg K V (linZero K V) = linZero K V := by
  apply linEnd_ext; intro x; exact kmod_neg_zero K V

lemma linNeg_neg (K : CRing) (V : KMod K) (f : LinEnd K V) :
    linNeg K V (linNeg K V f) = f := by
  apply linEnd_ext; intro x; exact kmod_neg_neg K V _

lemma linNeg_add_distrib (K : CRing) (V : KMod K) (f g : LinEnd K V) :
    linNeg K V (linAdd K V f g) = linAdd K V (linNeg K V f) (linNeg K V g) := by
  apply linEnd_ext; intro x; exact kmod_neg_add_distrib K V _ _

lemma linAdd_eq_zero_iff (K : CRing) (V : KMod K) (f g : LinEnd K V) :
    linAdd K V f g = linZero K V ↔ g = linNeg K V f := by
  constructor
  · intro h
    apply linEnd_ext; intro x
    have hx := congrArg (fun e => e.toFun x) h
    exact kmod_neg_unique K V hx
  · intro h; rw [h, linAdd_neg]

lemma linSub_eq_zero_iff (K : CRing) (V : KMod K) (f g : LinEnd K V) :
    linAdd K V f (linNeg K V g) = linZero K V ↔ f = g := by
  rw [linAdd_eq_zero_iff]
  constructor
  · intro h; have := congrArg (linNeg K V) h; rw [linNeg_neg, linNeg_neg] at this; exact this.symm
  · intro h; rw [h]

lemma linComp_assoc (K : CRing) (V : KMod K) (f g h : LinEnd K V) :
    linComp K V (linComp K V f g) h = linComp K V f (linComp K V g h) := by
  apply linEnd_ext; intro x; rfl

lemma linId_comp (K : CRing) (V : KMod K) (f : LinEnd K V) :
    linComp K V (linId K V) f = f := by
  apply linEnd_ext; intro x; rfl

lemma linComp_id (K : CRing) (V : KMod K) (f : LinEnd K V) :
    linComp K V f (linId K V) = f := by
  apply linEnd_ext; intro x; rfl

lemma linZero_comp (K : CRing) (V : KMod K) (f : LinEnd K V) :
    linComp K V (linZero K V) f = linZero K V := by
  apply linEnd_ext; intro x; rfl

lemma linComp_zero (K : CRing) (V : KMod K) (f : LinEnd K V) :
    linComp K V f (linZero K V) = linZero K V := by
  apply linEnd_ext; intro x; exact linEnd_map_zero K V f

lemma linComp_add (K : CRing) (V : KMod K) (f g h : LinEnd K V) :
    linComp K V f (linAdd K V g h) = linAdd K V (linComp K V f g) (linComp K V f h) := by
  apply linEnd_ext; intro x; exact f.map_add _ _

lemma linAdd_comp (K : CRing) (V : KMod K) (f g h : LinEnd K V) :
    linComp K V (linAdd K V f g) h = linAdd K V (linComp K V f h) (linComp K V g h) := by
  apply linEnd_ext; intro x; rfl

lemma linComp_neg (K : CRing) (V : KMod K) (f g : LinEnd K V) :
    linComp K V f (linNeg K V g) = linNeg K V (linComp K V f g) := by
  apply linEnd_ext; intro x; exact linEnd_map_neg K V f _

lemma linNeg_comp (K : CRing) (V : KMod K) (f g : LinEnd K V) :
    linComp K V (linNeg K V f) g = linNeg K V (linComp K V f g) := by
  apply linEnd_ext; intro x; rfl

-- Section 3: altSign and altSignV

lemma altSign_toFun (K : CRing) (V : KMod K) (k : Nat) (f : LinEnd K V) (x : V.Carrier) :
    (altSign K V k f).toFun x = altSignV K V k (f.toFun x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show V.neg ((altSign K V k f).toFun x) = V.neg (altSignV K V k (f.toFun x))
    rw [ih]

lemma altSign_add (K : CRing) (V : KMod K) (k : Nat) (f g : LinEnd K V) :
    altSign K V k (linAdd K V f g) = linAdd K V (altSign K V k f) (altSign K V k g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [altSign]
    rw [ih, linNeg_add_distrib]

lemma altSign_neg (K : CRing) (V : KMod K) (k : Nat) (f : LinEnd K V) :
    altSign K V k (linNeg K V f) = linNeg K V (altSign K V k f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [altSign]
    rw [ih]

lemma altSign_zero_end (K : CRing) (V : KMod K) (k : Nat) :
    altSign K V k (linZero K V) = linZero K V := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [altSign]
    rw [ih, linNeg_zero]

lemma altSign_comp_left (K : CRing) (V : KMod K) (k : Nat) (f g : LinEnd K V) :
    linComp K V f (altSign K V k g) = altSign K V k (linComp K V f g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [altSign]
    rw [linComp_neg, ih]

lemma altSign_comp_right (K : CRing) (V : KMod K) (k : Nat) (f g : LinEnd K V) :
    linComp K V (altSign K V k f) g = altSign K V k (linComp K V f g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [altSign]
    rw [linNeg_comp, ih]

lemma altSign_altSign (K : CRing) (V : KMod K) (a b : Nat) (f : LinEnd K V) :
    altSign K V a (altSign K V b f) = altSign K V (a + b) f := by
  induction a with
  | zero => simp [altSign]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [altSign]
    rw [ih]

lemma altSign_comm (K : CRing) (V : KMod K) (a b : Nat) (f : LinEnd K V) :
    altSign K V a (altSign K V b f) = altSign K V b (altSign K V a f) := by
  rw [altSign_altSign, altSign_altSign, Nat.add_comm]

lemma altSign_add_succ (K : CRing) (V : KMod K) (k : Nat) (f : LinEnd K V) :
    linAdd K V (altSign K V k f) (altSign K V (k + 1) f) = linZero K V := by
  simp only [altSign]
  exact linAdd_neg K V _

lemma altSign_succ_add (K : CRing) (V : KMod K) (k : Nat) (f : LinEnd K V) :
    linAdd K V (altSign K V (k + 1) f) (altSign K V k f) = linZero K V := by
  rw [linAdd_comm]
  exact altSign_add_succ K V k f

lemma altSign_succ_succ (K : CRing) (V : KMod K) (k : Nat) (f : LinEnd K V) :
    altSign K V (k + 2) f = altSign K V k f := by
  simp only [altSign]
  exact linNeg_neg K V _

-- Section 4: linSum and modSum lemmas

lemma linSum_congr (K : CRing) (V : KMod K) {m : Nat} {f g : Fin m → LinEnd K V}
    (h : ∀ i, f i = g i) : linSum K V f = linSum K V g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [linSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

lemma linSum_zero_fn (K : CRing) (V : KMod K) {m : Nat} (f : Fin m → LinEnd K V)
    (h : ∀ i, f i = linZero K V) : linSum K V f = linZero K V := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [linSum]
    rw [ih (fun i => f i.castSucc) (fun i => h i.castSucc), h (Fin.last m), linZero_add]

lemma linSum_add (K : CRing) (V : KMod K) {m : Nat} (f g : Fin m → LinEnd K V) :
    linSum K V (fun i => linAdd K V (f i) (g i)) = linAdd K V (linSum K V f) (linSum K V g) := by
  induction m with
  | zero =>
    simp only [linSum]
    exact (linZero_add K V _).symm
  | succ m ih =>
    simp only [linSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [linAdd_assoc K V (linSum K V (fun i => f i.castSucc)) (linSum K V (fun i => g i.castSucc)) _,
        ← linAdd_assoc K V (linSum K V (fun i => g i.castSucc)) _ _,
        linAdd_comm K V (linSum K V (fun i => g i.castSucc)) (f (Fin.last m)),
        linAdd_assoc K V (f (Fin.last m)) _ _,
        ← linAdd_assoc K V (linSum K V (fun i => f i.castSucc))]

lemma linSum_neg (K : CRing) (V : KMod K) {m : Nat} (f : Fin m → LinEnd K V) :
    linSum K V (fun i => linNeg K V (f i)) = linNeg K V (linSum K V f) := by
  induction m with
  | zero => exact (linNeg_zero K V).symm
  | succ m ih =>
    simp only [linSum]
    rw [ih (fun i => f i.castSucc), linNeg_add_distrib]

lemma linSum_altSign (K : CRing) (V : KMod K) (k : Nat) {m : Nat} (f : Fin m → LinEnd K V) :
    linSum K V (fun i => altSign K V k (f i)) = altSign K V k (linSum K V f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [altSign]
    rw [← ih, ← linSum_neg]

lemma linComp_linSum (K : CRing) (V : KMod K) {m : Nat} (g : LinEnd K V) (f : Fin m → LinEnd K V) :
    linComp K V g (linSum K V f) = linSum K V (fun i => linComp K V g (f i)) := by
  induction m with
  | zero => exact linComp_zero K V g
  | succ m ih =>
    simp only [linSum]
    rw [linComp_add, ih (fun i => f i.castSucc)]

lemma linSum_linComp (K : CRing) (V : KMod K) {m : Nat} (f : Fin m → LinEnd K V) (g : LinEnd K V) :
    linComp K V (linSum K V f) g = linSum K V (fun i => linComp K V (f i) g) := by
  induction m with
  | zero => exact linZero_comp K V g
  | succ m ih =>
    simp only [linSum]
    rw [linAdd_comp, ih (fun i => f i.castSucc)]

lemma linSum_toFun (K : CRing) (V : KMod K) {m : Nat} (f : Fin m → LinEnd K V) (v : V.Carrier) :
    (linSum K V f).toFun v = modSum K V (fun i => (f i).toFun v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [linSum, modSum]
    change V.add ((linSum K V (fun i => f i.castSucc)).toFun v) ((f (Fin.last m)).toFun v) =
      V.add (modSum K V (fun i => (f i.castSucc).toFun v)) ((f (Fin.last m)).toFun v)
    rw [ih]

lemma linSum_succ_last (K : CRing) (V : KMod K) {m : Nat} (f : Fin (m + 1) → LinEnd K V) :
    linSum K V f = linAdd K V (linSum K V (fun i : Fin m => f i.castSucc)) (f (Fin.last m)) := rfl

lemma linSum_succ_head (K : CRing) (V : KMod K) {m : Nat} (f : Fin (m + 1) → LinEnd K V) :
    linSum K V f = linAdd K V (f 0) (linSum K V (fun i : Fin m => f i.succ)) := by
  induction m with
  | zero =>
    simp only [linSum]
    have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [h0, linZero_add, linAdd_zero]
  | succ m ih =>
    rw [linSum_succ_last, ih (fun i => f i.castSucc), linAdd_assoc K V]
    congr 1

lemma linSum_comm (K : CRing) (V : KMod K) {m p : Nat} (F : Fin m → Fin p → LinEnd K V) :
    linSum K V (fun i => linSum K V (fun j => F i j)) =
      linSum K V (fun j => linSum K V (fun i => F i j)) := by
  induction m with
  | zero =>
    simp only [linSum]
    exact (linSum_zero_fn K V _ (fun _ => rfl)).symm
  | succ m ih =>
    simp only [linSum]
    rw [ih (fun i => F i.castSucc)]
    rw [← linSum_add]

lemma linSum_single_of_zero (K : CRing) (V : KMod K) {m : Nat} (f : Fin m → LinEnd K V)
    (k : Fin m) (h : ∀ i, i ≠ k → f i = linZero K V) :
    linSum K V f = f k := by
  induction m with
  | zero => exact k.elim0
  | succ m ih =>
    simp only [linSum]
    by_cases hk : k = Fin.last m
    · subst hk
      have hz : linSum K V (fun i : Fin m => f i.castSucc) = linZero K V := by
        apply linSum_zero_fn
        intro i
        apply h
        intro heq
        have hlt := i.isLt
        have hval := congrArg Fin.val heq
        simp at hval
        omega
      rw [hz, linZero_add]
    · have hklt : k.val < m := by
        have := k.isLt
        have hne : k.val ≠ m := fun hv => hk (Fin.ext (by simp [hv]))
        omega
      let k' : Fin m := ⟨k.val, hklt⟩
      have hlast : f (Fin.last m) = linZero K V := h (Fin.last m) (Ne.symm hk)
      have hsub : linSum K V (fun i : Fin m => f i.castSucc) = f k'.castSucc := by
        apply ih (fun i => f i.castSucc) k'
        intro i hi
        apply h
        intro heq
        apply hi
        have hv := congrArg Fin.val heq
        exact Fin.ext (by simp at hv; exact hv)
      rw [hsub, hlast, linAdd_zero]
      rfl

lemma linSum_prefix_eq (K : CRing) (V : KMod K) {m : Nat} (p : Nat) (hp : p ≤ m)
    (G : Nat → LinEnd K V) :
    linSum K V (fun q : Fin m => if q.val < p then G q.val else linZero K V) =
      linSum K V (fun q : Fin p => G q.val) := by
  induction m generalizing p with
  | zero =>
    have : p = 0 := by omega
    subst this; rfl
  | succ m ih =>
    by_cases hpm : p = m + 1
    · subst hpm
      apply linSum_congr; intro q
      rw [if_pos q.isLt]
    · have hle : p ≤ m := by omega
      simp only [linSum]
      have hlast : (if (Fin.last m).val < p then G (Fin.last m).val else linZero K V) = linZero K V := by
        simp only [Fin.val_last]
        rw [if_neg (by omega)]
      rw [hlast, linAdd_zero]
      exact ih p hle

lemma linSum_shift_sub (K : CRing) (V : KMod K) {m : Nat} (p : Nat) (hp : p < m)
    (G : Nat → LinEnd K V) :
    linSum K V (fun j : Fin m => if p ≤ j.val then G (j.val - p) else linZero K V) =
      linSum K V (fun q : Fin m => if p + q.val < m then G q.val else linZero K V) := by
  have h1 : ∀ n : Nat, p ≤ n →
      linSum K V (fun j : Fin n => if p ≤ j.val then G (j.val - p) else linZero K V) =
        linSum K V (fun q : Fin (n - p) => G q.val) := by
    intro n hpn
    induction n with
    | zero =>
      have : p = 0 := by omega
      subst this; rfl
    | succ n ihn =>
      by_cases hpeq : p = n + 1
      · subst hpeq
        have hsub : n + 1 - (n + 1) = 0 := by omega
        rw [hsub]
        apply linSum_zero_fn; intro j; exact if_neg (by omega)
      · have hpn' : p ≤ n := by omega
        have hsub : n + 1 - p = (n - p) + 1 := by omega
        rw [linSum_succ_last]
        have hcongr : (linSum K V fun i : Fin n => if p ≤ i.castSucc.val then G (i.castSucc.val - p) else linZero K V) =
            linSum K V (fun j : Fin n => if p ≤ j.val then G (j.val - p) else linZero K V) := rfl
        rw [hcongr, ihn hpn']
        have hlast : (if p ≤ (Fin.last n).val then G ((Fin.last n).val - p) else linZero K V) = G (n - p) := by
          simp only [Fin.val_last]
          rw [if_pos hpn']
        rw [hlast]
        have hcast : ∀ (k : Nat) (hk : k = (n - p) + 1) (F : Fin k → LinEnd K V),
            linSum K V F = linSum K V (fun i : Fin ((n - p) + 1) => F ⟨i.val, by omega⟩) := by
          intro k hk F; subst hk; rfl
        rw [hcast (n + 1 - p) hsub (fun q => G q.val), linSum_succ_last]
        rfl
  rw [h1 m (by omega)]
  have h2 : linSum K V (fun q : Fin m => if p + q.val < m then G q.val else linZero K V) =
      linSum K V (fun q : Fin m => if q.val < m - p then G q.val else linZero K V) := by
    apply linSum_congr; intro q
    by_cases hq : p + q.val < m
    · rw [if_pos hq, if_pos (by omega)]
    · rw [if_neg hq, if_neg (by omega)]
  rw [h2, linSum_prefix_eq K V (m - p) (by omega) G]

-- Section 5: HochCochain helpers

lemma hochCochain_ext (K : CRing) (A : KAlg K) (V : KMod K) {n : Nat}
    {f g : HochCochain K A V n} (h : ∀ a, f.fn a = g.fn a) : f = g := by
  cases f
  cases g
  simp only [HochCochain.mk.injEq]
  exact funext h

lemma updAt_eq (α : Type) {n : Nat} (a : Fin n → α) (i : Fin n) (x : α) :
    updAt a i x i = x := by
  simp [updAt]

lemma updAt_ne (α : Type) {n : Nat} (a : Fin n → α) {i j : Fin n} (h : j ≠ i) (x : α) :
    updAt a i x j = a j := by
  simp [updAt, h]

lemma updAt_self (α : Type) {n : Nat} (a : Fin n → α) (i : Fin n) :
    updAt a i (a i) = a := by
  funext j
  by_cases h : j = i
  · subst h; simp [updAt]
  · simp [updAt, h]

lemma hochCochain_map_zero_at (K : CRing) (A : KAlg K) (V : KMod K) {n : Nat}
    (f : HochCochain K A V n) (a : Fin n → A.Carrier) (i : Fin n) :
    f.fn (updAt a i A.zero) = linZero K V := by
  have h : linAdd K V (f.fn (updAt a i A.zero)) (f.fn (updAt a i A.zero)) =
      f.fn (updAt a i A.zero) := by
    rw [← f.map_add_at, A.zero_add]
  have h1 := congrArg (fun z => linAdd K V z (linNeg K V (f.fn (updAt a i A.zero)))) h
  rw [linAdd_assoc, linAdd_neg, linAdd_zero] at h1
  exact h1

lemma hochCochain_map_neg_at (K : CRing) (A : KAlg K) (V : KMod K) {n : Nat}
    (f : HochCochain K A V n) (a : Fin n → A.Carrier) (i : Fin n) (x : A.Carrier) :
    f.fn (updAt a i (A.neg x)) = linNeg K V (f.fn (updAt a i x)) := by
  rw [← linAdd_eq_zero_iff, ← f.map_add_at, A.add_neg_cancel, hochCochain_map_zero_at]

def hochZero (K : CRing) (A : KAlg K) (V : KMod K) (n : Nat) : HochCochain K A V n where
  fn := fun _ => linZero K V
  map_add_at := fun _ _ _ _ => (linZero_add K V _).symm
  map_smul_at := fun _ _ c _ _ => (kmod_smul_zero K V c).symm

def hochAdd (K : CRing) (A : KAlg K) (V : KMod K) {n : Nat}
    (f g : HochCochain K A V n) : HochCochain K A V n where
  fn := fun a => linAdd K V (f.fn a) (g.fn a)
  map_add_at := fun a i x y => by
    rw [f.map_add_at, g.map_add_at]
    rw [linAdd_assoc K V (f.fn (updAt a i x)), ← linAdd_assoc K V (f.fn (updAt a i y)),
        linAdd_comm K V (f.fn (updAt a i y)) (g.fn (updAt a i x)),
        linAdd_assoc K V (g.fn (updAt a i x)), ← linAdd_assoc K V (f.fn (updAt a i x))]
  map_smul_at := fun a i c x v => by
    show V.add ((f.fn (updAt a i (A.smul c x))).toFun v) ((g.fn (updAt a i (A.smul c x))).toFun v) =
      V.smul c (V.add ((f.fn (updAt a i x)).toFun v) ((g.fn (updAt a i x)).toFun v))
    rw [f.map_smul_at, g.map_smul_at, V.smul_add]

def hochNeg (K : CRing) (A : KAlg K) (V : KMod K) {n : Nat}
    (f : HochCochain K A V n) : HochCochain K A V n where
  fn := fun a => linNeg K V (f.fn a)
  map_add_at := fun a i x y => by
    rw [f.map_add_at, linNeg_add_distrib]
  map_smul_at := fun a i c x v => by
    show V.neg ((f.fn (updAt a i (A.smul c x))).toFun v) =
      V.smul c (V.neg ((f.fn (updAt a i x)).toFun v))
    rw [f.map_smul_at]
    exact kmod_neg_smul K V c _

def hochOfLinEnd (K : CRing) (A : KAlg K) (V : KMod K) (T : LinEnd K V) :
    HochCochain K A V 0 where
  fn := fun _ => T
  map_add_at := fun _ i => i.elim0
  map_smul_at := fun _ i => i.elim0

-- Section 6: Linearity of hochDiffFn and Part 1

lemma tailVec_updAt_zero (α : Type) {n : Nat} (a : Fin (n + 1) → α) (x : α) :
    tailVec (updAt a 0 x) = tailVec a := by
  funext j
  apply updAt_ne
  intro h
  have := congrArg Fin.val h
  simp at this

lemma tailVec_updAt_succ (α : Type) {n : Nat} (a : Fin (n + 1) → α) (i : Fin n) (x : α) :
    tailVec (updAt a i.succ x) = updAt (tailVec a) i x := by
  funext j
  by_cases h : j = i
  · subst h; simp [tailVec, updAt]
  · have hne : j.succ ≠ i.succ := fun heq => h (Fin.ext (by
      have hv := congrArg Fin.val heq
      simp at hv; omega))
    simp [tailVec, updAt, h, hne]

lemma initVec_updAt_last (α : Type) {n : Nat} (a : Fin (n + 1) → α) (x : α) :
    initVec (updAt a (Fin.last n) x) = initVec a := by
  funext j
  apply updAt_ne
  intro h
  have hv := congrArg Fin.val h
  simp at hv
  omega

lemma initVec_updAt_castSucc (α : Type) {n : Nat} (a : Fin (n + 1) → α) (i : Fin n) (x : α) :
    initVec (updAt a i.castSucc x) = updAt (initVec a) i x := by
  funext j
  by_cases h : j = i
  · subst h; simp [initVec, updAt]
  · have hne : j.castSucc ≠ i.castSucc := fun heq => h (Fin.ext (by
      have hv := congrArg Fin.val heq
      simp at hv; omega))
    simp [initVec, updAt, h, hne]

lemma mulAt_updAt (K : CRing) (A : KAlg K) {n : Nat} (k : Fin n)
    (a : Fin (n + 1) → A.Carrier) (i : Fin (n + 1)) (z : A.Carrier) :
    (∀ hlt : i.val < k.val, mulAt k (updAt a i z) = updAt (mulAt k a) ⟨i.val, Nat.lt_trans hlt k.isLt⟩ z) ∧
    (i.val = k.val → mulAt k (updAt a i z) = updAt (mulAt k a) k (A.mul z (a k.succ))) ∧
    (i.val = k.val + 1 → mulAt k (updAt a i z) = updAt (mulAt k a) k (A.mul (a k.castSucc) z)) ∧
    (∀ hgt : k.val + 1 < i.val, mulAt k (updAt a i z) = updAt (mulAt k a) ⟨i.val - 1, by have := i.isLt; omega⟩ z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hlt
    funext j
    by_cases hj : j = ⟨i.val, Nat.lt_trans hlt k.isLt⟩
    · subst hj
      rw [updAt_eq]
      simp only [mulAt]
      rw [if_pos hlt]
      have heq1 : (⟨i.val, Nat.lt_trans hlt k.isLt⟩ : Fin n).castSucc = i := Fin.ext rfl
      rw [heq1, updAt_eq]
    · rw [updAt_ne _ _ hj]
      simp only [mulAt]
      by_cases hj1 : j.val < k.val
      · rw [if_pos hj1, if_pos hj1]
        have hne : j.castSucc ≠ i := fun h => hj (Fin.ext (by
          have hv := congrArg Fin.val h; simp at hv; exact hv))
        rw [updAt_ne _ _ hne]
      · rw [if_neg hj1, if_neg hj1]
        by_cases hj2 : j.val = k.val
        · rw [if_pos hj2, if_pos hj2]
          have hne1 : j.castSucc ≠ i := fun h => by
            have hv := congrArg Fin.val h; simp at hv; omega
          have hne2 : j.succ ≠ i := fun h => by
            have hv := congrArg Fin.val h; simp at hv; omega
          rw [updAt_ne _ _ hne1, updAt_ne _ _ hne2]
        · rw [if_neg hj2, if_neg hj2]
          have hne : j.succ ≠ i := fun h => by
            have hv := congrArg Fin.val h; simp at hv; omega
          rw [updAt_ne _ _ hne]
  · intro heq
    funext j
    by_cases hj : j = k
    · subst hj
      rw [updAt_eq]
      simp only [mulAt]
      rw [if_neg (Nat.lt_irrefl _), if_true]
      have heq1 : j.castSucc = i := Fin.ext (by simp [heq])
      have hne2 : j.succ ≠ i := fun h => by
        have hv := congrArg Fin.val h; simp at hv; omega
      rw [heq1, updAt_eq, updAt_ne _ _ hne2]
    · rw [updAt_ne _ _ hj]
      simp only [mulAt]
      by_cases hj1 : j.val < k.val
      · rw [if_pos hj1, if_pos hj1]
        have hne : j.castSucc ≠ i := fun h => by
          have hv := congrArg Fin.val h; simp at hv; omega
        rw [updAt_ne _ _ hne]
      · rw [if_neg hj1, if_neg hj1]
        have hj2 : j.val ≠ k.val := fun h => hj (Fin.ext h)
        rw [if_neg hj2, if_neg hj2]
        have hne : j.succ ≠ i := fun h => by
          have hv := congrArg Fin.val h; simp at hv; omega
        rw [updAt_ne _ _ hne]
  · intro heq
    funext j
    by_cases hj : j = k
    · subst hj
      rw [updAt_eq]
      simp only [mulAt]
      rw [if_neg (Nat.lt_irrefl _), if_true]
      have hne1 : j.castSucc ≠ i := fun h => by
        have hv := congrArg Fin.val h; simp at hv; omega
      have heq2 : j.succ = i := Fin.ext (by simp [heq])
      rw [heq2, updAt_ne _ _ hne1, updAt_eq]
    · rw [updAt_ne _ _ hj]
      simp only [mulAt]
      by_cases hj1 : j.val < k.val
      · rw [if_pos hj1, if_pos hj1]
        have hne : j.castSucc ≠ i := fun h => by
          have hv := congrArg Fin.val h; simp at hv; omega
        rw [updAt_ne _ _ hne]
      · rw [if_neg hj1, if_neg hj1]
        have hj2 : j.val ≠ k.val := fun h => hj (Fin.ext h)
        rw [if_neg hj2, if_neg hj2]
        have hne : j.succ ≠ i := fun h => hj (Fin.ext (by
          have hv := congrArg Fin.val h; simp at hv; omega))
        rw [updAt_ne _ _ hne]
  · intro hgt
    funext j
    by_cases hj : j = ⟨i.val - 1, by have := i.isLt; omega⟩
    · subst hj
      rw [updAt_eq]
      simp only [mulAt]
      have h1 : ¬ ((⟨i.val - 1, by have := i.isLt; omega⟩ : Fin n).val < k.val) := by simp; omega
      have h2 : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin n).val ≠ k.val := by simp; omega
      rw [if_neg h1, if_neg h2]
      have heq1 : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin n).succ = i := Fin.ext (by simp; omega)
      rw [heq1, updAt_eq]
    · rw [updAt_ne _ _ hj]
      simp only [mulAt]
      by_cases hj1 : j.val < k.val
      · rw [if_pos hj1, if_pos hj1]
        have hne : j.castSucc ≠ i := fun h => by
          have hv := congrArg Fin.val h; simp at hv; omega
        rw [updAt_ne _ _ hne]
      · rw [if_neg hj1, if_neg hj1]
        by_cases hj2 : j.val = k.val
        · rw [if_pos hj2, if_pos hj2]
          have hne1 : j.castSucc ≠ i := fun h => by
            have hv := congrArg Fin.val h; simp at hv; omega
          have hne2 : j.succ ≠ i := fun h => by
            have hv := congrArg Fin.val h; simp at hv; omega
          rw [updAt_ne _ _ hne1, updAt_ne _ _ hne2]
        · rw [if_neg hj2, if_neg hj2]
          have hne : j.succ ≠ i := fun h => hj (Fin.ext (by
            have hv := congrArg Fin.val h; simp at hv; simp; omega))
          rw [updAt_ne _ _ hne]

lemma hochDiffFn_map_add_at (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    {n : Nat} (f : HochCochain K A V n) (a : Fin (n + 1) → A.Carrier) (i : Fin (n + 1))
    (x y : A.Carrier) :
    hochDiffFn K A V ρ f (updAt a i (A.add x y)) =
      linAdd K V (hochDiffFn K A V ρ f (updAt a i x)) (hochDiffFn K A V ρ f (updAt a i y)) := by
  have h1 : linComp K V (ρ.act (updAt a i (A.add x y) 0)) (f.fn (tailVec (updAt a i (A.add x y)))) =
      linAdd K V
        (linComp K V (ρ.act (updAt a i x 0)) (f.fn (tailVec (updAt a i x))))
        (linComp K V (ρ.act (updAt a i y 0)) (f.fn (tailVec (updAt a i y)))) := by
    by_cases hi : i = 0
    · subst hi
      simp only [updAt_eq, tailVec_updAt_zero, ρ.map_add, linAdd_comp]
    · have hi0 : (0 : Fin (n + 1)) ≠ i := Ne.symm hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      let i' : Fin n := ⟨i.val - 1, by omega⟩
      have hisucc : i = i'.succ := Fin.ext (by simp [i']; omega)
      rw [updAt_ne _ _ hi0, updAt_ne _ _ hi0, updAt_ne _ _ hi0]
      rw [hisucc, tailVec_updAt_succ, tailVec_updAt_succ, tailVec_updAt_succ, f.map_add_at, linComp_add]
  have h2 : linSum K V (fun k : Fin n => altSign K V (k.val + 1) (f.fn (mulAt k (updAt a i (A.add x y))))) =
      linAdd K V
        (linSum K V (fun k : Fin n => altSign K V (k.val + 1) (f.fn (mulAt k (updAt a i x)))))
        (linSum K V (fun k : Fin n => altSign K V (k.val + 1) (f.fn (mulAt k (updAt a i y))))) := by
    rw [← linSum_add]
    apply linSum_congr; intro k
    rw [← altSign_add]
    congr 1
    have hmul := fun z => mulAt_updAt K A k a i z
    by_cases hlt : i.val < k.val
    · rw [(hmul (A.add x y)).1 hlt, (hmul x).1 hlt, (hmul y).1 hlt, f.map_add_at]
    · by_cases heq : i.val = k.val
      · rw [(hmul (A.add x y)).2.1 heq, (hmul x).2.1 heq, (hmul y).2.1 heq,
            A.right_distrib, f.map_add_at]
      · by_cases heq1 : i.val = k.val + 1
        · rw [(hmul (A.add x y)).2.2.1 heq1, (hmul x).2.2.1 heq1, (hmul y).2.2.1 heq1,
              A.left_distrib, f.map_add_at]
        · have hgt : k.val + 1 < i.val := by omega
          rw [(hmul (A.add x y)).2.2.2 hgt, (hmul x).2.2.2 hgt, (hmul y).2.2.2 hgt, f.map_add_at]
  have h3 : altSign K V (n + 1) (linComp K V (f.fn (initVec (updAt a i (A.add x y)))) (ρ.act (updAt a i (A.add x y) (Fin.last n)))) =
      linAdd K V
        (altSign K V (n + 1) (linComp K V (f.fn (initVec (updAt a i x))) (ρ.act (updAt a i x (Fin.last n)))))
        (altSign K V (n + 1) (linComp K V (f.fn (initVec (updAt a i y))) (ρ.act (updAt a i y (Fin.last n))))) := by
    rw [← altSign_add]
    congr 1
    by_cases hi : i = Fin.last n
    · subst hi
      simp only [updAt_eq, initVec_updAt_last, ρ.map_add, linComp_add]
    · have hil : Fin.last n ≠ i := Ne.symm hi
      have hne : i.val ≠ n := fun h => hi (Fin.ext (by simp [h]))
      let i' : Fin n := ⟨i.val, by have := i.isLt; omega⟩
      have hicast : i = i'.castSucc := Fin.ext rfl
      rw [updAt_ne _ _ hil, updAt_ne _ _ hil, updAt_ne _ _ hil]
      rw [hicast, initVec_updAt_castSucc, initVec_updAt_castSucc, initVec_updAt_castSucc,
          f.map_add_at, linAdd_comp]
  unfold hochDiffFn
  rw [h1, h2, h3]
  have rearrange : ∀ p1 q1 p2 q2 p3 q3 : LinEnd K V,
      linAdd K V (linAdd K V (linAdd K V p1 q1) (linAdd K V p2 q2)) (linAdd K V p3 q3) =
        linAdd K V (linAdd K V (linAdd K V p1 p2) p3) (linAdd K V (linAdd K V q1 q2) q3) := by
    intro p1 q1 p2 q2 p3 q3
    rw [linAdd_assoc K V p1 q1, ← linAdd_assoc K V q1 p2 q2, linAdd_comm K V q1 p2,
        linAdd_assoc K V p2 q1 q2, ← linAdd_assoc K V p1 p2]
    rw [linAdd_assoc K V (linAdd K V p1 p2) (linAdd K V q1 q2),
        ← linAdd_assoc K V (linAdd K V q1 q2) p3 q3,
        linAdd_comm K V (linAdd K V q1 q2) p3,
        linAdd_assoc K V p3 (linAdd K V q1 q2) q3,
        ← linAdd_assoc K V (linAdd K V p1 p2) p3]
  exact rearrange _ _ _ _ _ _

lemma hochDiffFn_map_smul_at (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    {n : Nat} (f : HochCochain K A V n) (a : Fin (n + 1) → A.Carrier) (i : Fin (n + 1))
    (c : K.Carrier) (x : A.Carrier) (v : V.Carrier) :
    (hochDiffFn K A V ρ f (updAt a i (A.smul c x))).toFun v =
      V.smul c ((hochDiffFn K A V ρ f (updAt a i x)).toFun v) := by
  have h1 : (linComp K V (ρ.act (updAt a i (A.smul c x) 0)) (f.fn (tailVec (updAt a i (A.smul c x))))).toFun v =
      V.smul c ((linComp K V (ρ.act (updAt a i x 0)) (f.fn (tailVec (updAt a i x)))).toFun v) := by
    by_cases hi : i = 0
    · subst hi
      simp only [linComp, updAt_eq, tailVec_updAt_zero]
      exact ρ.map_smul c x _
    · have hi0 : (0 : Fin (n + 1)) ≠ i := Ne.symm hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      let i' : Fin n := ⟨i.val - 1, by omega⟩
      have hisucc : i = i'.succ := Fin.ext (by simp [i']; omega)
      simp only [linComp]
      rw [updAt_ne _ _ hi0, updAt_ne _ _ hi0, hisucc, tailVec_updAt_succ, tailVec_updAt_succ,
          f.map_smul_at, (ρ.act (a 0)).map_smul]
  have h2 : (linSum K V (fun k : Fin n => altSign K V (k.val + 1) (f.fn (mulAt k (updAt a i (A.smul c x)))))).toFun v =
      V.smul c ((linSum K V (fun k : Fin n => altSign K V (k.val + 1) (f.fn (mulAt k (updAt a i x))))).toFun v) := by
    rw [linSum_toFun, linSum_toFun]
    have hsm : ∀ (m : Nat) (F1 F2 : Fin m → V.Carrier),
        (∀ k, F1 k = V.smul c (F2 k)) → modSum K V F1 = V.smul c (modSum K V F2) := by
      intro m F1 F2 hF
      induction m with
      | zero => exact (kmod_smul_zero K V c).symm
      | succ m ih =>
        simp only [modSum]
        rw [ih (fun k => F1 k.castSucc) (fun k => F2 k.castSucc) (fun k => hF k.castSucc),
            hF (Fin.last m), V.smul_add]
    apply hsm; intro k
    rw [altSign_toFun, altSign_toFun]
    have halt : ∀ (d : Nat) (w1 w2 : V.Carrier),
        w1 = V.smul c w2 → altSignV K V d w1 = V.smul c (altSignV K V d w2) := by
      intro d w1 w2 hw
      induction d with
      | zero => exact hw
      | succ d ih =>
        simp only [altSignV]
        rw [ih, ← kmod_neg_smul]
    apply halt
    have hmul := fun z => mulAt_updAt K A k a i z
    by_cases hlt : i.val < k.val
    · rw [(hmul (A.smul c x)).1 hlt, (hmul x).1 hlt, f.map_smul_at]
    · by_cases heq : i.val = k.val
      · rw [(hmul (A.smul c x)).2.1 heq, (hmul x).2.1 heq, ← A.smul_mul_assoc, f.map_smul_at]
      · by_cases heq1 : i.val = k.val + 1
        · rw [(hmul (A.smul c x)).2.2.1 heq1, (hmul x).2.2.1 heq1, ← A.mul_smul_comm, f.map_smul_at]
        · have hgt : k.val + 1 < i.val := by omega
          rw [(hmul (A.smul c x)).2.2.2 hgt, (hmul x).2.2.2 hgt, f.map_smul_at]
  have h3 : (altSign K V (n + 1) (linComp K V (f.fn (initVec (updAt a i (A.smul c x)))) (ρ.act (updAt a i (A.smul c x) (Fin.last n))))).toFun v =
      V.smul c ((altSign K V (n + 1) (linComp K V (f.fn (initVec (updAt a i x))) (ρ.act (updAt a i x (Fin.last n))))).toFun v) := by
    rw [altSign_toFun, altSign_toFun]
    have halt : ∀ (d : Nat) (w1 w2 : V.Carrier),
        w1 = V.smul c w2 → altSignV K V d w1 = V.smul c (altSignV K V d w2) := by
      intro d w1 w2 hw
      induction d with
      | zero => exact hw
      | succ d ih =>
        simp only [altSignV]
        rw [ih, ← kmod_neg_smul]
    apply halt
    simp only [linComp]
    by_cases hi : i = Fin.last n
    · subst hi
      simp only [updAt_eq, initVec_updAt_last]
      rw [ρ.map_smul, (f.fn (initVec a)).map_smul]
    · have hil : Fin.last n ≠ i := Ne.symm hi
      have hne : i.val ≠ n := fun h => hi (Fin.ext (by simp [h]))
      let i' : Fin n := ⟨i.val, by have := i.isLt; omega⟩
      have hicast : i = i'.castSucc := Fin.ext rfl
      rw [updAt_ne _ _ hil, updAt_ne _ _ hil, hicast,
          initVec_updAt_castSucc, initVec_updAt_castSucc, f.map_smul_at]
  show V.add (V.add _ _) _ = V.smul c (V.add (V.add _ _) _)
  rw [h1, h2, h3, ← V.smul_add, ← V.smul_add]

def hochDiffCochain (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    {n : Nat} (f : HochCochain K A V n) : HochCochain K A V (n + 1) where
  fn := hochDiffFn K A V ρ f
  map_add_at := hochDiffFn_map_add_at K A V ρ f
  map_smul_at := hochDiffFn_map_smul_at K A V ρ f

-- Simplicial identities for hochDiff_hochDiff

lemma tailVec_mulAt_zero (K : CRing) (A : KAlg K) {n : Nat} (a : Fin (n + 2) → A.Carrier) :
    tailVec (mulAt 0 a) = tailVec (tailVec a) := by
  funext k
  simp only [tailVec, mulAt]
  have h1 : ¬ ((k.succ : Fin (n + 1)).val < (0 : Fin (n + 1)).val) := by simp
  have h2 : (k.succ : Fin (n + 1)).val ≠ (0 : Fin (n + 1)).val := by simp
  rw [if_neg h1, if_neg h2]

lemma mulAt_succ_0 (K : CRing) (A : KAlg K) {n : Nat} (a : Fin (n + 2) → A.Carrier)
    (j : Fin n) :
    mulAt j.succ a 0 = a 0 := by
  simp only [mulAt]
  rw [if_pos (by simp)]
  rfl

lemma tailVec_mulAt_succ (K : CRing) (A : KAlg K) {n : Nat} (a : Fin (n + 2) → A.Carrier)
    (j : Fin n) :
    tailVec (mulAt j.succ a) = mulAt j (tailVec a) := by
  funext k
  simp only [tailVec, mulAt]
  by_cases h1 : k.val < j.val
  · rw [if_pos (by simp only [Fin.val_succ]; omega), if_pos h1]
    rfl
  · rw [if_neg (by simp only [Fin.val_succ]; omega), if_neg h1]
    by_cases h2 : k.val = j.val
    · rw [if_pos (by simp only [Fin.val_succ]; omega), if_pos h2]
      rfl
    · rw [if_neg (by simp only [Fin.val_succ]; omega), if_neg h2]

lemma initVec_tailVec (α : Type) {n : Nat} (a : Fin (n + 2) → α) :
    initVec (tailVec a) = tailVec (initVec a) := by
  funext k; rfl

lemma initVec_mulAt_last (K : CRing) (A : KAlg K) {n : Nat} (a : Fin (n + 2) → A.Carrier) :
    initVec (mulAt (Fin.last n) a) = initVec (initVec a) := by
  funext k
  simp only [initVec, mulAt]
  rw [if_pos (by simp)]

lemma mulAt_last_last (K : CRing) (A : KAlg K) {n : Nat} (a : Fin (n + 2) → A.Carrier) :
    mulAt (Fin.last n) a (Fin.last n) = A.mul ((initVec a) (Fin.last n)) (a (Fin.last (n + 1))) := by
  simp only [mulAt, initVec]
  rw [if_neg (by simp), if_pos (by simp)]
  rfl

lemma initVec_mulAt_castSucc (K : CRing) (A : KAlg K) {n : Nat} (a : Fin (n + 2) → A.Carrier)
    (j : Fin n) :
    initVec (mulAt j.castSucc a) = mulAt j (initVec a) := by
  funext k
  simp only [initVec, mulAt]
  by_cases h1 : k.val < j.val
  · rw [if_pos (by simp only [Fin.val_castSucc]; exact h1), if_pos h1]
  · rw [if_neg (by simp only [Fin.val_castSucc]; exact h1), if_neg h1]
    by_cases h2 : k.val = j.val
    · rw [if_pos (by simp only [Fin.val_castSucc]; exact h2), if_pos h2]
      rfl
    · rw [if_neg (by simp only [Fin.val_castSucc]; exact h2), if_neg h2]
      rfl

lemma mulAt_castSucc_last (K : CRing) (A : KAlg K) {n : Nat} (a : Fin (n + 2) → A.Carrier)
    (j : Fin n) :
    mulAt j.castSucc a (Fin.last n) = a (Fin.last (n + 1)) := by
  simp only [mulAt]
  have h1 : ¬ ((Fin.last n).val < j.castSucc.val) := by simp only [Fin.val_last, Fin.val_castSucc]; omega
  have h2 : (Fin.last n).val ≠ j.castSucc.val := by simp only [Fin.val_last, Fin.val_castSucc]; omega
  rw [if_neg h1, if_neg h2]
  congr 1

lemma mulAt_mulAt_assoc (K : CRing) (A : KAlg K) {n : Nat} (a : Fin (n + 2) → A.Carrier)
    (j i : Fin n) (hle : j.val ≤ i.val) :
    mulAt j (mulAt i.succ a) = mulAt i (mulAt j.castSucc a) := by
  funext k
  simp only [mulAt]
  by_cases hkj : k.val < j.val
  · have hki : k.val < i.val := by omega
    rw [if_pos hkj, if_pos (by simp; omega), if_pos hki, if_pos (by simp; exact hkj)]
  · rw [if_neg hkj]
    by_cases hkej : k.val = j.val
    · rw [if_pos hkej]
      by_cases hij : i.val = j.val
      · have hkei : k.val = i.val := by omega
        have hki1 : ¬ (k.val < i.val) := by omega
        rw [if_neg hki1, if_pos hkei]
        have hlhs : (if k.castSucc.val < i.succ.val then a k.castSucc.castSucc
            else if k.castSucc.val = i.succ.val then A.mul (a k.castSucc.castSucc) (a k.castSucc.succ)
            else a k.castSucc.succ) = a k.castSucc.castSucc := by
          rw [if_pos (by simp; omega)]
        have hrhs : (if k.succ.val < i.succ.val then a k.succ.castSucc
            else if k.succ.val = i.succ.val then A.mul (a k.succ.castSucc) (a k.succ.succ)
            else a k.succ.succ) = A.mul (a k.succ.castSucc) (a k.succ.succ) := by
          rw [if_neg (by simp; omega), if_pos (by simp; omega)]
        have hlhs2 : (if k.castSucc.val < j.castSucc.val then a k.castSucc.castSucc
            else if k.castSucc.val = j.castSucc.val then A.mul (a k.castSucc.castSucc) (a k.castSucc.succ)
            else a k.castSucc.succ) = A.mul (a k.castSucc.castSucc) (a k.castSucc.succ) := by
          rw [if_neg (by simp; omega), if_pos (by simp; omega)]
        have hrhs2 : (if k.succ.val < j.castSucc.val then a k.succ.castSucc
            else if k.succ.val = j.castSucc.val then A.mul (a k.succ.castSucc) (a k.succ.succ)
            else a k.succ.succ) = a k.succ.succ := by
          rw [if_neg (by simp; omega), if_neg (by simp; omega)]
        rw [hlhs, hrhs, hlhs2, hrhs2, ← A.mul_assoc]
        rfl
      · have hki : k.val < i.val := by omega
        rw [if_pos hki]
        have hlhs : (if k.castSucc.val < i.succ.val then a k.castSucc.castSucc
            else if k.castSucc.val = i.succ.val then A.mul (a k.castSucc.castSucc) (a k.castSucc.succ)
            else a k.castSucc.succ) = a k.castSucc.castSucc := by
          rw [if_pos (by simp; omega)]
        have hrhs : (if k.succ.val < i.succ.val then a k.succ.castSucc
            else if k.succ.val = i.succ.val then A.mul (a k.succ.castSucc) (a k.succ.succ)
            else a k.succ.succ) = a k.succ.castSucc := by
          rw [if_pos (by simp; omega)]
        have hlhs2 : (if k.castSucc.val < j.castSucc.val then a k.castSucc.castSucc
            else if k.castSucc.val = j.castSucc.val then A.mul (a k.castSucc.castSucc) (a k.castSucc.succ)
            else a k.castSucc.succ) = A.mul (a k.castSucc.castSucc) (a k.castSucc.succ) := by
          rw [if_neg (by simp; omega), if_pos (by simp; omega)]
        rw [hlhs, hrhs, hlhs2]
        rfl
    · rw [if_neg hkej]
      by_cases hki : k.val < i.val
      · rw [if_pos hki]
        rw [if_pos (by simp; omega), if_neg (by simp; omega), if_neg (by simp; omega)]
        rfl
      · rw [if_neg hki]
        by_cases hkei : k.val = i.val
        · rw [if_pos hkei]
          have h1 : ¬ (k.succ.val < i.succ.val) := by simp; omega
          have h2 : k.succ.val = i.succ.val := by simp; omega
          have h3 : ¬ (k.castSucc.val < j.castSucc.val) := by simp; omega
          have h4 : k.castSucc.val ≠ j.castSucc.val := by simp; omega
          have h5 : ¬ (k.succ.val < j.castSucc.val) := by simp; omega
          have h6 : k.succ.val ≠ j.castSucc.val := by simp; omega
          rw [if_neg h1, if_pos h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]
          rfl
        · rw [if_neg hkei]
          rw [if_neg (by simp; omega), if_neg (by simp; omega),
              if_neg (by simp; omega), if_neg (by simp; omega)]

lemma hochDiff_hochDiff (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    {n : Nat} (f : HochCochain K A V n) :
    IsHochCocycle K A V ρ (hochDiffCochain K A V ρ f) := by
  intro a
  change hochDiffFn K A V ρ (hochDiffCochain K A V ρ f) a = linZero K V
  have hfn : ∀ b, (hochDiffCochain K A V ρ f).fn b = hochDiffFn K A V ρ f b := fun _ => rfl
  -- Expand hochDiffFn (hochDiffCochain f) a into three top-level pieces
  unfold hochDiffFn
  simp only [hfn]
  -- Piece A: ρ(a 0) ∘ df(tailVec a)
  let A1 := linComp K V (ρ.act (A.mul (a 0) (a 1))) (f.fn (tailVec (tailVec a)))
  let A2 := linSum K V (fun j : Fin n =>
    altSign K V (j.val + 1) (linComp K V (ρ.act (a 0)) (f.fn (mulAt j (tailVec a)))))
  let A3 := altSign K V (n + 1) (linComp K V (ρ.act (a 0))
    (linComp K V (f.fn (initVec (tailVec a))) (ρ.act (a (Fin.last (n + 1))))))
  have hA : linComp K V (ρ.act (a 0)) (hochDiffFn K A V ρ f (tailVec a)) =
      linAdd K V (linAdd K V A1 A2) A3 := by
    unfold hochDiffFn
    rw [linComp_add, linComp_add, linComp_linSum, altSign_comp_left]
    congr 1
    · congr 1
      · rw [← linComp_assoc, ← ρ.map_mul]; rfl
      · apply linSum_congr; intro j
        rw [altSign_comp_left]
  -- Piece B: ∑_{i : Fin (n+1)} (-1)^{i+1} df(mulAt i a)
  let B1_0 := altSign K V 1 (linComp K V (ρ.act (A.mul (a 0) (a 1))) (f.fn (tailVec (tailVec a))))
  let B1_tail := linSum K V (fun j : Fin n =>
    altSign K V (j.val + 2) (linComp K V (ρ.act (a 0)) (f.fn (mulAt j (tailVec a)))))
  let B2 := linSum K V (fun i : Fin (n + 1) =>
    linSum K V (fun j : Fin n =>
      altSign K V (i.val + j.val + 2) (f.fn (mulAt j (mulAt i a)))))
  let B3_init := linSum K V (fun j : Fin n =>
    altSign K V (j.val + n + 2) (linComp K V (f.fn (mulAt j (initVec a))) (ρ.act (a (Fin.last (n + 1))))))
  let B3_last := altSign K V (2 * n + 2)
    (linComp K V (f.fn (initVec (initVec a))) (ρ.act (A.mul ((initVec a) (Fin.last n)) (a (Fin.last (n + 1))))))
  have hB : linSum K V (fun i : Fin (n + 1) => altSign K V (i.val + 1) (hochDiffFn K A V ρ f (mulAt i a))) =
      linAdd K V (linAdd K V (linAdd K V B1_0 B1_tail) B2) (linAdd K V B3_init B3_last) := by
    have hexp : linSum K V (fun i : Fin (n + 1) => altSign K V (i.val + 1) (hochDiffFn K A V ρ f (mulAt i a))) =
        linAdd K V
          (linAdd K V
            (linSum K V (fun i : Fin (n + 1) =>
              altSign K V (i.val + 1) (linComp K V (ρ.act (mulAt i a 0)) (f.fn (tailVec (mulAt i a))))))
            (linSum K V (fun i : Fin (n + 1) =>
              linSum K V (fun j : Fin n =>
                altSign K V (i.val + j.val + 2) (f.fn (mulAt j (mulAt i a)))))))
          (linSum K V (fun i : Fin (n + 1) =>
            altSign K V (i.val + n + 2) (linComp K V (f.fn (initVec (mulAt i a))) (ρ.act (mulAt i a (Fin.last n)))))) := by
      rw [← linSum_add, ← linSum_add]
      apply linSum_congr; intro i
      unfold hochDiffFn
      rw [altSign_add, altSign_add, ← linSum_altSign]
      congr 1
      · congr 1
        apply linSum_congr; intro j
        rw [altSign_altSign]
        congr 1
        omega
      · rw [altSign_altSign]
        congr 1
        omega
    rw [hexp]
    have hB1 : linSum K V (fun i : Fin (n + 1) =>
        altSign K V (i.val + 1) (linComp K V (ρ.act (mulAt i a 0)) (f.fn (tailVec (mulAt i a))))) =
        linAdd K V B1_0 B1_tail := by
      rw [linSum_succ_head]
      have hB1_0 : altSign K V ((0 : Fin (n + 1)).val + 1)
          (linComp K V (ρ.act (mulAt 0 a 0)) (f.fn (tailVec (mulAt 0 a)))) = B1_0 := by
        simp only [Fin.val_zero, Nat.zero_add, mulAt, if_neg (Nat.lt_irrefl _), if_pos rfl, tailVec_mulAt_zero]
        rfl
      have hB1_t : linSum K V (fun j : Fin n =>
          altSign K V (j.succ.val + 1) (linComp K V (ρ.act (mulAt j.succ a 0)) (f.fn (tailVec (mulAt j.succ a))))) =
          B1_tail := by
        apply linSum_congr; intro j
        rw [mulAt_succ_0, tailVec_mulAt_succ]
        rfl
      rw [hB1_0, hB1_t]
    have hB3 : linSum K V (fun i : Fin (n + 1) =>
        altSign K V (i.val + n + 2) (linComp K V (f.fn (initVec (mulAt i a))) (ρ.act (mulAt i a (Fin.last n))))) =
        linAdd K V B3_init B3_last := by
      simp only [linSum]
      congr 1
      · apply linSum_congr; intro j
        rw [initVec_mulAt_castSucc, mulAt_castSucc_last]
        rfl
      · simp only [Fin.val_last]
        rw [initVec_mulAt_last, mulAt_last_last]
        have h2n : n + n + 2 = 2 * n + 2 := by omega
        rw [h2n]
    rw [hB1, hB3]
  -- Piece C: (-1)^{n+2} df(initVec a) ∘ ρ(a (Fin.last (n+1)))
  let C1 := altSign K V (n + 2) (linComp K V (ρ.act (a 0))
    (linComp K V (f.fn (initVec (tailVec a))) (ρ.act (a (Fin.last (n + 1))))))
  let C2 := linSum K V (fun j : Fin n =>
    altSign K V (j.val + n + 3) (linComp K V (f.fn (mulAt j (initVec a))) (ρ.act (a (Fin.last (n + 1))))))
  let C3 := altSign K V (2 * n + 3)
    (linComp K V (f.fn (initVec (initVec a))) (ρ.act (A.mul ((initVec a) (Fin.last n)) (a (Fin.last (n + 1))))))
  have hC : altSign K V (n + 2) (linComp K V (hochDiffFn K A V ρ f (initVec a)) (ρ.act (a (Fin.last (n + 1))))) =
      linAdd K V (linAdd K V C1 C2) C3 := by
    unfold hochDiffFn
    rw [linAdd_comp, linAdd_comp, altSign_add, altSign_add, linSum_linComp, ← linSum_altSign]
    have hC1 : altSign K V (n + 2) (linComp K V (linComp K V (ρ.act (initVec a 0)) (f.fn (tailVec (initVec a)))) (ρ.act (a (Fin.last (n + 1))))) = C1 := by
      have h0 : initVec a 0 = a 0 := rfl
      rw [h0, linComp_assoc, ← initVec_tailVec]
    have hC2 : linSum K V (fun j : Fin n =>
        altSign K V (n + 2) (linComp K V (altSign K V (j.val + 1) (f.fn (mulAt j (initVec a)))) (ρ.act (a (Fin.last (n + 1)))))) = C2 := by
      apply linSum_congr; intro j
      rw [altSign_comp_right, altSign_altSign]
      have hidx : n + 2 + (j.val + 1) = j.val + n + 3 := by omega
      rw [hidx]
    have hC3 : altSign K V (n + 2) (linComp K V (altSign K V (n + 1) (linComp K V (f.fn (initVec (initVec a))) (ρ.act ((initVec a) (Fin.last n))))) (ρ.act (a (Fin.last (n + 1))))) = C3 := by
      rw [altSign_comp_right, altSign_altSign, linComp_assoc, ← ρ.map_mul]
      have h2n : n + 2 + (n + 1) = 2 * n + 3 := by omega
      rw [h2n]
    rw [hC1, hC2, hC3]
  -- Now prove pairwise cancellations!
  have cancel1 : linAdd K V A1 B1_0 = linZero K V := altSign_add_succ K V 0 _
  have cancel2 : linAdd K V A2 B1_tail = linZero K V := by
    rw [← linSum_add]
    apply linSum_zero_fn; intro j
    exact altSign_add_succ K V (j.val + 1) _
  have cancel3 : linAdd K V A3 C1 = linZero K V := altSign_add_succ K V (n + 1) _
  have cancel4 : linAdd K V B3_init C2 = linZero K V := by
    rw [← linSum_add]
    apply linSum_zero_fn; intro j
    exact altSign_add_succ K V (j.val + n + 2) _
  have cancel5 : linAdd K V B3_last C3 = linZero K V := altSign_add_succ K V (2 * n + 2) _
  have cancelB2 : B2 = linZero K V := by
    let F : Fin (n + 1) → Fin n → LinEnd K V := fun i j =>
      altSign K V (i.val + j.val + 2) (f.fn (mulAt j (mulAt i a)))
    let T_lt : Fin (n + 1) → Fin n → LinEnd K V := fun i j =>
      if j.val < i.val then F i j else linZero K V
    let T_ge : Fin (n + 1) → Fin n → LinEnd K V := fun i j =>
      if i.val ≤ j.val then F i j else linZero K V
    have hsplit : B2 = linAdd K V
        (linSum K V (fun i => linSum K V (fun j => T_lt i j)))
        (linSum K V (fun i => linSum K V (fun j => T_ge i j))) := by
      change linSum K V (fun i => linSum K V (fun j => F i j)) = _
      rw [← linSum_add]
      apply linSum_congr; intro i
      rw [← linSum_add]
      apply linSum_congr; intro j
      by_cases hlt : j.val < i.val
      · have hge : ¬ (i.val ≤ j.val) := by omega
        simp only [T_lt, T_ge, if_pos hlt, if_neg hge, linAdd_zero]
      · have hge : i.val ≤ j.val := by omega
        simp only [T_lt, T_ge, if_neg hlt, if_pos hge, linZero_add]
    rw [hsplit]
    have hlt_head : linSum K V (fun i : Fin (n + 1) => linSum K V (fun j : Fin n => T_lt i j)) =
        linSum K V (fun i : Fin n => linSum K V (fun j : Fin n => T_lt i.succ j)) := by
      rw [linSum_succ_head]
      have hz : linSum K V (fun j : Fin n => T_lt 0 j) = linZero K V := by
        apply linSum_zero_fn; intro j; simp [T_lt]
      rw [hz, linZero_add]
    have hge_last : linSum K V (fun i : Fin (n + 1) => linSum K V (fun j : Fin n => T_ge i j)) =
        linSum K V (fun i : Fin n => linSum K V (fun j : Fin n => T_ge i.castSucc j)) := by
      simp only [linSum]
      have hz : linSum K V (fun j : Fin n => T_ge (Fin.last n) j) = linZero K V := by
        apply linSum_zero_fn; intro j
        have hlt : ¬ ((Fin.last n).val ≤ j.val) := by simp only [Fin.val_last]; omega
        simp only [T_ge, if_neg hlt]
      rw [hz, linAdd_zero]
    rw [hlt_head, hge_last, linSum_comm K V (fun i j => T_lt i.succ j)]
    rw [← linSum_add]
    apply linSum_zero_fn; intro j
    rw [← linSum_add]
    apply linSum_zero_fn; intro i
    by_cases hle : j.val ≤ i.val
    · have hlt : j.val < i.succ.val := by simp; omega
      have hle' : j.castSucc.val ≤ i.val := by simp; exact hle
      simp only [T_lt, T_ge, if_pos hlt, if_pos hle', F]
      rw [mulAt_mulAt_assoc K A a j i hle]
      have hidx : i.succ.val + j.val + 2 = (j.castSucc.val + i.val + 2) + 1 := by
        simp; omega
      rw [hidx]
      exact altSign_succ_add K V (j.castSucc.val + i.val + 2) _
    · have hlt : ¬ (j.val < i.succ.val) := by simp; omega
      have hle' : ¬ (j.castSucc.val ≤ i.val) := by simp only [Fin.val_castSucc]; exact hle
      simp only [T_lt, T_ge, if_neg hlt, if_neg hle', linZero_add]
  -- Assemble all cancellations
  rw [hA, hB, hC, cancelB2, linAdd_zero]
  have hsum : ∀ a1 a2 a3 b10 b1t b3i b3l c1 c2 c3 : LinEnd K V,
      linAdd K V a1 b10 = linZero K V →
      linAdd K V a2 b1t = linZero K V →
      linAdd K V a3 c1 = linZero K V →
      linAdd K V b3i c2 = linZero K V →
      linAdd K V b3l c3 = linZero K V →
      linAdd K V (linAdd K V (linAdd K V (linAdd K V a1 a2) a3) (linAdd K V (linAdd K V b10 b1t) (linAdd K V b3i b3l)))
        (linAdd K V (linAdd K V c1 c2) c3) = linZero K V := by
    intro a1 a2 a3 b10 b1t b3i b3l c1 c2 c3 e1 e2 e3 e4 e5
    have x1 : a1 = linNeg K V b10 := by
      have := (linAdd_eq_zero_iff K V b10 a1).mp (by rw [linAdd_comm]; exact e1)
      exact this
    have x2 : a2 = linNeg K V b1t := by
      have := (linAdd_eq_zero_iff K V b1t a2).mp (by rw [linAdd_comm]; exact e2)
      exact this
    have x3 : a3 = linNeg K V c1 := by
      have := (linAdd_eq_zero_iff K V c1 a3).mp (by rw [linAdd_comm]; exact e3)
      exact this
    have x4 : b3i = linNeg K V c2 := by
      have := (linAdd_eq_zero_iff K V c2 b3i).mp (by rw [linAdd_comm]; exact e4)
      exact this
    have x5 : b3l = linNeg K V c3 := by
      have := (linAdd_eq_zero_iff K V c3 b3l).mp (by rw [linAdd_comm]; exact e5)
      exact this
    rw [x1, x2, x3, x4, x5]
    apply linEnd_ext; intro v
    simp only [linAdd, linNeg, linZero]
    -- Pure abelian group cancellation in V
    have hV : ∀ u1 u2 u3 u4 u5 : V.Carrier,
        V.add (V.add (V.add (V.add (V.neg u1) (V.neg u2)) (V.neg u3))
                     (V.add (V.add u1 u2) (V.add (V.neg u4) (V.neg u5))))
              (V.add (V.add u3 u4) u5) = V.zero := by
      intro u1 u2 u3 u4 u5
      have p12 : ∀ a b : V.Carrier, V.add (V.add (V.neg a) (V.neg b)) (V.add a b) = V.zero := by
        intro a b
        rw [V.add_assoc (V.neg a), ← V.add_assoc (V.neg b),
            V.add_comm (V.neg b) a, V.add_assoc a (V.neg b) b, kmod_neg_add, kmod_add_zero, kmod_neg_add]
      rw [V.add_assoc (V.add (V.neg u1) (V.neg u2)),
          V.add_comm (V.neg u3) (V.add (V.add u1 u2) (V.add (V.neg u4) (V.neg u5))),
          ← V.add_assoc (V.add (V.neg u1) (V.neg u2)),
          ← V.add_assoc (V.add (V.neg u1) (V.neg u2)), p12 u1 u2, V.zero_add]
      rw [V.add_assoc (V.add (V.neg u4) (V.neg u5)) (V.neg u3),
          V.add_comm (V.neg u3) (V.add (V.add u3 u4) u5),
          V.add_assoc (V.add u3 u4) u5 (V.neg u3), V.add_comm u5 (V.neg u3),
          ← V.add_assoc (V.add u3 u4) (V.neg u3) u5,
          V.add_assoc u3 u4 (V.neg u3), V.add_comm u4 (V.neg u3),
          ← V.add_assoc u3 (V.neg u3) u4, V.add_neg_cancel, V.zero_add]
      exact p12 u4 u5
    exact hV _ _ _ _ _
  exact hsum A1 A2 A3 B1_0 B1_tail B3_init B3_last C1 C2 C3
    cancel1 cancel2 cancel3 cancel4 cancel5

lemma part1_lemma (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V) (n : Nat) :
    (∀ (f : HochCochain K A V n),
      ∃ df : HochCochain K A V (n + 1),
        (∀ a, df.fn a = hochDiffFn K A V ρ f a) ∧
        IsHochCocycle K A V ρ df) ∧
    (∀ (f : HochCochain K A V n),
      barToHoch K A V ρ (hochToBar K A V ρ f) = f) ∧
    (∀ (ψ : BarHom K A V ρ n),
      hochToBar K A V ρ (barToHoch K A V ρ ψ) = ψ) ∧
    (∀ (f : HochCochain K A V n) (a0 : A.Carrier) (a : Fin (n + 1) → A.Carrier) (v : V.Carrier),
      barDiffEval K A V ρ (hochToBar K A V ρ f) a0 a v =
        (ρ.act a0).toFun ((hochDiffFn K A V ρ f a).toFun v)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    exact ⟨hochDiffCochain K A V ρ f, fun _ => rfl, hochDiff_hochDiff K A V ρ f⟩
  · intro f
    apply hochCochain_ext
    intro t
    apply linEnd_ext
    intro v
    change (ρ.act A.one).toFun ((f.fn t).toFun v) = (f.fn t).toFun v
    rw [ρ.map_one]
    rfl
  · intro ψ
    cases ψ with
    | mk eval left_equiv map_add_v map_smul_v map_add_at map_smul_at =>
      simp only [hochToBar, barToHoch, BarHom.mk.injEq]
      funext a0 t v
      rw [← left_equiv a0 A.one t v, A.mul_one]
  · intro f a0 a v
    unfold barDiffEval hochDiffFn hochToBar
    simp only [linAdd, linComp]
    rw [(ρ.act a0).map_add, (ρ.act a0).map_add]
    congr 1
    · congr 1
      · rw [ρ.map_mul]; rfl
      · rw [linSum_toFun]
        have hmod : ∀ (m : Nat) (F : Fin m → V.Carrier),
            modSum K V (fun i => (ρ.act a0).toFun (F i)) =
              (ρ.act a0).toFun (modSum K V F) := by
          intro m F
          induction m with
          | zero => exact (linEnd_map_zero K V (ρ.act a0)).symm
          | succ m ih =>
            simp only [modSum]
            rw [ih (fun i => F i.castSucc), (ρ.act a0).map_add]
        have hterm : ∀ i : Fin n,
            altSignV K V (i.val + 1) ((ρ.act a0).toFun ((f.fn (mulAt i a)).toFun v)) =
              (ρ.act a0).toFun ((altSign K V (i.val + 1) (f.fn (mulAt i a))).toFun v) := by
          intro i
          rw [altSign_toFun]
          have halt : ∀ (d : Nat) (w : V.Carrier),
              altSignV K V d ((ρ.act a0).toFun w) = (ρ.act a0).toFun (altSignV K V d w) := by
            intro d w
            induction d with
            | zero => rfl
            | succ d ih =>
              simp only [altSignV]
              rw [ih, linEnd_map_neg]
          exact halt _ _
        rw [← hmod n (fun i => (altSign K V (i.val + 1) (f.fn (mulAt i a))).toFun v)]
        congr 1; funext i; exact hterm i
    · rw [altSign_toFun]
      have halt : ∀ (d : Nat) (w : V.Carrier),
          altSignV K V d ((ρ.act a0).toFun w) = (ρ.act a0).toFun (altSignV K V d w) := by
        intro d w
        induction d with
        | zero => rfl
        | succ d ih =>
          simp only [altSignV]
          rw [ih, linEnd_map_neg]
      exact halt _ _

-- Section 7: Part 2 (Degree 0)

lemma part2_lemma (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (T : HochCochain K A V 0) :
    IsHochCocycle K A V ρ T ↔
      ∀ a : A.Carrier,
        linComp K V (ρ.act a) (T.fn Fin.elim0) = linComp K V (T.fn Fin.elim0) (ρ.act a) := by
  have hdiff : ∀ (a : A.Carrier),
      hochDiffFn K A V ρ T (fun _ => a) =
        linAdd K V (linComp K V (ρ.act a) (T.fn Fin.elim0))
                   (linNeg K V (linComp K V (T.fn Fin.elim0) (ρ.act a))) := by
    intro a
    unfold hochDiffFn
    have htail : tailVec (fun _ : Fin 1 => a) = Fin.elim0 := funext (fun i => i.elim0)
    have hinit : initVec (fun _ : Fin 1 => a) = Fin.elim0 := funext (fun i => i.elim0)
    rw [htail, hinit]
    simp only [linSum, altSign]
    rw [linAdd_zero]
  constructor
  · intro hc a
    have h0 := hc (fun _ => a)
    rw [hdiff a, linSub_eq_zero_iff] at h0
    exact h0
  · intro hcomm v
    have hvec : v = (fun _ : Fin 1 => v 0) := funext (fun i => by
      have : i = 0 := Fin.ext (by omega)
      rw [this])
    rw [hvec, hdiff (v 0), linSub_eq_zero_iff]
    exact hcomm (v 0)

-- Section 8: Part 3 (Degree 1)

lemma hochDiff_deg1 (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (f : HochCochain K A V 1) (a b : A.Carrier) :
    hochDiffFn K A V ρ f (fun i => if i.val = 0 then a else b) =
      linAdd K V
        (linAdd K V
          (linComp K V (ρ.act a) (f.fn (fun _ => b)))
          (linNeg K V (f.fn (fun _ => A.mul a b))))
        (linComp K V (f.fn (fun _ => a)) (ρ.act b)) := by
  unfold hochDiffFn
  have ht : tailVec (fun i : Fin 2 => if i.val = 0 then a else b) = (fun _ => b) := by
    funext i; have hi0 : i = 0 := Fin.ext (by omega); subst hi0; rfl
  have hi : initVec (fun i : Fin 2 => if i.val = 0 then a else b) = (fun _ => a) := by
    funext i; have hi0 : i = 0 := Fin.ext (by omega); subst hi0; rfl
  have hm : mulAt 0 (fun i : Fin 2 => if i.val = 0 then a else b) = (fun _ => A.mul a b) := by
    funext i; have hi0 : i = 0 := Fin.ext (by omega); subst hi0
    simp [mulAt]
  rw [ht, hi]
  simp only [linSum, altSign, linZero_add]
  have hm0 : (fun i : Fin 1 => linNeg K V (f.fn (mulAt i (fun i : Fin 2 => if i.val = 0 then a else b)))) (Fin.last 0) =
      linNeg K V (f.fn (fun _ => A.mul a b)) := by
    change linNeg K V (f.fn (mulAt 0 (fun i : Fin 2 => if i.val = 0 then a else b))) = _
    rw [hm]
  change linAdd K V
    (linAdd K V (linComp K V (ρ.act a) (f.fn (fun _ => b)))
      (linNeg K V (f.fn (mulAt 0 (fun i : Fin 2 => if i.val = 0 then a else b)))))
    (linNeg K V (linNeg K V (linComp K V (f.fn (fun _ => a)) (ρ.act b)))) = _
  rw [hm, linNeg_neg]

lemma linAdd_sub_add_eq_zero_iff (K : CRing) (V : KMod K) (X Y Z : LinEnd K V) :
    linAdd K V (linAdd K V X (linNeg K V Y)) Z = linZero K V ↔ Y = linAdd K V X Z := by
  have h : linAdd K V (linAdd K V X (linNeg K V Y)) Z =
      linAdd K V (linAdd K V X Z) (linNeg K V Y) := by
    rw [linAdd_assoc K V, linAdd_comm K V (linNeg K V Y) Z, ← linAdd_assoc K V]
  rw [h, linSub_eq_zero_iff, eq_comm]

lemma part3_lemma (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (ρ1 : HochCochain K A V 1) :
    (IsHochCocycle K A V ρ ρ1 ↔ IsFirstOrderDef K A V ρ ρ1) ∧
    (∀ ρ1' : HochCochain K A V 1,
      IsGaugeEquiv K A V ρ ρ1 ρ1' ↔
        ∃ d : HochCochain K A V 1,
          (∀ a, d.fn a = linAdd K V (ρ1'.fn a) (linNeg K V (ρ1.fn a))) ∧
          IsHochCoboundary K A V ρ d) ∧
    (IsSplitSelfExt K A V ρ ρ1 ↔ IsHochCoboundary K A V ρ ρ1) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hc a b
      have h0 := hc (fun i => if i.val = 0 then a else b)
      rw [hochDiff_deg1, linAdd_sub_add_eq_zero_iff] at h0
      exact h0
    · intro hd v
      have hvec : v = (fun i : Fin 2 => if i.val = 0 then v 0 else v 1) := by
        funext i
        have := i.isLt
        by_cases h : i.val = 0
        · rw [if_pos h]; congr 1; exact Fin.ext h
        · rw [if_neg h]; congr 1; exact Fin.ext (by simp; omega)
      rw [hvec, hochDiff_deg1, linAdd_sub_add_eq_zero_iff]
      exact hd (v 0) (v 1)
  · intro ρ1'
    let d : HochCochain K A V 1 := hochAdd K A V ρ1' (hochNeg K A V ρ1)
    have hd : ∀ a, d.fn a = linAdd K V (ρ1'.fn a) (linNeg K V (ρ1.fn a)) := fun _ => rfl
    constructor
    · intro hg
      rcases hg with ⟨T, hT⟩
      refine ⟨d, hd, ⟨hochOfLinEnd K A V T, ?_⟩⟩
      intro a
      have ha : a = (fun _ => a 0) := funext (fun i => by congr 1; exact Fin.ext (by omega))
      rw [ha, hd (fun _ => a 0), hT (a 0)]
      unfold hochDiffFn
      have ht : tailVec (fun _ : Fin 1 => a 0) = Fin.elim0 := funext (fun i => i.elim0)
      have hi : initVec (fun _ : Fin 1 => a 0) = Fin.elim0 := funext (fun i => i.elim0)
      rw [ht, hi]
      simp only [linSum, altSign]
      rw [linAdd_zero]
      rfl
    · intro hex
      rcases hex with ⟨d', hd', ⟨g, hg⟩⟩
      refine ⟨g.fn Fin.elim0, ?_⟩
      intro a
      have hga := hg (fun _ => a)
      rw [hd' (fun _ => a)] at hga
      rw [← hga]
      unfold hochDiffFn
      have ht : tailVec (fun _ : Fin 1 => a) = Fin.elim0 := funext (fun i => i.elim0)
      have hi : initVec (fun _ : Fin 1 => a) = Fin.elim0 := funext (fun i => i.elim0)
      rw [ht, hi]
      simp only [linSum, altSign]
      rw [linAdd_zero]
  · constructor
    · intro hs
      rcases hs with ⟨s, hs⟩
      refine ⟨hochOfLinEnd K A V (linNeg K V s), ?_⟩
      intro a
      have ha : a = (fun _ => a 0) := funext (fun i => by congr 1; exact Fin.ext (by omega))
      rw [ha]
      unfold hochDiffFn
      have ht : tailVec (fun _ : Fin 1 => a 0) = Fin.elim0 := funext (fun i => i.elim0)
      have hi : initVec (fun _ : Fin 1 => a 0) = Fin.elim0 := funext (fun i => i.elim0)
      rw [ht, hi]
      simp only [linSum, altSign]
      rw [linAdd_zero]
      apply linEnd_ext; intro v
      change V.add ((ρ.act (a 0)).toFun (V.neg (s.toFun v)))
                   (V.neg (V.neg (s.toFun ((ρ.act (a 0)).toFun v)))) =
        (ρ1.fn (fun _ => a 0)).toFun v
      rw [linEnd_map_neg, kmod_neg_neg]
      have hsv := hs (a 0) v
      have h1 := congrArg (fun w => V.add (V.neg ((ρ.act (a 0)).toFun (s.toFun v))) w) hsv
      rw [← V.add_assoc, kmod_neg_add, V.zero_add] at h1
      exact h1.symm
    · intro hcb
      rcases hcb with ⟨g, hg⟩
      refine ⟨linNeg K V (g.fn Fin.elim0), ?_⟩
      intro a v
      have hga := hg (fun _ => a)
      unfold hochDiffFn at hga
      have ht : tailVec (fun _ : Fin 1 => a) = Fin.elim0 := funext (fun i => i.elim0)
      have hi : initVec (fun _ : Fin 1 => a) = Fin.elim0 := funext (fun i => i.elim0)
      rw [ht, hi] at hga
      simp only [linSum, altSign] at hga
      rw [linAdd_zero] at hga
      have hv := congrArg (fun e => e.toFun v) hga
      change V.add ((ρ.act a).toFun ((g.fn Fin.elim0).toFun v))
                   (V.neg ((g.fn Fin.elim0).toFun ((ρ.act a).toFun v))) =
        (ρ1.fn (fun _ => a)).toFun v at hv
      have hlin : (ρ.act a).toFun (V.neg ((g.fn Fin.elim0).toFun v)) =
          V.neg ((ρ.act a).toFun ((g.fn Fin.elim0).toFun v)) := linEnd_map_neg K V _ _
      change V.add ((ρ.act a).toFun (V.neg ((g.fn Fin.elim0).toFun v))) ((ρ1.fn (fun _ => a)).toFun v) =
        V.neg ((g.fn Fin.elim0).toFun ((ρ.act a).toFun v))
      rw [hlin, ← hv, ← V.add_assoc, kmod_neg_add, V.zero_add]

-- Section 9: Part 4 and Part 4c (Degree 2 Obstruction)

lemma fin1_const_updAt {α : Type} (x z : α) :
    (fun _ : Fin 1 => z) = updAt (fun _ : Fin 1 => x) 0 z := by
  funext k
  have hk : k = 0 := Fin.ext (by omega)
  rw [hk]; simp [updAt]

lemma obsFn_map_add_at (K : CRing) (A : KAlg K) (V : KMod K) (m : Nat)
    (ρs : Fin (m + 1) → HochCochain K A V 1) (a : Fin 2 → A.Carrier) (i : Fin 2)
    (x y : A.Carrier) :
    obsFn K A V m ρs (updAt a i (A.add x y)) =
      linAdd K V (obsFn K A V m ρs (updAt a i x)) (obsFn K A V m ρs (updAt a i y)) := by
  unfold obsFn
  rw [← linSum_add]
  apply linSum_congr; intro j
  by_cases hi : i = 0
  · subst hi
    have h0 : ∀ z, updAt a 0 z 0 = z := fun z => rfl
    have h1 : ∀ z, updAt a 0 z 1 = a 1 := fun z => rfl
    rw [h0, h0, h0, h1, h1, h1]
    rw [fin1_const_updAt x (A.add x y), (ρs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).map_add_at,
        ← fin1_const_updAt x x, ← fin1_const_updAt x y, linAdd_comp]
  · have hi1 : i = 1 := Fin.ext (by have := i.isLt; have : i.val ≠ 0 := fun hv => hi (Fin.ext hv); omega)
    subst hi1
    have h0 : ∀ z, updAt a 1 z 0 = a 0 := fun z => rfl
    have h1 : ∀ z, updAt a 1 z 1 = z := fun z => rfl
    rw [h0, h0, h0, h1, h1, h1]
    rw [fin1_const_updAt x (A.add x y),
        (ρs ⟨m - j.val, Nat.lt_succ_of_le (Nat.sub_le m j.val)⟩).map_add_at,
        ← fin1_const_updAt x x, ← fin1_const_updAt x y, linComp_add]

lemma obsFn_map_smul_at (K : CRing) (A : KAlg K) (V : KMod K) (m : Nat)
    (ρs : Fin (m + 1) → HochCochain K A V 1) (a : Fin 2 → A.Carrier) (i : Fin 2)
    (c : K.Carrier) (x : A.Carrier) (v : V.Carrier) :
    (obsFn K A V m ρs (updAt a i (A.smul c x))).toFun v =
      V.smul c ((obsFn K A V m ρs (updAt a i x)).toFun v) := by
  unfold obsFn
  rw [linSum_toFun, linSum_toFun]
  have hsm : ∀ (p : Nat) (F1 F2 : Fin p → V.Carrier),
      (∀ k, F1 k = V.smul c (F2 k)) → modSum K V F1 = V.smul c (modSum K V F2) := by
    intro p F1 F2 hF
    induction p with
    | zero => exact (kmod_smul_zero K V c).symm
    | succ p ih =>
      simp only [modSum]
      rw [ih (fun k => F1 k.castSucc) (fun k => F2 k.castSucc) (fun k => hF k.castSucc),
          hF (Fin.last p), V.smul_add]
  apply hsm; intro j
  simp only [linComp]
  by_cases hi : i = 0
  · subst hi
    have h0 : ∀ z, updAt a 0 z 0 = z := fun z => rfl
    have h1 : ∀ z, updAt a 0 z 1 = a 1 := fun z => rfl
    rw [h0, h0, h1, h1]
    rw [fin1_const_updAt x (A.smul c x), (ρs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).map_smul_at,
        ← fin1_const_updAt x x]
  · have hi1 : i = 1 := Fin.ext (by have := i.isLt; have : i.val ≠ 0 := fun hv => hi (Fin.ext hv); omega)
    subst hi1
    have h0 : ∀ z, updAt a 1 z 0 = a 0 := fun z => rfl
    have h1 : ∀ z, updAt a 1 z 1 = z := fun z => rfl
    rw [h0, h0, h1, h1]
    rw [fin1_const_updAt x (A.smul c x),
        (ρs ⟨m - j.val, Nat.lt_succ_of_le (Nat.sub_le m j.val)⟩).map_smul_at,
        ← fin1_const_updAt x x,
        ((ρs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).fn (fun _ => a 0)).map_smul]

def obsCochain (K : CRing) (A : KAlg K) (V : KMod K) (m : Nat)
    (ρs : Fin (m + 1) → HochCochain K A V 1) : HochCochain K A V 2 where
  fn := obsFn K A V m ρs
  map_add_at := obsFn_map_add_at K A V m ρs
  map_smul_at := obsFn_map_smul_at K A V m ρs

lemma hochDiff_deg2 (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (f : HochCochain K A V 2) (a : Fin 3 → A.Carrier) :
    hochDiffFn K A V ρ f a =
      linAdd K V
        (linAdd K V
          (linComp K V (ρ.act (a 0)) (f.fn (fun i => if i.val = 0 then a 1 else a 2)))
          (linNeg K V (f.fn (fun i => if i.val = 0 then A.mul (a 0) (a 1) else a 2))))
        (linAdd K V
          (f.fn (fun i => if i.val = 0 then a 0 else A.mul (a 1) (a 2)))
          (linNeg K V (linComp K V (f.fn (fun i => if i.val = 0 then a 0 else a 1)) (ρ.act (a 2))))) := by
  unfold hochDiffFn
  have ht : tailVec a = (fun i : Fin 2 => if i.val = 0 then a 1 else a 2) := by
    funext i
    have := i.isLt
    by_cases h : i.val = 0
    · rw [if_pos h]; change a i.succ = a 1; congr 1; exact Fin.ext (by simp [h])
    · rw [if_neg h]; change a i.succ = a 2; congr 1; exact Fin.ext (by simp; omega)
  have hi : initVec a = (fun i : Fin 2 => if i.val = 0 then a 0 else a 1) := by
    funext i
    have := i.isLt
    by_cases h : i.val = 0
    · rw [if_pos h]; change a i.castSucc = a 0; congr 1; exact Fin.ext (by simp [h])
    · rw [if_neg h]; change a i.castSucc = a 1; congr 1; exact Fin.ext (by simp; omega)
  have hm0 : mulAt 0 a = (fun i : Fin 2 => if i.val = 0 then A.mul (a 0) (a 1) else a 2) := by
    funext i
    simp only [mulAt]
    have hlt : ¬ (i.val < (0 : Fin 2).val) := by simp
    rw [if_neg hlt]
    by_cases h : i.val = 0
    · have heq : i.val = (0 : Fin 2).val := by simp [h]
      rw [if_pos heq, if_pos h]
      have h0 : i.castSucc = 0 := Fin.ext (by simp [h])
      have h1 : i.succ = 1 := Fin.ext (by simp [h])
      rw [h0, h1]
    · have hne : i.val ≠ (0 : Fin 2).val := by simp [h]
      rw [if_neg hne, if_neg h]
      have h2 : i.succ = 2 := Fin.ext (by have := i.isLt; simp; omega)
      rw [h2]
  have hm1 : mulAt 1 a = (fun i : Fin 2 => if i.val = 0 then a 0 else A.mul (a 1) (a 2)) := by
    funext i
    simp only [mulAt]
    by_cases h : i.val = 0
    · have hlt : i.val < (1 : Fin 2).val := by simp [h]
      rw [if_pos hlt, if_pos h]
      have h0 : i.castSucc = 0 := Fin.ext (by simp [h])
      rw [h0]
    · have hnlt : ¬ (i.val < (1 : Fin 2).val) := by have := i.isLt; simp; omega
      have heq : i.val = (1 : Fin 2).val := by have := i.isLt; simp; omega
      rw [if_neg hnlt, if_pos heq, if_neg h]
      have h1 : i.castSucc = 1 := Fin.ext (by have := i.isLt; simp; omega)
      have h2 : i.succ = 2 := Fin.ext (by have := i.isLt; simp; omega)
      rw [h1, h2]
  rw [ht, hi]
  simp only [linSum, altSign, linZero_add]
  have hf0 : (fun i : Fin 2 => altSign K V (i.val + 1) (f.fn (mulAt i a))) (0 : Fin 2) =
      linNeg K V (f.fn (mulAt 0 a)) := rfl
  have hf1 : (fun i : Fin 2 => altSign K V (i.val + 1) (f.fn (mulAt i a))) (Fin.last 1) =
      linNeg K V (linNeg K V (f.fn (mulAt 1 a))) := rfl
  change linAdd K V
    (linAdd K V (linComp K V (ρ.act (a 0)) (f.fn (fun i => if i.val = 0 then a 1 else a 2)))
      (linAdd K V (linNeg K V (f.fn (mulAt 0 a))) (linNeg K V (linNeg K V (f.fn (mulAt 1 a))))))
    (linNeg K V (linNeg K V (linNeg K V (linComp K V (f.fn (fun i => if i.val = 0 then a 0 else a 1)) (ρ.act (a 2)))))) = _
  rw [hm0, hm1, linNeg_neg, linNeg_neg]
  rw [← linAdd_assoc K V (linComp K V (ρ.act (a 0)) _), linAdd_assoc K V]

lemma part4_cocycle (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1)
    (hdef : IsOrderMDef K A V ρ m ρs) :
    IsHochCocycle K A V ρ (obsCochain K A V m ρs) := by
  intro a
  rw [hochDiff_deg2]
  let x := a 0
  let y := a 1
  let z := a 2
  let R : Nat → A.Carrier → LinEnd K V := fun k u =>
    if h : k ≤ m then (ρs ⟨k, Nat.lt_succ_of_le h⟩).fn (fun _ => u) else linZero K V
  have hR0 : ∀ u, R 0 u = ρ.act u := fun u => by
    simp only [R, dif_pos (Nat.zero_le m)]
    exact hdef.1 u
  have hRmul : ∀ k u v, k ≤ m →
      R k (A.mul u v) = linSum K V (fun j : Fin (k + 1) => linComp K V (R j.val u) (R (k - j.val) v)) := by
    intro k u v hk
    simp only [R, dif_pos hk]
    rw [hdef.2 ⟨k, Nat.lt_succ_of_le hk⟩ u v]
    apply linSum_congr; intro j
    have hj1 : j.val ≤ m := Nat.le_trans (Nat.lt_succ_iff.mp j.isLt) hk
    have hj2 : k - j.val ≤ m := Nat.le_trans (Nat.sub_le k j.val) hk
    simp only [dif_pos hj1, dif_pos hj2]
  have hobs : ∀ u v, obsFn K A V m ρs (fun i => if i.val = 0 then u else v) =
      linSum K V (fun j : Fin m => linComp K V (R (j.val + 1) u) (R (m - j.val) v)) := by
    intro u v
    unfold obsFn
    apply linSum_congr; intro j
    have hj1 : j.val + 1 ≤ m := j.isLt
    have hj2 : m - j.val ≤ m := Nat.sub_le m j.val
    simp only [R, dif_pos hj1, dif_pos hj2]
    rfl
  let T : Nat → Nat → Nat → LinEnd K V := fun p q r =>
    linComp K V (R p x) (linComp K V (R q y) (R r z))
  -- Term 1: ρ(x) ∘ obs(y, z)
  have hT1 : linComp K V (ρ.act x) ((obsCochain K A V m ρs).fn (fun i => if i.val = 0 then y else z)) =
      linSum K V (fun j : Fin m => T 0 (j.val + 1) (m - j.val)) := by
    change linComp K V (ρ.act x) (obsFn K A V m ρs (fun i => if i.val = 0 then y else z)) = _
    rw [hobs y z, linComp_linSum]
    apply linSum_congr; intro j
    rw [← hR0 x]
  -- Term 4: obs(x, y) ∘ ρ(z)
  have hT4 : linComp K V ((obsCochain K A V m ρs).fn (fun i => if i.val = 0 then x else y)) (ρ.act z) =
      linSum K V (fun p : Fin m => T (p.val + 1) (m - p.val) 0) := by
    change linComp K V (obsFn K A V m ρs (fun i => if i.val = 0 then x else y)) (ρ.act z) = _
    rw [hobs x y, linSum_linComp]
    apply linSum_congr; intro p
    rw [← hR0 z, linComp_assoc]
  -- Term 2: obs(xy, z)
  let S2 : LinEnd K V := linSum K V (fun j : Fin m =>
    linSum K V (fun p : Fin m => if p.val ≤ j.val then T (p.val + 1) (j.val - p.val) (m - j.val) else linZero K V))
  have hT2 : (obsCochain K A V m ρs).fn (fun i => if i.val = 0 then A.mul x y else z) =
      linAdd K V
        (linSum K V (fun j : Fin m => T 0 (j.val + 1) (m - j.val)))
        S2 := by
    change obsFn K A V m ρs (fun i => if i.val = 0 then A.mul x y else z) = _
    rw [hobs (A.mul x y) z]
    have hsplit : linSum K V (fun j : Fin m => linComp K V (R (j.val + 1) (A.mul x y)) (R (m - j.val) z)) =
        linAdd K V
          (linSum K V (fun j : Fin m => T 0 (j.val + 1) (m - j.val)))
          (linSum K V (fun j : Fin m =>
            linSum K V (fun p : Fin (j.val + 1) => T (p.val + 1) (j.val - p.val) (m - j.val)))) := by
      rw [← linSum_add]
      apply linSum_congr; intro j
      rw [hRmul (j.val + 1) x y j.isLt, linSum_linComp, linSum_succ_head]
      congr 1
      apply linSum_congr; intro p
      rw [linComp_assoc]
      have hsub : j.val + 1 - p.succ.val = j.val - p.val := by simp
      rw [hsub]
      rfl
    rw [hsplit]
    congr 1
    apply linSum_congr; intro j
    have hpref := (linSum_prefix_eq K V (j.val + 1) j.isLt (fun p => T (p + 1) (j.val - p) (m - j.val))).symm
    rw [hpref]
    apply linSum_congr; intro p
    by_cases hp : p.val ≤ j.val
    · rw [if_pos (by omega), if_pos hp]
    · rw [if_neg (by omega), if_neg hp]
  -- Term 3: obs(x, yz)
  let S3 : LinEnd K V := linSum K V (fun p : Fin m =>
    linSum K V (fun q : Fin m => if p.val + q.val < m then T (p.val + 1) q.val (m - p.val - q.val) else linZero K V))
  have hT3 : (obsCochain K A V m ρs).fn (fun i => if i.val = 0 then x else A.mul y z) =
      linAdd K V S3 (linSum K V (fun p : Fin m => T (p.val + 1) (m - p.val) 0)) := by
    change obsFn K A V m ρs (fun i => if i.val = 0 then x else A.mul y z) = _
    rw [hobs x (A.mul y z)]
    have hsplit : linSum K V (fun p : Fin m => linComp K V (R (p.val + 1) x) (R (m - p.val) (A.mul y z))) =
        linAdd K V
          (linSum K V (fun p : Fin m =>
            linSum K V (fun q : Fin (m - p.val) => T (p.val + 1) q.val (m - p.val - q.val))))
          (linSum K V (fun p : Fin m => T (p.val + 1) (m - p.val) 0)) := by
      rw [← linSum_add]
      apply linSum_congr; intro p
      rw [hRmul (m - p.val) y z (Nat.sub_le m p.val), linSum_succ_last, linComp_add, linComp_linSum]
      congr 1
      simp only [Fin.val_last, Nat.sub_self]
      rfl
    rw [hsplit]
    congr 1
    apply linSum_congr; intro p
    have hpref := (linSum_prefix_eq K V (m - p.val) (Nat.sub_le m p.val)
      (fun q => T (p.val + 1) q (m - p.val - q))).symm
    rw [hpref]
    apply linSum_congr; intro q
    by_cases hq : p.val + q.val < m
    · rw [if_pos (by omega), if_pos hq]
    · rw [if_neg (by omega), if_neg hq]
  -- Show S2 = S3 via linSum_comm + linSum_shift_sub!
  have hS23 : S2 = S3 := by
    dsimp only [S2, S3]
    rw [linSum_comm]
    apply linSum_congr; intro p
    have hsh := linSum_shift_sub K V p.val p.isLt (fun q => T (p.val + 1) q (m - p.val - q))
    have hmatch : (fun j : Fin m => if p.val ≤ j.val then T (p.val + 1) (j.val - p.val) (m - j.val) else linZero K V) =
        (fun j : Fin m => if p.val ≤ j.val then T (p.val + 1) (j.val - p.val) (m - p.val - (j.val - p.val)) else linZero K V) := by
      funext j
      by_cases hp : p.val ≤ j.val
      · rw [if_pos hp, if_pos hp]
        have hsub : m - p.val - (j.val - p.val) = m - j.val := by omega
        rw [hsub]
      · rw [if_neg hp, if_neg hp]
    rw [hmatch, hsh]
  rw [hT1, hT2, hT3, hT4, hS23, linNeg_add_distrib]
  -- Pure cancellation: (T1 + (-T1 + -S3)) + ((S3 + T4) + -T4) = 0
  have h1 : linAdd K V
      (linAdd K V (linSum K V (fun j : Fin m => T 0 (j.val + 1) (m - j.val)))
        (linAdd K V (linNeg K V (linSum K V (fun j : Fin m => T 0 (j.val + 1) (m - j.val)))) (linNeg K V S3)))
      (linAdd K V (linAdd K V S3 (linSum K V (fun p : Fin m => T (p.val + 1) (m - p.val) 0)))
        (linNeg K V (linSum K V (fun p : Fin m => T (p.val + 1) (m - p.val) 0)))) =
      linZero K V := by
    rw [← linAdd_assoc K V (linSum K V (fun j : Fin m => T 0 (j.val + 1) (m - j.val))),
        linAdd_neg, linZero_add]
    rw [linAdd_assoc K V S3, linAdd_neg, linAdd_zero]
    exact linNeg_add K V S3
  exact h1

lemma part4_lemma (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1)
    (hdef : IsOrderMDef K A V ρ m ρs) :
    ∃ obs : HochCochain K A V 2,
      (∀ a, obs.fn a = obsFn K A V m ρs a) ∧
      IsHochCocycle K A V ρ obs ∧
      ((∃ ρs' : Fin (m + 2) → HochCochain K A V 1,
          IsOrderMDef K A V ρ (m + 1) ρs' ∧
          ∀ k : Fin (m + 1), ρs' k.castSucc = ρs k) ↔
        IsHochCoboundary K A V ρ obs) := by
  refine ⟨obsCochain K A V m ρs, fun _ => rfl, part4_cocycle K A V ρ m ρs hdef, ?_⟩
  constructor
  · intro hlift
    rcases hlift with ⟨ρs', hdef', hrest⟩
    let g : HochCochain K A V 1 := hochNeg K A V (ρs' (Fin.last (m + 1)))
    refine ⟨g, ?_⟩
    intro a
    have ha : a = (fun i : Fin 2 => if i.val = 0 then a 0 else a 1) := by
      funext i
      have := i.isLt
      by_cases h : i.val = 0
      · rw [if_pos h]; congr 1; exact Fin.ext h
      · rw [if_neg h]; congr 1; exact Fin.ext (by simp; omega)
    rw [ha, hochDiff_deg1]
    change linAdd K V
        (linAdd K V
          (linComp K V (ρ.act (a 0)) (linNeg K V ((ρs' (Fin.last (m + 1))).fn (fun _ => a 1))))
          (linNeg K V (linNeg K V ((ρs' (Fin.last (m + 1))).fn (fun _ => A.mul (a 0) (a 1))))))
        (linComp K V (linNeg K V ((ρs' (Fin.last (m + 1))).fn (fun _ => a 0))) (ρ.act (a 1))) =
      obsFn K A V m ρs (fun i => if i.val = 0 then a 0 else a 1)
    rw [linNeg_neg, linComp_neg, linNeg_comp]
    have hmul := hdef'.2 (Fin.last (m + 1)) (a 0) (a 1)
    -- Split the sum of length m + 2 at head (j = 0) and last (j = Fin.last (m+1))
    have hsplit : (ρs' (Fin.last (m + 1))).fn (fun _ => A.mul (a 0) (a 1)) =
        linAdd K V
          (linAdd K V
            (linComp K V (ρ.act (a 0)) ((ρs' (Fin.last (m + 1))).fn (fun _ => a 1)))
            (obsFn K A V m ρs (fun i => if i.val = 0 then a 0 else a 1)))
          (linComp K V ((ρs' (Fin.last (m + 1))).fn (fun _ => a 0)) (ρ.act (a 1))) := by
      rw [hmul]
      simp only [Fin.val_last]
      rw [linSum_succ_last, linSum_succ_head]
      have hfin_eq : ∀ p q : Fin (m + 2), p.val = q.val → ρs' p = ρs' q := fun p q hp =>
        congrArg ρs' (Fin.ext hp)
      have hρs'_zero : ∀ i : Fin (m + 2), i.val = 0 → ρs' i = ρs' 0 :=
        fun i hi => hfin_eq i 0 hi
      have hρs'_last : ∀ i : Fin (m + 2), i.val = m + 1 → ρs' i = ρs' (Fin.last (m + 1)) :=
        fun i hi => hfin_eq i (Fin.last (m + 1)) (by simp [hi])
      have hρs'_sub : ∀ (i : Fin (m + 2)) (k : Fin (m + 1)), i.val = k.val → ρs' i = ρs k :=
        fun i k hik => by rw [hfin_eq i k.castSucc (by simp [hik]), hrest]
      congr 1
      · congr 1
        · congr 1
          rw [hρs'_zero _ (by simp), hdef'.1 (a 0)]
        · unfold obsFn
          apply linSum_congr; intro j
          congr 1
          · rw [hρs'_sub _ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (by simp)]; simp
          · rw [hρs'_sub _ ⟨m - j.val, Nat.lt_succ_of_le (Nat.sub_le m j.val)⟩ (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)]; simp
      · congr 1
        rw [hρs'_zero _ (by simp), hdef'.1 (a 1)]
    rw [hsplit]
    apply linEnd_ext; intro v
    simp only [linAdd, linNeg]
    have hV : ∀ u1 u2 u3 : V.Carrier,
        V.add (V.add (V.neg u1) (V.add (V.add u1 u2) u3)) (V.neg u3) = u2 := by
      intro u1 u2 u3
      rw [← V.add_assoc (V.neg u1) (V.add u1 u2) u3,
          V.add_assoc _ u3 (V.neg u3), V.add_neg_cancel, kmod_add_zero,
          ← V.add_assoc, kmod_neg_add, V.zero_add]
    exact hV _ _ _
  · intro hcb
    rcases hcb with ⟨g, hg⟩
    let ρm1 : HochCochain K A V 1 := hochNeg K A V g
    let ρs' : Fin (m + 2) → HochCochain K A V 1 := fun k =>
      if hk : k.val < m + 1 then ρs ⟨k.val, hk⟩ else ρm1
    have hrest : ∀ k : Fin (m + 1), ρs' k.castSucc = ρs k := by
      intro k
      simp only [ρs', Fin.val_castSucc, dif_pos k.isLt]
    have hlast : ρs' (Fin.last (m + 1)) = ρm1 := by
      simp only [ρs', Fin.val_last, dif_neg (Nat.lt_irrefl (m + 1))]
    refine ⟨ρs', ⟨?_, ?_⟩, hrest⟩
    · intro a
      have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := Fin.ext rfl
      rw [h0, hrest 0]
      exact hdef.1 a
    · intro k a b
      by_cases hk : k.val < m + 1
      · let k' : Fin (m + 1) := ⟨k.val, hk⟩
        have hkk : k = k'.castSucc := Fin.ext rfl
        rw [hkk, hrest k', hdef.2 k' a b]
        apply linSum_congr; intro j
        have hj1 : j.val < m + 1 := Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ (by simp [k']; exact hk))
        have hj2 : k'.val - j.val < m + 1 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk
        have hc1 : (⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩ : Fin (m + 2)) =
            (⟨j.val, hj1⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
        have hc2 : (⟨k'.castSucc.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin (m + 2)) =
            (⟨k'.val - j.val, hj2⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
        rw [hc1, hc2, hrest, hrest]
      · have hkeq : k = Fin.last (m + 1) := Fin.ext (by have := k.isLt; simp; omega)
        rw [hkeq, hlast]
        have hga := hg (fun i => if i.val = 0 then a else b)
        change hochDiffFn K A V ρ g (fun i => if i.val = 0 then a else b) =
            obsFn K A V m ρs (fun i => if i.val = 0 then a else b) at hga
        rw [hochDiff_deg1] at hga
        have hmul : (hochNeg K A V g).fn (fun _ => A.mul a b) =
            linAdd K V
              (linAdd K V
                (linComp K V (ρ.act a) ((hochNeg K A V g).fn (fun _ => b)))
                (obsFn K A V m ρs (fun i => if i.val = 0 then a else b)))
              (linComp K V ((hochNeg K A V g).fn (fun _ => a)) (ρ.act b)) := by
          change linNeg K V (g.fn (fun _ => A.mul a b)) = _
          apply linEnd_ext; intro v
          have hgv := congrArg (fun e => e.toFun v) hga
          change V.add (V.add ((ρ.act a).toFun ((g.fn (fun _ => b)).toFun v))
                              (V.neg ((g.fn (fun _ => A.mul a b)).toFun v)))
                       ((g.fn (fun _ => a)).toFun ((ρ.act b).toFun v)) =
            (obsFn K A V m ρs (fun i => if i.val = 0 then a else b)).toFun v at hgv
          change V.neg ((g.fn (fun _ => A.mul a b)).toFun v) =
            V.add (V.add ((ρ.act a).toFun (V.neg ((g.fn (fun _ => b)).toFun v)))
                         ((obsFn K A V m ρs (fun i => if i.val = 0 then a else b)).toFun v))
                  (V.neg ((g.fn (fun _ => a)).toFun ((ρ.act b).toFun v)))
          rw [linEnd_map_neg, ← hgv]
          have hV : ∀ u1 u2 u3 : V.Carrier,
              u2 = V.add (V.add (V.neg u1) (V.add (V.add u1 u2) u3)) (V.neg u3) := by
            intro u1 u2 u3
            rw [← V.add_assoc (V.neg u1) (V.add u1 u2) u3,
                V.add_assoc _ u3 (V.neg u3), V.add_neg_cancel, kmod_add_zero,
                ← V.add_assoc, kmod_neg_add, V.zero_add]
          exact hV _ _ _
        change ρm1.fn (fun _ => A.mul a b) = _
        rw [hmul]
        simp only [Fin.val_last]
        rw [linSum_succ_last, linSum_succ_head]
        have hfin_eq : ∀ p q : Fin (m + 2), p.val = q.val → ρs' p = ρs' q := fun p q hp =>
          congrArg ρs' (Fin.ext hp)
        have hρs'_sub : ∀ (i : Fin (m + 2)) (k : Fin (m + 1)), i.val = k.val → ρs' i = ρs k :=
          fun i k hik => by rw [hfin_eq i k.castSucc (by simp [hik]), hrest]
        have hρs'_last : ∀ (i : Fin (m + 2)), i.val = m + 1 → ρs' i = ρm1 :=
          fun i hi => by rw [hfin_eq i (Fin.last (m + 1)) (by simp [hi]), hlast]
        congr 1
        · congr 1
          · congr 1
            · rw [hρs'_sub _ 0 rfl, hdef.1 a]
            · rw [hρs'_last _ rfl]
          · unfold obsFn
            apply linSum_congr; intro j
            congr 1
            · rw [hρs'_sub _ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ rfl]; simp
            · rw [hρs'_sub _ ⟨m - j.val, Nat.lt_succ_of_le (Nat.sub_le m j.val)⟩ (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)]; simp
        · congr 1
          · rw [hρs'_last _ (by simp)]
          · rw [hρs'_sub _ 0 (by simp), hdef.1 b]



lemma linAdd_four_swap (K : CRing) (V : KMod K) (a b c d : LinEnd K V) :
    linAdd K V (linAdd K V a b) (linAdd K V c d) =
      linAdd K V (linAdd K V a c) (linAdd K V b d) := by
  rw [linAdd_assoc K V a b, ← linAdd_assoc K V b c d, linAdd_comm K V b c,
      linAdd_assoc K V c b d, ← linAdd_assoc K V a c]

lemma part4c_lemma (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (ρ1 ρ1' : HochCochain K A V 1)
    (h1 : IsFirstOrderDef K A V ρ ρ1)
    (h1' : IsFirstOrderDef K A V ρ ρ1')
    (hg : IsGaugeEquiv K A V ρ ρ1 ρ1') :
    ∃ dObs : HochCochain K A V 2,
      (∀ a, dObs.fn a =
        linAdd K V
          (linComp K V (ρ1'.fn (fun _ => a 0)) (ρ1'.fn (fun _ => a 1)))
          (linNeg K V (linComp K V (ρ1.fn (fun _ => a 0)) (ρ1.fn (fun _ => a 1))))) ∧
      IsHochCoboundary K A V ρ dObs := by
  let dObs : HochCochain K A V 2 := {
    fn := fun a =>
      linAdd K V
        (linComp K V (ρ1'.fn (fun _ => a 0)) (ρ1'.fn (fun _ => a 1)))
        (linNeg K V (linComp K V (ρ1.fn (fun _ => a 0)) (ρ1.fn (fun _ => a 1))))
    map_add_at := fun a i x y => by
      by_cases hi : i = 0
      · subst hi
        have h0 : ∀ z, updAt a 0 z 0 = z := fun z => rfl
        have h1_ : ∀ z, updAt a 0 z 1 = a 1 := fun z => rfl
        rw [h0, h0, h0, h1_, h1_, h1_]
        rw [fin1_const_updAt x (A.add x y), ρ1'.map_add_at, ρ1.map_add_at,
            ← fin1_const_updAt x x, ← fin1_const_updAt x y,
            linAdd_comp, linAdd_comp, linNeg_add_distrib]
        exact linAdd_four_swap K V _ _ _ _
      · have hi1 : i = 1 := Fin.ext (by have := i.isLt; have : i.val ≠ 0 := fun hv => hi (Fin.ext hv); omega)
        subst hi1
        have h0 : ∀ z, updAt a 1 z 0 = a 0 := fun z => rfl
        have h1_ : ∀ z, updAt a 1 z 1 = z := fun z => rfl
        rw [h0, h0, h0, h1_, h1_, h1_]
        rw [fin1_const_updAt x (A.add x y), ρ1'.map_add_at, ρ1.map_add_at,
            ← fin1_const_updAt x x, ← fin1_const_updAt x y,
            linComp_add, linComp_add, linNeg_add_distrib]
        exact linAdd_four_swap K V _ _ _ _
    map_smul_at := fun a i c x v => by
      change V.add _ (V.neg _) = V.smul c (V.add _ (V.neg _))
      by_cases hi : i = 0
      · subst hi
        have h0 : ∀ z, updAt a 0 z 0 = z := fun z => rfl
        have h1_ : ∀ z, updAt a 0 z 1 = a 1 := fun z => rfl
        simp only [linComp]
        rw [h0, h0, h1_, h1_]
        rw [fin1_const_updAt x (A.smul c x), ρ1'.map_smul_at, ρ1.map_smul_at,
            ← fin1_const_updAt x x, kmod_neg_smul, ← V.smul_add]
      · have hi1 : i = 1 := Fin.ext (by have := i.isLt; have : i.val ≠ 0 := fun hv => hi (Fin.ext hv); omega)
        subst hi1
        have h0 : ∀ z, updAt a 1 z 0 = a 0 := fun z => rfl
        have h1_ : ∀ z, updAt a 1 z 1 = z := fun z => rfl
        simp only [linComp]
        rw [h0, h0, h1_, h1_]
        rw [fin1_const_updAt x (A.smul c x), ρ1'.map_smul_at, ρ1.map_smul_at,
            ← fin1_const_updAt x x,
            (ρ1'.fn (fun _ => a 0)).map_smul, (ρ1.fn (fun _ => a 0)).map_smul,
            kmod_neg_smul, ← V.smul_add]
  }
  rcases hg with ⟨T, hT⟩
  let g : HochCochain K A V 1 := {
    fn := fun a => linAdd K V (linComp K V T (ρ1.fn a)) (linNeg K V (linComp K V (ρ1'.fn a) T))
    map_add_at := fun a i x y => by
      rw [ρ1.map_add_at, ρ1'.map_add_at, linComp_add, linAdd_comp, linNeg_add_distrib]
      exact linAdd_four_swap K V _ _ _ _
    map_smul_at := fun a i c x v => by
      change V.add (T.toFun ((ρ1.fn (updAt a i (A.smul c x))).toFun v))
                   (V.neg ((ρ1'.fn (updAt a i (A.smul c x))).toFun (T.toFun v))) =
        V.smul c (V.add (T.toFun ((ρ1.fn (updAt a i x)).toFun v))
                        (V.neg ((ρ1'.fn (updAt a i x)).toFun (T.toFun v))))
      rw [ρ1.map_smul_at, ρ1'.map_smul_at, T.map_smul, kmod_neg_smul, ← V.smul_add]
  }
  refine ⟨dObs, fun _ => rfl, ⟨g, ?_⟩⟩
  intro a
  have ha : a = (fun i : Fin 2 => if i.val = 0 then a 0 else a 1) := by
    funext i
    have := i.isLt
    by_cases h : i.val = 0
    · rw [if_pos h]; congr 1; exact Fin.ext h
    · rw [if_neg h]; congr 1; exact Fin.ext (by simp; omega)
  rw [ha, hochDiff_deg1]
  let x := a 0
  let y := a 1
  have h1xy := h1 x y
  have h1'xy := h1' x y
  have hTx := hT x
  have hTy := hT y
  apply linEnd_ext; intro v
  change V.add
      (V.add
        ((ρ.act x).toFun (V.add (T.toFun ((ρ1.fn (fun _ => y)).toFun v))
                                (V.neg ((ρ1'.fn (fun _ => y)).toFun (T.toFun v)))))
        (V.neg (V.add (T.toFun ((ρ1.fn (fun _ => A.mul x y)).toFun v))
                      (V.neg ((ρ1'.fn (fun _ => A.mul x y)).toFun (T.toFun v))))))
      (V.add (T.toFun ((ρ1.fn (fun _ => x)).toFun ((ρ.act y).toFun v)))
             (V.neg ((ρ1'.fn (fun _ => x)).toFun (T.toFun ((ρ.act y).toFun v))))) =
    V.add ((ρ1'.fn (fun _ => x)).toFun ((ρ1'.fn (fun _ => y)).toFun v))
          (V.neg ((ρ1.fn (fun _ => x)).toFun ((ρ1.fn (fun _ => y)).toFun v)))
  rw [h1xy, h1'xy]
  simp only [linAdd, linComp, linNeg]
  rw [(ρ.act x).map_add, T.map_add, linEnd_map_neg]
  rw [kmod_neg_add_distrib, kmod_neg_add_distrib, kmod_neg_neg]
  -- Extract gauge equations at y (applied to v) and at x (applied to ρ1(y) v and ρ1'(y) v)
  have hgx : ∀ w : V.Carrier,
      V.add ((ρ1'.fn (fun _ => x)).toFun w) (V.neg ((ρ1.fn (fun _ => x)).toFun w)) =
        V.add ((ρ.act x).toFun (T.toFun w)) (V.neg (T.toFun ((ρ.act x).toFun w))) := fun w =>
    congrArg (fun e => e.toFun w) hTx
  have hgy : ∀ w : V.Carrier,
      V.add ((ρ1'.fn (fun _ => y)).toFun w) (V.neg ((ρ1.fn (fun _ => y)).toFun w)) =
        V.add ((ρ.act y).toFun (T.toFun w)) (V.neg (T.toFun ((ρ.act y).toFun w))) := fun w =>
    congrArg (fun e => e.toFun w) hTy
  -- Observe ρ1'(x)(ρ1'(y) v) - ρ1(x)(ρ1(y) v) = (ρ1'(x) - ρ1(x))(ρ1(y) v) + ρ1'(x)((ρ1'(y) - ρ1(y)) v)
  have hstep1 : V.add ((ρ.act x).toFun (T.toFun ((ρ1.fn (fun _ => y)).toFun v)))
                      (V.neg (T.toFun ((ρ.act x).toFun ((ρ1.fn (fun _ => y)).toFun v)))) =
      V.add ((ρ1'.fn (fun _ => x)).toFun ((ρ1.fn (fun _ => y)).toFun v))
            (V.neg ((ρ1.fn (fun _ => x)).toFun ((ρ1.fn (fun _ => y)).toFun v))) :=
    (hgx ((ρ1.fn (fun _ => y)).toFun v)).symm
  have hstep2 : V.add ((ρ1'.fn (fun _ => x)).toFun ((ρ.act y).toFun (T.toFun v)))
                      (V.neg ((ρ1'.fn (fun _ => x)).toFun (T.toFun ((ρ.act y).toFun v)))) =
      V.add ((ρ1'.fn (fun _ => x)).toFun ((ρ1'.fn (fun _ => y)).toFun v))
            (V.neg ((ρ1'.fn (fun _ => x)).toFun ((ρ1.fn (fun _ => y)).toFun v))) := by
    rw [← linEnd_map_neg, ← (ρ1'.fn (fun _ => x)).map_add, ← hgy v,
        (ρ1'.fn (fun _ => x)).map_add, linEnd_map_neg]
  -- Simplify LHS to match hstep1 + hstep2 using pure abelian group rearrangement
  have hV : ∀ a1 a2 a3 a4 a5 a6 : V.Carrier,
      V.add (V.add (V.add a1 (V.neg a2)) (V.add (V.add (V.neg a3) (V.neg a4)) (V.add a2 a5)))
            (V.add a4 (V.neg a6)) =
      V.add (V.add a1 (V.neg a3)) (V.add a5 (V.neg a6)) := by
    intro a1 a2 a3 a4 a5 a6
    -- Cancel a2 and -a2, a4 and -a4
    rw [V.add_assoc a1 (V.neg a2), ← V.add_assoc (V.neg a2),
        V.add_comm (V.neg a2) (V.add (V.neg a3) (V.neg a4)),
        V.add_assoc (V.add (V.neg a3) (V.neg a4)) (V.neg a2) (V.add a2 a5),
        ← V.add_assoc (V.neg a2) a2 a5, kmod_neg_add, V.zero_add]
    -- Now cancel a4 and -a4
    rw [V.add_assoc a1, V.add_assoc (V.add (V.neg a3) (V.neg a4)) a5,
        V.add_comm a5 (V.add a4 (V.neg a6)),
        ← V.add_assoc (V.add (V.neg a3) (V.neg a4)),
        V.add_assoc (V.neg a3) (V.neg a4),
        ← V.add_assoc (V.neg a4) a4 (V.neg a6), kmod_neg_add, V.zero_add,
        V.add_assoc (V.neg a3) (V.neg a6) a5, V.add_comm (V.neg a6) a5,
        ← V.add_assoc a1 (V.neg a3)]
  rw [hV, hstep1, hstep2]
  -- Now (u1 - u2) + (u3 - u1) = u3 - u2
  have htel : ∀ u1 u2 u3 : V.Carrier,
      V.add (V.add u1 (V.neg u2)) (V.add u3 (V.neg u1)) = V.add u3 (V.neg u2) := by
    intro u1 u2 u3
    rw [V.add_comm u1 (V.neg u2), V.add_assoc (V.neg u2) u1,
        V.add_comm u3 (V.neg u1), ← V.add_assoc u1 (V.neg u1) u3,
        V.add_neg_cancel, V.zero_add, V.add_comm]
  exact htel _ _ _

-- Section 10: Part 5 (Separable/Semisimple Vanishing)

def consVec {α : Type} {n : Nat} (x : α) (a : Fin n → α) : Fin (n + 1) → α :=
  fun i => if h : i.val = 0 then x else a ⟨i.val - 1, by have := i.isLt; omega⟩

lemma consVec_zero {α : Type} {n : Nat} (x : α) (a : Fin n → α) :
    consVec x a 0 = x := rfl

lemma consVec_succ {α : Type} {n : Nat} (x : α) (a : Fin n → α) (j : Fin n) :
    consVec x a j.succ = a j := by
  simp only [consVec]
  rw [dif_neg (by simp)]
  rfl

lemma consVec_last {α : Type} {n : Nat} (x : α) (a : Fin (n + 1) → α) :
    consVec x a (Fin.last (n + 1)) = a (Fin.last n) := by
  simp only [consVec]
  rw [dif_neg (by simp)]
  rfl

lemma consVec_updAt_zero {α : Type} {n : Nat} (x y : α) (a : Fin n → α) :
    updAt (consVec x a) 0 y = consVec y a := by
  funext i
  by_cases h : i = 0
  · subst h; rfl
  · have hne : i.val ≠ 0 := fun hv => h (Fin.ext hv)
    simp only [updAt, consVec, if_neg h, dif_neg hne]

lemma consVec_updAt_succ {α : Type} {n : Nat} (x : α) (a : Fin n → α) (i : Fin n) (y : α) :
    consVec x (updAt a i y) = updAt (consVec x a) i.succ y := by
  funext k
  by_cases hk : k = i.succ
  · subst hk; simp [consVec, updAt]
  · simp only [updAt, if_neg hk]
    by_cases hk0 : k.val = 0
    · simp only [consVec, dif_pos hk0]
    · simp only [consVec, dif_neg hk0]
      have hne : (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin n) ≠ i := by
        intro h
        apply hk
        exact Fin.ext (by have hv := congrArg Fin.val h; simp at hv; simp; omega)
      simp [updAt, hne]

lemma tailVec_consVec {α : Type} {n : Nat} (x : α) (a : Fin n → α) :
    tailVec (consVec x a) = a := by
  funext i; exact consVec_succ x a i

lemma initVec_consVec {α : Type} {n : Nat} (x : α) (a : Fin (n + 1) → α) :
    initVec (consVec x a) = consVec x (initVec a) := by
  funext i
  simp only [initVec, consVec]
  have h' : i.castSucc.val = 0 ↔ i.val = 0 := by simp
  by_cases h : i.val = 0
  · rw [dif_pos (h'.mpr h), dif_pos h]
  · rw [dif_neg (fun c => h (h'.mp c)), dif_neg h]
    rfl

lemma mulAt_0_consVec (K : CRing) (A : KAlg K) {n : Nat} (x : A.Carrier)
    (a : Fin (n + 1) → A.Carrier) :
    mulAt 0 (consVec x a) = consVec (A.mul x (a 0)) (tailVec a) := by
  funext k
  simp only [mulAt, consVec]
  have hlt : ¬ (k.val < (0 : Fin (n + 1)).val) := by simp
  rw [if_neg hlt]
  by_cases hk : k.val = 0
  · have heq : k.val = (0 : Fin (n + 1)).val := by simp [hk]
    have hkc : k.castSucc.val = 0 := by simp [hk]
    have hks : k.succ.val ≠ 0 := by simp
    rw [if_pos heq, dif_pos hk, dif_pos hkc, dif_neg hks]
    congr 2
    exact Fin.ext hk
  · have hne : k.val ≠ (0 : Fin (n + 1)).val := by simp [hk]
    have hks : k.succ.val ≠ 0 := by simp
    rw [if_neg hne, dif_neg hk, dif_neg hks]
    simp only [tailVec]
    congr 1
    exact Fin.ext (by simp; omega)

lemma mulAt_succ_consVec (K : CRing) (A : KAlg K) {n : Nat} (x : A.Carrier)
    (a : Fin (n + 1) → A.Carrier) (j : Fin n) :
    mulAt j.succ (consVec x a) = consVec x (mulAt j a) := by
  funext k
  simp only [mulAt, consVec]
  by_cases hk0 : k.val = 0
  · have hlt : k.val < j.succ.val := by simp [hk0]
    have hkc : k.castSucc.val = 0 := by simp [hk0]
    rw [dif_pos hk0, if_pos hlt, dif_pos hkc]
  · rw [dif_neg hk0]
    have hkc : k.castSucc.val ≠ 0 := by simp [hk0]
    by_cases h1 : k.val - 1 < j.val
    · have hlt : k.val < j.succ.val := by simp; omega
      rw [if_pos hlt, if_pos h1, dif_neg hkc]
      rfl
    · have hnlt : ¬ (k.val < j.succ.val) := by simp; omega
      rw [if_neg hnlt, if_neg h1]
      by_cases h2 : k.val - 1 = j.val
      · have heq : k.val = j.succ.val := by simp; omega
        have hks : k.succ.val ≠ 0 := by simp
        rw [if_pos heq, if_pos h2, dif_neg hkc, dif_neg hks]
        congr 1
        congr 1
        exact Fin.ext (by simp; omega)
      · have hne : k.val ≠ j.succ.val := by simp; omega
        have hks : k.succ.val ≠ 0 := by simp
        rw [if_neg hne, if_neg h2, dif_neg hks]
        congr 1
        exact Fin.ext (by simp; omega)

lemma part5_lemma (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (e : SepIdempotent K A) (n : Nat) (f : HochCochain K A V (n + 1))
    (hf : IsHochCocycle K A V ρ f) :
    IsHochCoboundary K A V ρ f := by
  let g : HochCochain K A V n := {
    fn := fun a => linSum K V (fun k : Fin e.len =>
      linComp K V (ρ.act (e.u k)) (f.fn (consVec (e.v k) a)))
    map_add_at := fun a i x y => by
      rw [← linSum_add]
      apply linSum_congr; intro k
      rw [consVec_updAt_succ, consVec_updAt_succ, consVec_updAt_succ, f.map_add_at, linComp_add]
    map_smul_at := fun a i c x v => by
      rw [linSum_toFun, linSum_toFun]
      have hsm : ∀ (m : Nat) (F1 F2 : Fin m → V.Carrier),
          (∀ k, F1 k = V.smul c (F2 k)) → modSum K V F1 = V.smul c (modSum K V F2) := by
        intro m F1 F2 hF
        induction m with
        | zero => exact (kmod_smul_zero K V c).symm
        | succ m ih =>
          simp only [modSum]
          rw [ih (fun k => F1 k.castSucc) (fun k => F2 k.castSucc) (fun k => hF k.castSucc),
              hF (Fin.last m), V.smul_add]
      apply hsm; intro k
      simp only [linComp]
      rw [consVec_updAt_succ, consVec_updAt_succ, f.map_smul_at, (ρ.act (e.u k)).map_smul]
  }
  refine ⟨g, ?_⟩
  intro a
  have hsum : linSum K V (fun k : Fin e.len =>
      linComp K V (ρ.act (e.u k)) (hochDiffFn K A V ρ f (consVec (e.v k) a))) = linZero K V := by
    apply linSum_zero_fn; intro k
    rw [hf (consVec (e.v k) a), linComp_zero]
  have hexp : linSum K V (fun k : Fin e.len =>
      linComp K V (ρ.act (e.u k)) (hochDiffFn K A V ρ f (consVec (e.v k) a))) =
      linAdd K V
        (linAdd K V
          (f.fn a)
          (linNeg K V (linComp K V (ρ.act (a 0)) (g.fn (tailVec a)))))
        (linAdd K V
          (linNeg K V (linSum K V (fun j : Fin n => altSign K V (j.val + 1) (g.fn (mulAt j a)))))
          (linNeg K V (altSign K V (n + 1) (linComp K V (g.fn (initVec a)) (ρ.act (a (Fin.last n))))))) := by
    have hsplit : linSum K V (fun k : Fin e.len =>
        linComp K V (ρ.act (e.u k)) (hochDiffFn K A V ρ f (consVec (e.v k) a))) =
        linAdd K V
          (linAdd K V
            (linSum K V (fun k : Fin e.len =>
              linComp K V (linComp K V (ρ.act (e.u k)) (ρ.act (e.v k))) (f.fn a)))
            (linNeg K V (linSum K V (fun k : Fin e.len =>
              linComp K V (ρ.act (e.u k)) (f.fn (consVec (A.mul (e.v k) (a 0)) (tailVec a)))))))
          (linAdd K V
            (linNeg K V (linSum K V (fun k : Fin e.len =>
              linSum K V (fun j : Fin n =>
                altSign K V (j.val + 1) (linComp K V (ρ.act (e.u k)) (f.fn (consVec (e.v k) (mulAt j a))))))))
            (linNeg K V (linSum K V (fun k : Fin e.len =>
              altSign K V (n + 1) (linComp K V (linComp K V (ρ.act (e.u k)) (f.fn (consVec (e.v k) (initVec a)))) (ρ.act (a (Fin.last n)))))))) := by
      rw [← linSum_neg, ← linSum_neg, ← linSum_neg, ← linSum_add, ← linSum_add, ← linSum_add]
      apply linSum_congr; intro k
      unfold hochDiffFn
      rw [linComp_add, linComp_add, tailVec_consVec, consVec_zero, ← linComp_assoc,
          initVec_consVec, consVec_last, linComp_linSum, linSum_succ_head, mulAt_0_consVec,
          altSign_comp_left, linComp_assoc]
      rw [← linAdd_assoc K V (linComp K V (ρ.act (e.u k)) (linComp K V (ρ.act (e.v k)) (f.fn a)))]
      rw [linAdd_assoc K V (linAdd K V _ _)]
      congr 1
      congr 1
      · rw [← linSum_neg]
        apply linSum_congr; intro j
        rw [mulAt_succ_consVec]
        change linComp K V (ρ.act (e.u k)) (altSign K V (j.val + 2) (f.fn (consVec (e.v k) (mulAt j a)))) =
          linNeg K V (altSign K V (j.val + 1) (linComp K V (ρ.act (e.u k)) (f.fn (consVec (e.v k) (mulAt j a)))))
        rw [altSign_comp_left]
        rfl
      · rw [altSign_comp_left]
        rfl
    rw [hsplit]
    have hT1 : linSum K V (fun k : Fin e.len =>
        linComp K V (linComp K V (ρ.act (e.u k)) (ρ.act (e.v k))) (f.fn a)) = f.fn a := by
      rw [← linSum_linComp, e.mul_sum_one V ρ, linId_comp]
    have hT2 : linSum K V (fun k : Fin e.len =>
        linComp K V (ρ.act (e.u k)) (f.fn (consVec (A.mul (e.v k) (a 0)) (tailVec a)))) =
        linComp K V (ρ.act (a 0)) (g.fn (tailVec a)) := by
      let F : A.Carrier → A.Carrier → LinEnd K V := fun x y =>
        linComp K V (ρ.act x) (f.fn (consVec y (tailVec a)))
      have hF1 : ∀ x y z, F (A.add x y) z = linAdd K V (F x z) (F y z) := fun x y z => by
        dsimp only [F]; rw [ρ.map_add, linAdd_comp]
      have hF2 : ∀ x y z, F x (A.add y z) = linAdd K V (F x y) (F x z) := fun x y z => by
        dsimp only [F]
        have hadd : consVec (A.add y z) (tailVec a) = updAt (consVec y (tailVec a)) 0 (A.add y z) :=
          (consVec_updAt_zero y (A.add y z) (tailVec a)).symm
        have hy : consVec y (tailVec a) = updAt (consVec y (tailVec a)) 0 y :=
          (consVec_updAt_zero y y (tailVec a)).symm
        have hz : consVec z (tailVec a) = updAt (consVec y (tailVec a)) 0 z :=
          (consVec_updAt_zero y z (tailVec a)).symm
        rw [hadd, f.map_add_at, ← hy, ← hz, linComp_add]
      have hF3 : ∀ c x y w, (F (A.smul c x) y).toFun w = V.smul c ((F x y).toFun w) := fun c x y w => by
        dsimp only [F, linComp]; exact ρ.map_smul c x _
      have hF4 : ∀ c x y w, (F x (A.smul c y)).toFun w = V.smul c ((F x y).toFun w) := fun c x y w => by
        dsimp only [F, linComp]
        have hs : consVec (A.smul c y) (tailVec a) = updAt (consVec y (tailVec a)) 0 (A.smul c y) :=
          (consVec_updAt_zero y (A.smul c y) (tailVec a)).symm
        have hy : consVec y (tailVec a) = updAt (consVec y (tailVec a)) 0 y :=
          (consVec_updAt_zero y y (tailVec a)).symm
        rw [hs, f.map_smul_at, ← hy, (ρ.act x).map_smul]
      have hcent := e.central V (a 0) F hF1 hF2 hF3 hF4
      change linSum K V (fun k => F (e.u k) (A.mul (e.v k) (a 0))) = _
      rw [← hcent]
      change linSum K V (fun k => linComp K V (ρ.act (A.mul (a 0) (e.u k))) (f.fn (consVec (e.v k) (tailVec a)))) = _
      rw [linComp_linSum]
      apply linSum_congr; intro k
      rw [ρ.map_mul, linComp_assoc]
    have hT3 : linSum K V (fun k : Fin e.len =>
        linSum K V (fun j : Fin n =>
          altSign K V (j.val + 1) (linComp K V (ρ.act (e.u k)) (f.fn (consVec (e.v k) (mulAt j a)))))) =
        linSum K V (fun j : Fin n => altSign K V (j.val + 1) (g.fn (mulAt j a))) := by
      rw [linSum_comm]
      apply linSum_congr; intro j
      rw [linSum_altSign]
    have hT4 : linSum K V (fun k : Fin e.len =>
        altSign K V (n + 1) (linComp K V (linComp K V (ρ.act (e.u k)) (f.fn (consVec (e.v k) (initVec a)))) (ρ.act (a (Fin.last n))))) =
        altSign K V (n + 1) (linComp K V (g.fn (initVec a)) (ρ.act (a (Fin.last n)))) := by
      rw [linSum_altSign, ← linSum_linComp]
    rw [hT1, hT2, hT3, hT4]
  rw [hexp] at hsum
  have hre : ∀ F A B C : LinEnd K V,
      linAdd K V (linAdd K V F (linNeg K V A)) (linAdd K V (linNeg K V B) (linNeg K V C)) = linZero K V →
      linAdd K V (linAdd K V A B) C = F := by
    intro F A B C h
    apply linEnd_ext; intro v
    have hv := congrArg (fun e => e.toFun v) h
    change V.add (V.add (F.toFun v) (V.neg (A.toFun v)))
                 (V.add (V.neg (B.toFun v)) (V.neg (C.toFun v))) = V.zero at hv
    have hV : ∀ f0 a0 b0 c0 : V.Carrier,
        V.add (V.add f0 (V.neg a0)) (V.add (V.neg b0) (V.neg c0)) = V.zero →
        V.add (V.add a0 b0) c0 = f0 := by
      intro f0 a0 b0 c0 heq
      have h1 := congrArg (fun w => V.add w (V.add (V.add a0 b0) c0)) heq
      rw [V.zero_add] at h1
      rw [← h1]
      rw [V.add_assoc (V.add f0 (V.neg a0)),
          ← V.add_assoc (V.add (V.neg b0) (V.neg c0)) (V.add a0 b0) c0,
          V.add_comm (V.add (V.neg b0) (V.neg c0)) (V.add a0 b0),
          V.add_assoc a0 b0 (V.add (V.neg b0) (V.neg c0)),
          ← V.add_assoc b0 (V.neg b0) (V.neg c0), V.add_neg_cancel, V.zero_add,
          V.add_assoc a0 (V.neg c0) c0, kmod_neg_add, kmod_add_zero]
      rw [V.add_assoc f0 (V.neg a0) a0, kmod_neg_add, kmod_add_zero]
    exact hV _ _ _ _ hv
  exact hre (f.fn a) _ _ _ hsum

-- Section 11: Part 6 (Dual-numbers algebra witness)

lemma dualNum_mul_x_x (K : CRing) :
    (dualNumAlg K).mul (K.zero, K.one) (K.zero, K.one) = (dualNumAlg K).zero := by
  change (K.mul K.zero K.zero, K.add (K.mul K.zero K.one) (K.mul K.one K.zero)) = (K.zero, K.zero)
  rw [cring_mul_zero, cring_zero_mul, cring_mul_zero, K.zero_add]

lemma part6_lemma (K : CRing) (hK : K.one ≠ K.zero) :
    ∃ ρ1 : HochCochain K (dualNumAlg K) (selfMod K) 1,
      IsFirstOrderDef K (dualNumAlg K) (selfMod K) (dualNumAugRep K) ρ1 ∧
      ¬ IsHochCoboundary K (dualNumAlg K) (selfMod K) (dualNumAugRep K) ρ1 ∧
      ∃ obs : HochCochain K (dualNumAlg K) (selfMod K) 2,
        (∀ a, obs.fn a =
          linComp K (selfMod K) (ρ1.fn (fun _ => a 0)) (ρ1.fn (fun _ => a 1))) ∧
        IsHochCocycle K (dualNumAlg K) (selfMod K) (dualNumAugRep K) obs ∧
        ¬ IsHochCoboundary K (dualNumAlg K) (selfMod K) (dualNumAugRep K) obs := by
  let ρ1 : HochCochain K (dualNumAlg K) (selfMod K) 1 := {
    fn := fun a =>
      { toFun := fun v => K.mul (a 0).2 v
        map_add := fun x y => K.left_distrib (a 0).2 x y
        map_smul := fun c x =>
          (K.mul_assoc (a 0).2 c x).symm.trans
            ((congrArg (fun z => K.mul z x) (K.mul_comm (a 0).2 c)).trans (K.mul_assoc c (a 0).2 x)) }
    map_add_at := fun a i x y => by
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      apply linEnd_ext; intro v
      change K.mul (K.add x.2 y.2) v = K.add (K.mul x.2 v) (K.mul y.2 v)
      exact cring_right_distrib K x.2 y.2 v
    map_smul_at := fun a i c x v => by
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      change K.mul (K.mul c x.2) v = K.mul c (K.mul x.2 v)
      exact K.mul_assoc c x.2 v
  }
  have hdef1 : IsFirstOrderDef K (dualNumAlg K) (selfMod K) (dualNumAugRep K) ρ1 := by
    intro a b
    rcases a with ⟨a1, a2⟩
    rcases b with ⟨b1, b2⟩
    apply linEnd_ext; intro v
    let w : K.Carrier := v
    change K.mul (K.add (K.mul a1 b2) (K.mul a2 b1)) w =
      K.add (K.mul a1 (K.mul b2 w)) (K.mul a2 (K.mul b1 w))
    rw [cring_right_distrib, K.mul_assoc, K.mul_assoc]
  let x0 : (dualNumAlg K).Carrier := (K.zero, K.one)
  have hact : (dualNumAugRep K).act x0 = linZero K (selfMod K) := by
    apply linEnd_ext; intro w
    change K.mul K.zero w = K.zero
    exact cring_zero_mul K w
  have hncb1 : ¬ IsHochCoboundary K (dualNumAlg K) (selfMod K) (dualNumAugRep K) ρ1 := by
    intro hcb
    rcases hcb with ⟨g, hg⟩
    have hga := hg (fun _ => x0)
    unfold hochDiffFn at hga
    have ht : tailVec (fun _ : Fin 1 => x0) = Fin.elim0 := funext (fun i => i.elim0)
    have hi : initVec (fun _ : Fin 1 => x0) = Fin.elim0 := funext (fun i => i.elim0)
    rw [ht, hi, hact] at hga
    simp only [linSum, altSign, linZero_comp, linComp_zero, linZero_add, linNeg_zero] at hga
    have hv := congrArg (fun e => e.toFun K.one) hga
    change K.zero = K.mul K.one K.one at hv
    rw [K.one_mul] at hv
    exact hK hv.symm
  let ρs : Fin 2 → HochCochain K (dualNumAlg K) (selfMod K) 1 := fun k =>
    if k.val = 0 then
      { fn := fun a => (dualNumAugRep K).act (a 0)
        map_add_at := fun a i x y => by
          have hi : i = 0 := Fin.ext (by omega); subst hi
          exact (dualNumAugRep K).map_add x y
        map_smul_at := fun a i c x v => by
          have hi : i = 0 := Fin.ext (by omega); subst hi
          exact (dualNumAugRep K).map_smul c x v }
    else ρ1
  have hdef_m1 : IsOrderMDef K (dualNumAlg K) (selfMod K) (dualNumAugRep K) 1 ρs := by
    refine ⟨fun a => rfl, ?_⟩
    intro k a b
    by_cases hk : k.val = 0
    · have hk0 : k = 0 := Fin.ext hk
      subst hk0
      simp only [Fin.val_zero, Nat.zero_add, linSum, linZero_add]
      change (dualNumAugRep K).act ((dualNumAlg K).mul a b) =
        linComp K (selfMod K) ((dualNumAugRep K).act a) ((dualNumAugRep K).act b)
      exact (dualNumAugRep K).map_mul a b
    · have hk1 : k = 1 := Fin.ext (by have := k.isLt; simp; omega)
      subst hk1
      simp only [linSum, linZero_add]
      change ρ1.fn (fun _ => (dualNumAlg K).mul a b) =
        linAdd K (selfMod K)
          (linComp K (selfMod K) ((dualNumAugRep K).act a) (ρ1.fn (fun _ => b)))
          (linComp K (selfMod K) (ρ1.fn (fun _ => a)) ((dualNumAugRep K).act b))
      exact hdef1 a b
  let obs := obsCochain K (dualNumAlg K) (selfMod K) 1 ρs
  have hobs_eq : ∀ a, obs.fn a =
      linComp K (selfMod K) (ρ1.fn (fun _ => a 0)) (ρ1.fn (fun _ => a 1)) := by
    intro a
    change obsFn K (dualNumAlg K) (selfMod K) 1 ρs a = _
    unfold obsFn
    simp only [linSum, linZero_add]
    rfl
  have hobs_cyc : IsHochCocycle K (dualNumAlg K) (selfMod K) (dualNumAugRep K) obs :=
    part4_cocycle K (dualNumAlg K) (selfMod K) (dualNumAugRep K) 1 ρs hdef_m1
  have hobs_ncb : ¬ IsHochCoboundary K (dualNumAlg K) (selfMod K) (dualNumAugRep K) obs := by
    intro hcb
    rcases hcb with ⟨g, hg⟩
    have hga : hochDiffFn K (dualNumAlg K) (selfMod K) (dualNumAugRep K) g (fun _ : Fin 2 => x0) =
        obs.fn (fun _ : Fin 2 => x0) := hg (fun _ : Fin 2 => x0)
    rw [hobs_eq (fun _ : Fin 2 => x0)] at hga
    have hmul0 : (fun _ : Fin 1 => (dualNumAlg K).mul x0 x0) =
        updAt (fun _ : Fin 1 => (dualNumAlg K).zero) 0 (dualNumAlg K).zero := by
      funext i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      exact dualNum_mul_x_x K
    have hg0 : g.fn (fun _ : Fin 1 => (dualNumAlg K).mul x0 x0) =
        linZero K (selfMod K) := by
      rw [hmul0, hochCochain_map_zero_at]
    have hdiff0 : hochDiffFn K (dualNumAlg K) (selfMod K) (dualNumAugRep K) g (fun _ : Fin 2 => x0) =
        linZero K (selfMod K) := by
      have heq : (fun _ : Fin 2 => x0) =
          (fun i : Fin 2 => if i.val = 0 then x0 else x0) := by
        funext i; by_cases h : i.val = 0 <;> simp [h]
      rw [heq, hochDiff_deg1]
      rw [hact, linZero_comp, linComp_zero, hg0, linNeg_zero, linZero_add, linZero_add]
    rw [hdiff0] at hga
    have hv := congrArg (fun e => e.toFun K.one) hga
    change K.zero = K.mul K.one (K.mul K.one K.one) at hv
    rw [K.one_mul, K.one_mul] at hv
    exact hK hv.symm
  exact ⟨ρ1, hdef1, hncb1, obs, hobs_eq, hobs_cyc, hobs_ncb⟩

end OMA.P_mo_108790

theorem OMA.solution : type_of% @OMA.S_mo_108790.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_108790.part1_lemma
  · exact OMA.P_mo_108790.part2_lemma
  · exact OMA.P_mo_108790.part3_lemma
  · exact OMA.P_mo_108790.part4_lemma
  · exact OMA.P_mo_108790.part4c_lemma
  · exact OMA.P_mo_108790.part5_lemma
  · exact OMA.P_mo_108790.part6_lemma
