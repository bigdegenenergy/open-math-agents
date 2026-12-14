import OMAStatements.S_mo_315164
import Mathlib.Tactic.SplitIfs

open OMA.S_mo_315164

namespace OMA.P_mo_315164

-- Section 1: Basic CommRingData, RMod, signSmul, modFinSum, natFinSum, boolFinXor

section BasicAlg

variable {R : CommRingData}

lemma mod_add_zero (M : RMod R) (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

lemma mod_neg_add (M : RMod R) (x : M.Carrier) : M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg]

lemma mod_add_left_cancel (M : RMod R) {x y z : M.Carrier} (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, mod_neg_add, M.zero_add, M.zero_add] at h1
  exact h1

lemma mod_add_right_cancel (M : RMod R) {x y z : M.Carrier} (h : M.add x z = M.add y z) : x = y := by
  rw [M.add_comm x z, M.add_comm y z] at h
  exact mod_add_left_cancel M h

lemma mod_neg_unique (M : RMod R) {x y : M.Carrier} (h : M.add x y = M.zero) : y = M.neg x := by
  apply mod_add_left_cancel M (x := x)
  rw [h, M.add_neg]

lemma mod_neg_zero (M : RMod R) : M.neg M.zero = M.zero := by
  symm
  exact mod_neg_unique M (M.zero_add M.zero)

lemma mod_neg_neg (M : RMod R) (x : M.Carrier) : M.neg (M.neg x) = x := by
  symm
  exact mod_neg_unique M (mod_neg_add M x)

lemma mod_neg_add_distrib (M : RMod R) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply mod_neg_unique M
  calc
    M.add (M.add x y) (M.add (M.neg x) (M.neg y))
      = M.add x (M.add (M.add y (M.neg x)) (M.neg y)) := by rw [M.add_assoc, M.add_assoc]
    _ = M.add x (M.add (M.add (M.neg x) y) (M.neg y)) := by rw [M.add_comm y (M.neg x)]
    _ = M.add x (M.add (M.neg x) (M.add y (M.neg y))) := by rw [M.add_assoc]
    _ = M.add (M.add x (M.neg x)) (M.add y (M.neg y)) := by rw [M.add_assoc]
    _ = M.zero := by rw [M.add_neg, M.add_neg, M.zero_add]

lemma mod_add_left_comm (M : RMod R) (x y z : M.Carrier) :
    M.add x (M.add y z) = M.add y (M.add x z) := by
  rw [← M.add_assoc, M.add_comm x y, M.add_assoc]

lemma mod_add_add_add_comm (M : RMod R) (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, mod_add_left_comm M b c d, ← M.add_assoc]

lemma mod_smul_zero (M : RMod R) (r : R.Carrier) : M.smul r M.zero = M.zero := by
  apply mod_add_left_cancel M (x := M.smul r M.zero)
  rw [← M.smul_add, M.zero_add, mod_add_zero]

lemma mod_zero_smul (M : RMod R) (x : M.Carrier) : M.smul R.zero x = M.zero := by
  apply mod_add_left_cancel M (x := M.smul R.zero x)
  rw [← M.add_smul, R.zero_add, mod_add_zero]

lemma mod_smul_neg (M : RMod R) (r : R.Carrier) (x : M.Carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply mod_neg_unique M
  rw [← M.smul_add, M.add_neg, mod_smul_zero]

lemma mod_neg_smul (M : RMod R) (r : R.Carrier) (x : M.Carrier) :
    M.smul (R.neg r) x = M.neg (M.smul r x) := by
  apply mod_neg_unique M
  rw [← M.add_smul, R.add_neg, mod_zero_smul]

lemma mod_eq_neg_of_add_eq_zero (M : RMod R) {x y : M.Carrier} (h : M.add x y = M.zero) :
    x = M.neg y := by
  rw [M.add_comm] at h
  exact mod_neg_unique M h

lemma mod_sub_eq_zero (M : RMod R) {x y : M.Carrier} (h : M.add x (M.neg y) = M.zero) : x = y := by
  have h1 := mod_eq_neg_of_add_eq_zero M h
  rw [mod_neg_neg] at h1
  exact h1

lemma mod_add_neg_cancel_right (M : RMod R) (x y : M.Carrier) :
    M.add (M.add x y) (M.neg y) = x := by
  rw [M.add_assoc, M.add_neg, mod_add_zero]

@[simp] lemma signSmul_false (M : RMod R) (x : M.Carrier) : signSmul M false x = x := rfl
@[simp] lemma signSmul_true (M : RMod R) (x : M.Carrier) : signSmul M true x = M.neg x := rfl

lemma signSmul_zero (M : RMod R) (b : Bool) : signSmul M b M.zero = M.zero := by
  cases b <;> simp [signSmul, mod_neg_zero]

lemma signSmul_add (M : RMod R) (b : Bool) (x y : M.Carrier) :
    signSmul M b (M.add x y) = M.add (signSmul M b x) (signSmul M b y) := by
  cases b <;> simp [signSmul, mod_neg_add_distrib]

lemma signSmul_neg (M : RMod R) (b : Bool) (x : M.Carrier) :
    signSmul M b (M.neg x) = M.neg (signSmul M b x) := by
  cases b <;> simp [signSmul]

lemma signSmul_smul (M : RMod R) (b : Bool) (r : R.Carrier) (x : M.Carrier) :
    signSmul M b (M.smul r x) = M.smul r (signSmul M b x) := by
  cases b <;> simp [signSmul, mod_smul_neg]

lemma signSmul_signSmul (M : RMod R) (b₁ b₂ : Bool) (x : M.Carrier) :
    signSmul M b₁ (signSmul M b₂ x) = signSmul M (xor b₁ b₂) x := by
  cases b₁ <;> cases b₂ <;> simp [signSmul, mod_neg_neg]

lemma signSmul_xor_true (M : RMod R) (b : Bool) (x : M.Carrier) :
    signSmul M (xor true b) x = M.neg (signSmul M b x) := by
  rw [← signSmul_signSmul, signSmul_true]

lemma signSmul_add_neg_self (M : RMod R) (b : Bool) (x : M.Carrier) :
    M.add (signSmul M b x) (signSmul M (xor true b) x) = M.zero := by
  rw [signSmul_xor_true, M.add_neg]

lemma bracket_zero_left (L : PosGradedLieSuperAlg R) (y : L.mod.Carrier) :
    L.bracket L.mod.zero y = L.mod.zero := by
  apply mod_add_left_cancel L.mod (x := L.bracket L.mod.zero y)
  rw [← L.bracket_add_left, L.mod.zero_add, mod_add_zero]

lemma bracket_zero_right (L : PosGradedLieSuperAlg R) (x : L.mod.Carrier) :
    L.bracket x L.mod.zero = L.mod.zero := by
  apply mod_add_left_cancel L.mod (x := L.bracket x L.mod.zero)
  rw [← L.bracket_add_right, L.mod.zero_add, mod_add_zero]

lemma bracket_neg_left (L : PosGradedLieSuperAlg R) (x y : L.mod.Carrier) :
    L.bracket (L.mod.neg x) y = L.mod.neg (L.bracket x y) := by
  apply mod_neg_unique L.mod
  rw [← L.bracket_add_left, L.mod.add_neg, bracket_zero_left]

lemma bracket_neg_right (L : PosGradedLieSuperAlg R) (x y : L.mod.Carrier) :
    L.bracket x (L.mod.neg y) = L.mod.neg (L.bracket x y) := by
  apply mod_neg_unique L.mod
  rw [← L.bracket_add_right, L.mod.add_neg, bracket_zero_right]

lemma bracket_signSmul_left (L : PosGradedLieSuperAlg R) (b : Bool) (x y : L.mod.Carrier) :
    L.bracket (signSmul L.mod b x) y = signSmul L.mod b (L.bracket x y) := by
  cases b <;> simp [signSmul, bracket_neg_left]

lemma bracket_signSmul_right (L : PosGradedLieSuperAlg R) (b : Bool) (x y : L.mod.Carrier) :
    L.bracket x (signSmul L.mod b y) = signSmul L.mod b (L.bracket x y) := by
  cases b <;> simp [signSmul, bracket_neg_right]

lemma deg_signSmul (L : PosGradedLieSuperAlg R) (k : Int) (b : Bool) (x : L.mod.Carrier)
    (hx : L.IsDeg k x) : L.IsDeg k (signSmul L.mod b x) := by
  cases b
  · exact hx
  · exact L.deg_neg k x hx

lemma coord_signSmul {L : PosGradedLieSuperAlg R} {k : Int} {r : Nat}
    (fc : FreeComponent L k r) (j : Fin r) (b : Bool) (x : L.mod.Carrier) (hx : L.IsDeg k x) :
    fc.coord j (signSmul L.mod b x) = signSmul (rModSelf R) b (fc.coord j x) := by
  cases b
  · rfl
  · exact fc.coord_neg j x hx

-- modFinSum lemmas

lemma modFinSum_congr (M : RMod R) {n : Nat} {f g : Fin n → M.Carrier}
    (h : ∀ i, f i = g i) : modFinSum M f = modFinSum M g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [modFinSum]
    rw [h ⟨0, Nat.zero_lt_succ m⟩, ih (fun i => h i.succ)]

lemma modFinSum_zero (M : RMod R) {n : Nat} (f : Fin n → M.Carrier)
    (h : ∀ i, f i = M.zero) : modFinSum M f = M.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [modFinSum]
    rw [h ⟨0, Nat.zero_lt_succ m⟩, ih (fun i => f i.succ) (fun i => h i.succ), M.zero_add]

lemma modFinSum_add (M : RMod R) {n : Nat} (f g : Fin n → M.Carrier) :
    modFinSum M (fun i => M.add (f i) (g i)) = M.add (modFinSum M f) (modFinSum M g) := by
  induction n with
  | zero => simp [modFinSum, M.zero_add]
  | succ m ih =>
    simp only [modFinSum]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    exact mod_add_add_add_comm M _ _ _ _

lemma modFinSum_neg (M : RMod R) {n : Nat} (f : Fin n → M.Carrier) :
    modFinSum M (fun i => M.neg (f i)) = M.neg (modFinSum M f) := by
  induction n with
  | zero => simp [modFinSum, mod_neg_zero]
  | succ m ih =>
    simp only [modFinSum]
    rw [ih (fun i => f i.succ), mod_neg_add_distrib]

lemma modFinSum_smul (M : RMod R) {n : Nat} (r : R.Carrier) (f : Fin n → M.Carrier) :
    modFinSum M (fun i => M.smul r (f i)) = M.smul r (modFinSum M f) := by
  induction n with
  | zero => simp [modFinSum, mod_smul_zero]
  | succ m ih =>
    simp only [modFinSum]
    rw [ih (fun i => f i.succ), M.smul_add]

lemma modFinSum_signSmul (M : RMod R) {n : Nat} (b : Bool) (f : Fin n → M.Carrier) :
    modFinSum M (fun i => signSmul M b (f i)) = signSmul M b (modFinSum M f) := by
  cases b
  · rfl
  · exact modFinSum_neg M f

lemma modFinSum_comm (M : RMod R) {m n : Nat} (f : Fin m → Fin n → M.Carrier) :
    modFinSum M (fun i => modFinSum M (fun j => f i j)) =
      modFinSum M (fun j => modFinSum M (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [modFinSum]
    symm
    exact modFinSum_zero M _ (fun _ => rfl)
  | succ k ih =>
    simp only [modFinSum]
    rw [ih (fun i j => f i.succ j), ← modFinSum_add]

lemma modFinSum_bracket_left (L : PosGradedLieSuperAlg R) {n : Nat}
    (f : Fin n → L.mod.Carrier) (y : L.mod.Carrier) :
    L.bracket (modFinSum L.mod f) y = modFinSum L.mod (fun i => L.bracket (f i) y) := by
  induction n with
  | zero => exact bracket_zero_left L y
  | succ m ih =>
    simp only [modFinSum]
    rw [L.bracket_add_left, ih]

lemma modFinSum_bracket_right (L : PosGradedLieSuperAlg R) {n : Nat}
    (x : L.mod.Carrier) (f : Fin n → L.mod.Carrier) :
    L.bracket x (modFinSum L.mod f) = modFinSum L.mod (fun i => L.bracket x (f i)) := by
  induction n with
  | zero => exact bracket_zero_right L x
  | succ m ih =>
    simp only [modFinSum]
    rw [L.bracket_add_right, ih]

lemma modFinSum_deg (L : PosGradedLieSuperAlg R) {n : Nat} (k : Int)
    (f : Fin n → L.mod.Carrier) (hf : ∀ i, L.IsDeg k (f i)) :
    L.IsDeg k (modFinSum L.mod f) := by
  induction n with
  | zero => exact L.deg_zero k
  | succ m ih =>
    simp only [modFinSum]
    exact L.deg_add k _ _ (hf ⟨0, Nat.zero_lt_succ m⟩) (ih (fun i => f i.succ) (fun i => hf i.succ))

lemma modFinSum_coord {L : PosGradedLieSuperAlg R} {k : Int} {r n : Nat}
    (fc : FreeComponent L k r) (j : Fin r) (f : Fin n → L.mod.Carrier)
    (hf : ∀ i, L.IsDeg k (f i)) :
    fc.coord j (modFinSum L.mod f) = modFinSum (rModSelf R) (fun i => fc.coord j (f i)) := by
  induction n with
  | zero => exact fc.coord_zero j
  | succ m ih =>
    simp only [modFinSum]
    rw [fc.coord_add j _ _ (hf ⟨0, Nat.zero_lt_succ m⟩) (modFinSum_deg L k _ (fun i => hf i.succ))]
    rw [ih (fun i => f i.succ) (fun i => hf i.succ)]
    rfl

lemma modFinSum_single (M : RMod R) {n : Nat} (k : Fin n) (f : Fin n → M.Carrier)
    (h : ∀ i, i ≠ k → f i = M.zero) : modFinSum M f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    rcases k with ⟨kv, hk⟩
    cases kv with
    | zero =>
      simp only [modFinSum]
      have hz : modFinSum M (fun i : Fin m => f i.succ) = M.zero :=
        modFinSum_zero M _ (fun i => h i.succ (by intro heq; cases heq))
      rw [hz, mod_add_zero]
    | succ kv' =>
      simp only [modFinSum]
      have h0 : f ⟨0, Nat.zero_lt_succ m⟩ = M.zero :=
        h ⟨0, Nat.zero_lt_succ m⟩ (by intro heq; cases heq)
      rw [h0, M.zero_add]
      exact ih ⟨kv', Nat.lt_of_succ_lt_succ hk⟩ (fun i => f i.succ)
        (fun i hi => h i.succ (by intro heq; apply hi; apply Fin.ext; exact Nat.succ.inj (congrArg Fin.val heq)))

@[simp] lemma rModSelf_add' (R : CommRingData) : (rModSelf R).add = R.add := rfl
@[simp] lemma rModSelf_neg' (R : CommRingData) : (rModSelf R).neg = R.neg := rfl
@[simp] lemma rModSelf_smul' (R : CommRingData) : (rModSelf R).smul = R.mul := rfl
@[simp] lemma rModSelf_zero' (R : CommRingData) : (rModSelf R).zero = R.zero := rfl

lemma mod2_succ_bool (a : Nat) : ((a + 1) % 2 == 1) = xor true (a % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h, Nat.add_mod]

lemma mod2_pred_bool (a : Nat) : (a % 2 == 1) = xor true ((a + 1) % 2 == 1) := by
  rw [mod2_succ_bool]; cases (a % 2 == 1) <;> rfl

lemma finSkip_val {n : Nat} (i : Fin (n + 1)) (k : Fin n) :
    (finSkip i k).val = if k.val < i.val then k.val else k.val + 1 := by
  unfold finSkip; split <;> rfl

@[simp] lemma finCons_zero' {α : Type} {n : Nat} (x : α) (xs : Fin n → α) (h : 0 < n + 1) :
    finCons x xs ⟨0, h⟩ = x := rfl

@[simp] lemma finCons_succ' {α : Type} {n : Nat} (x : α) (xs : Fin n → α) (k : Fin n) :
    finCons x xs k.succ = xs k := rfl

@[simp] lemma finCons_zero'' {α : Type} {n : Nat} (x : α) (xs : Fin n → α) :
    finCons x xs 0 = x := rfl

lemma finSkip_zero {n : Nat} (k : Fin n) : finSkip ⟨0, Nat.zero_lt_succ n⟩ k = k.succ := by
  apply Fin.ext
  simp only [finSkip_val, Fin.val_succ] at * <;> (try split_ifs at *) <;> omega

lemma finSkip_succ_zero {n : Nat} (i : Fin (n + 1)) :
    finSkip i.succ ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
  apply Fin.ext
  simp only [finSkip_val, Fin.val_succ] at * <;> (try split_ifs at *) <;> omega

lemma finSkip_succ_succ {n : Nat} (i : Fin (n + 1)) (k : Fin n) :
    finSkip i.succ k.succ = (finSkip i k).succ := by
  apply Fin.ext
  simp only [finSkip_val, Fin.val_succ] at * <;> (try split_ifs at *) <;> omega

lemma modFinSum_remove (M : RMod R) {n : Nat} (i : Fin (n + 1)) (f : Fin (n + 1) → M.Carrier) :
    modFinSum M f = M.add (f i) (modFinSum M (fun k : Fin n => f (finSkip i k))) := by
  induction n with
  | zero =>
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hi
    simp [modFinSum]
  | succ m ih =>
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero =>
      show M.add _ (modFinSum M (fun k : Fin (m + 1) => f k.succ)) = M.add _ (modFinSum M (fun k : Fin (m + 1) => f (finSkip ⟨0, hiv⟩ k)))
      congr 1
      try (apply modFinSum_congr; intro k; rw [finSkip_zero])
    | succ iv' =>
      have hi' : (⟨iv' + 1, hiv⟩ : Fin (m + 2)) = (⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ : Fin (m + 1)).succ := rfl
      rw [hi']
      show M.add (f ⟨0, Nat.zero_lt_succ _⟩) (modFinSum M (fun k : Fin (m + 1) => f k.succ)) =
        M.add _ (M.add (f (finSkip (⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ : Fin (m + 1)).succ ⟨0, Nat.zero_lt_succ _⟩))
          (modFinSum M (fun k : Fin m => f (finSkip (⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ : Fin (m + 1)).succ k.succ))))
      rw [ih ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ (fun k => f k.succ)]
      rw [mod_add_left_comm]
      congr 1
      rw [finSkip_succ_zero]
      congr 1
      apply modFinSum_congr
      intro k
      rw [finSkip_succ_succ]

lemma modFinSum_remove_zero (M : RMod R) {n : Nat} (i : Fin (n + 1)) (f : Fin (n + 1) → M.Carrier)
    (hi : f i = M.zero) :
    modFinSum M f = modFinSum M (fun k : Fin n => f (finSkip i k)) := by
  rw [modFinSum_remove M i f, hi, M.zero_add]

lemma modFinSum_swap_adj (M : RMod R) {n : Nat} (f : Fin n → M.Carrier) (k : Nat) (hk : k + 1 < n) :
    modFinSum M (finSwapAdj f k hk) = modFinSum M f := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero =>
      cases m with
      | zero => omega
      | succ m' =>
        simp only [modFinSum, finSwapAdj]
        simp only [Fin.val_succ, Fin.val_mk, Nat.zero_add, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
        rw [← M.add_assoc, M.add_comm (f ⟨1, hk⟩) (f ⟨0, Nat.lt_of_succ_lt hk⟩), M.add_assoc]
        congr 1 <;> (try congr 1) <;> (try (apply modFinSum_congr; intro i; simp))
    | succ k' =>
      simp only [modFinSum]
      have h0a : (0 : Nat) ≠ k' + 1 := by omega
      have h0b : (0 : Nat) ≠ k' + 2 := by omega
      have h0 : finSwapAdj f (k' + 1) hk ⟨0, Nat.zero_lt_succ m⟩ = f ⟨0, Nat.zero_lt_succ m⟩ := by
        simp [finSwapAdj, h0a, h0b]
      rw [h0]
      congr 1
      have hsucc : (fun i : Fin m => finSwapAdj f (k' + 1) hk i.succ) =
          finSwapAdj (fun i : Fin m => f i.succ) k' (Nat.lt_of_succ_lt_succ hk) := by
        funext i
        simp only [finSwapAdj, Fin.val_succ]
        by_cases h1 : i.val = k'
        · have h1' : i.val + 1 = k' + 1 := by omega
          simp [h1, h1']
        · by_cases h2 : i.val = k' + 1
          · have h1' : i.val + 1 ≠ k' + 1 := by omega
            have h2' : i.val + 1 = k' + 2 := by omega
            simp [h1, h2, h1', h2']
          · have h1' : i.val + 1 ≠ k' + 1 := by omega
            have h2' : i.val + 1 ≠ k' + 2 := by omega
            simp [h1, h2, h1', h2']
      rw [hsucc]
      exact ih (fun i => f i.succ) k' (Nat.lt_of_succ_lt_succ hk)

-- natFinSum and boolFinXor lemmas

lemma natFinSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    natFinSum f = natFinSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [natFinSum]
    rw [h ⟨0, Nat.zero_lt_succ m⟩, ih (fun i => h i.succ)]

lemma natFinSum_remove {n : Nat} (i : Fin (n + 1)) (f : Fin (n + 1) → Nat) :
    natFinSum f = f i + natFinSum (fun k : Fin n => f (finSkip i k)) := by
  induction n with
  | zero =>
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hi
    simp [natFinSum]
  | succ m ih =>
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero =>
      show _ + natFinSum (fun k : Fin (m + 1) => f k.succ) = _ + natFinSum (fun k : Fin (m + 1) => f (finSkip ⟨0, hiv⟩ k))
      congr 1
      try (apply natFinSum_congr; intro k; rw [finSkip_zero])
    | succ iv' =>
      have hi' : (⟨iv' + 1, hiv⟩ : Fin (m + 2)) = (⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ : Fin (m + 1)).succ := rfl
      rw [hi']
      show f ⟨0, Nat.zero_lt_succ _⟩ + natFinSum (fun k : Fin (m + 1) => f k.succ) =
        _ + (f (finSkip (⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ : Fin (m + 1)).succ ⟨0, Nat.zero_lt_succ _⟩) +
          natFinSum (fun k : Fin m => f (finSkip (⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ : Fin (m + 1)).succ k.succ)))
      rw [ih ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ (fun k => f k.succ)]
      rw [finSkip_succ_zero]
      have hrest : natFinSum (fun k : Fin m => f (finSkip (⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ : Fin (m + 1)).succ k.succ)) =
          natFinSum (fun k : Fin m => f (finSkip ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ k).succ) := by
        apply natFinSum_congr
        intro k
        rw [finSkip_succ_succ]
      rw [hrest]
      omega

lemma natFinSum_update {n : Nat} (f : Fin n → Nat) (i : Fin n) (v : Nat) :
    natFinSum (finUpdate f i v) + f i = natFinSum f + v := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero =>
      simp only [natFinSum, finUpdate, ↓reduceIte]
      have hrest : natFinSum (fun k : Fin m => if k.succ = ⟨0, Nat.zero_lt_succ m⟩ then v else f k.succ) =
          natFinSum (fun k : Fin m => f k.succ) := by
        apply natFinSum_congr
        intro k
        simp [Fin.succ_ne_zero]
      rw [hrest]
      omega
    | succ iv' =>
      simp only [natFinSum]
      have h0 : finUpdate f ⟨iv' + 1, hiv⟩ v ⟨0, Nat.zero_lt_succ m⟩ = f ⟨0, Nat.zero_lt_succ m⟩ := by
        simp [finUpdate]
      rw [h0]
      have hrest : (fun k : Fin m => finUpdate f ⟨iv' + 1, hiv⟩ v k.succ) =
          finUpdate (fun k : Fin m => f k.succ) ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ v := by
        funext k
        simp only [finUpdate]
        by_cases h : k = ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩
        · subst h; simp
        · have h' : k.succ ≠ ⟨iv' + 1, hiv⟩ := by
            intro heq; apply h; apply Fin.ext; exact Nat.succ.inj (congrArg Fin.val heq)
          simp [h, h']
      rw [hrest]
      have ih' := ih (fun k => f k.succ) ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩
      have hsame : f ⟨iv' + 1, hiv⟩ = f (⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ : Fin m).succ := rfl
      omega

lemma natFinSum_swapAdj {n : Nat} (f : Fin n → Nat) (k : Nat) (hk : k + 1 < n) :
    natFinSum (finSwapAdj f k hk) = natFinSum f := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero =>
      cases m with
      | zero => omega
      | succ m' =>
        simp only [natFinSum, finSwapAdj, Fin.val_succ, Fin.val_mk, Nat.zero_add, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
        have hrest : natFinSum (fun i : Fin m' =>
            if i.succ.succ.val = 0 then f ⟨1, hk⟩
            else if i.succ.succ.val = 1 then f ⟨0, Nat.lt_of_succ_lt hk⟩
            else f i.succ.succ) = natFinSum (fun i : Fin m' => f i.succ.succ) := by
          apply natFinSum_congr
          intro i
          have h1 : i.succ.succ.val ≠ 0 := by simp
          have h2 : i.succ.succ.val ≠ 1 := by simp
          simp [h1, h2]
        try rw [hrest]
        have hs : f (⟨0, Nat.zero_lt_succ _⟩ : Fin (m' + 1)).succ = f ⟨1, hk⟩ := rfl
        omega
    | succ k' =>
      simp only [natFinSum]
      have h0 : finSwapAdj f (k' + 1) hk ⟨0, Nat.zero_lt_succ m⟩ = f ⟨0, Nat.zero_lt_succ m⟩ := by
        simp [finSwapAdj]
      rw [h0]
      have hsucc : (fun i : Fin m => finSwapAdj f (k' + 1) hk i.succ) =
          finSwapAdj (fun i : Fin m => f i.succ) k' (Nat.lt_of_succ_lt_succ hk) := by
        funext i
        simp only [finSwapAdj, Fin.val_succ]
        by_cases h1 : i.val = k'
        · have h1' : i.val + 1 = k' + 1 := by omega
          simp [h1, h1']
        · by_cases h2 : i.val = k' + 1
          · have h1' : i.val + 1 ≠ k' + 1 := by omega
            have h2' : i.val + 1 = k' + 2 := by omega
            simp [h1, h2, h1', h2']
          · have h1' : i.val + 1 ≠ k' + 1 := by omega
            have h2' : i.val + 1 ≠ k' + 2 := by omega
            simp [h1, h2, h1', h2']
      rw [hsucc, ih (fun i => f i.succ) k' (Nat.lt_of_succ_lt_succ hk)]

lemma boolFinXor_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    boolFinXor f = boolFinXor g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [boolFinXor]
    rw [h ⟨0, Nat.zero_lt_succ m⟩, ih (fun i => h i.succ)]

lemma boolFinXor_remove {n : Nat} (i : Fin (n + 1)) (f : Fin (n + 1) → Bool) :
    boolFinXor f = xor (f i) (boolFinXor (fun k : Fin n => f (finSkip i k))) := by
  induction n with
  | zero =>
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hi
    simp [boolFinXor]
  | succ m ih =>
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero =>
      show xor _ (boolFinXor (fun k : Fin (m + 1) => f k.succ)) = xor _ (boolFinXor (fun k : Fin (m + 1) => f (finSkip ⟨0, hiv⟩ k)))
      congr 1
      try (apply boolFinXor_congr; intro k; rw [finSkip_zero])
    | succ iv' =>
      have hi' : (⟨iv' + 1, hiv⟩ : Fin (m + 2)) = (⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ : Fin (m + 1)).succ := rfl
      rw [hi']
      show xor (f ⟨0, Nat.zero_lt_succ _⟩) (boolFinXor (fun k : Fin (m + 1) => f k.succ)) =
        xor _ (xor (f (finSkip (⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ : Fin (m + 1)).succ ⟨0, Nat.zero_lt_succ _⟩))
          (boolFinXor (fun k : Fin m => f (finSkip (⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ : Fin (m + 1)).succ k.succ))))
      rw [ih ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ (fun k => f k.succ)]
      rw [finSkip_succ_zero]
      have hrest : boolFinXor (fun k : Fin m => f (finSkip (⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ : Fin (m + 1)).succ k.succ)) =
          boolFinXor (fun k : Fin m => f (finSkip ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ k).succ) := by
        apply boolFinXor_congr
        intro k
        rw [finSkip_succ_succ]
      rw [hrest]
      cases f ⟨0, Nat.zero_lt_succ (m + 1)⟩ <;> cases f (⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ : Fin (m + 1)).succ <;> simp

lemma boolFinXor_swapAdj {n : Nat} (f : Fin n → Bool) (k : Nat) (hk : k + 1 < n) :
    boolFinXor (finSwapAdj f k hk) = boolFinXor f := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero =>
      cases m with
      | zero => omega
      | succ m' =>
        simp only [boolFinXor, finSwapAdj, Fin.val_succ, Fin.val_mk, Nat.zero_add, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
        have hrest : boolFinXor (fun i : Fin m' =>
            if i.succ.succ.val = 0 then f ⟨1, hk⟩
            else if i.succ.succ.val = 1 then f ⟨0, Nat.lt_of_succ_lt hk⟩
            else f i.succ.succ) = boolFinXor (fun i : Fin m' => f i.succ.succ) := by
          apply boolFinXor_congr
          intro i
          have h1 : i.succ.succ.val ≠ 0 := by simp
          have h2 : i.succ.succ.val ≠ 1 := by simp
          simp [h1, h2]
        try rw [hrest]
        have hs : f (⟨0, Nat.zero_lt_succ _⟩ : Fin (m' + 1)).succ = f ⟨1, hk⟩ := rfl
        try rw [hs]
        cases f ⟨0, Nat.lt_of_succ_lt hk⟩ <;> cases f ⟨1, hk⟩ <;> simp
    | succ k' =>
      simp only [boolFinXor]
      have h0 : finSwapAdj f (k' + 1) hk ⟨0, Nat.zero_lt_succ m⟩ = f ⟨0, Nat.zero_lt_succ m⟩ := by
        simp [finSwapAdj]
      rw [h0]
      have hsucc : (fun i : Fin m => finSwapAdj f (k' + 1) hk i.succ) =
          finSwapAdj (fun i : Fin m => f i.succ) k' (Nat.lt_of_succ_lt_succ hk) := by
        funext i
        simp only [finSwapAdj, Fin.val_succ]
        by_cases h1 : i.val = k'
        · have h1' : i.val + 1 = k' + 1 := by omega
          simp [h1, h1']
        · by_cases h2 : i.val = k' + 1
          · have h1' : i.val + 1 ≠ k' + 1 := by omega
            have h2' : i.val + 1 = k' + 2 := by omega
            simp [h1, h2, h1', h2']
          · have h1' : i.val + 1 ≠ k' + 1 := by omega
            have h2' : i.val + 1 ≠ k' + 2 := by omega
            simp [h1, h2, h1', h2']
      rw [hsucc, ih (fun i => f i.succ) k' (Nat.lt_of_succ_lt_succ hk)]

end BasicAlg

-- Section 2: Tuple operations, totalDeg, prefixPar, pullSignBool, pullPairSignBool

section TupleOps

variable {R : CommRingData} {L : PosGradedLieSuperAlg R}

lemma finSkip_ne {n : Nat} (i : Fin (n + 1)) (k : Fin n) : finSkip i k ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [finSkip_val, Fin.val_succ] at * <;> (try split_ifs at *) <;> omega

lemma finSkip_inj {n : Nat} (i : Fin (n + 1)) {k₁ k₂ : Fin n} (h : finSkip i k₁ = finSkip i k₂) :
    k₁ = k₂ := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp only [finSkip_val, Fin.val_succ] at * <;> (try split_ifs at *) <;> omega

lemma finSkip_lt_iff {n : Nat} (i : Fin (n + 1)) (k₁ k₂ : Fin n) :
    (finSkip i k₁).val < (finSkip i k₂).val ↔ k₁.val < k₂.val := by
  simp only [finSkip_val]
  split_ifs <;> omega

lemma finSkip_finSkip_comm {n : Nat} (i : Fin (n + 2)) (j' : Fin (n + 1)) (h : i.val ≤ j'.val)
    (k : Fin n) :
    finSkip i (finSkip j' k) =
      finSkip ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
        (finSkip ⟨i.val, Nat.lt_of_le_of_lt h j'.isLt⟩ k) := by
  apply Fin.ext
  simp only [finSkip_val, Fin.val_succ] at * <;> (try split_ifs at *) <;> omega

lemma finRemove_finRemove_comm {α : Type} {n : Nat} (xs : Fin (n + 2) → α)
    (i : Fin (n + 2)) (j' : Fin (n + 1)) (h : i.val ≤ j'.val) :
    finRemove j' (finRemove i xs) =
      finRemove ⟨i.val, Nat.lt_of_le_of_lt h j'.isLt⟩
        (finRemove ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ xs) := by
  funext k
  simp only [finRemove]
  rw [finSkip_finSkip_comm i j' h k]

lemma finRemove_cons_zero {α : Type} {n : Nat} (x : α) (xs : Fin n → α) :
    finRemove ⟨0, Nat.zero_lt_succ n⟩ (finCons x xs) = xs := by
  funext k
  show finCons x xs (finSkip ⟨0, Nat.zero_lt_succ n⟩ k) = xs k
  rw [finSkip_zero]; rfl

lemma finRemove_cons_succ {α : Type} {n : Nat} (x : α) (xs : Fin (n + 1) → α) (a : Fin (n + 1)) :
    finRemove a.succ (finCons x xs) = finCons x (finRemove a xs) := by
  funext k
  rcases k with ⟨kv, hk⟩
  cases kv with
  | zero =>
    show finCons x xs (finSkip a.succ ⟨0, Nat.zero_lt_succ n⟩) = x
    rw [finSkip_succ_zero]; rfl
  | succ kv' =>
    have hk' : (⟨kv' + 1, hk⟩ : Fin (n + 1)) = (⟨kv', Nat.lt_of_succ_lt_succ hk⟩ : Fin n).succ := rfl
    rw [hk']
    show finCons x xs (finSkip a.succ (⟨kv', Nat.lt_of_succ_lt_succ hk⟩ : Fin n).succ) = finRemove a xs ⟨kv', Nat.lt_of_succ_lt_succ hk⟩
    rw [finSkip_succ_succ]; rfl

lemma finRemove_finSkip_of_le {α : Type} {n : Nat} (xs : Fin (n + 2) → α)
    (i : Fin (n + 2)) (j' : Fin (n + 1)) (h : i.val ≤ j'.val) :
    finRemove i xs j' = xs ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ := by
  simp only [finRemove, finSkip]
  have hnot : ¬ j'.val < i.val := by omega
  simp [hnot]

lemma finRemove_finSkip_of_gt {α : Type} {n : Nat} (xs : Fin (n + 2) → α)
    (i : Fin (n + 2)) (j' : Fin (n + 1)) (h : j'.val < i.val) :
    finRemove i xs j' = xs ⟨j'.val, Nat.lt_trans j'.isLt (Nat.lt_succ_self (n + 1))⟩ := by
  simp only [finRemove, finSkip, h, ↓reduceIte]

lemma finUpdate_cons_zero {α : Type} {n : Nat} (x y : α) (xs : Fin n → α) :
    finUpdate (finCons x xs) ⟨0, Nat.zero_lt_succ n⟩ y = finCons y xs := by
  funext k
  rcases k with ⟨kv, hk⟩
  cases kv with
  | zero => simp [finUpdate, finCons]
  | succ kv' => simp [finUpdate, finCons]

lemma finUpdate_cons_succ {α : Type} {n : Nat} (x y : α) (xs : Fin n → α) (i : Fin n) :
    finUpdate (finCons x xs) i.succ y = finCons x (finUpdate xs i y) := by
  funext k
  rcases k with ⟨kv, hk⟩
  cases kv with
  | zero => simp [finUpdate, finCons, (Fin.succ_ne_zero i).symm]
  | succ kv' =>
    simp only [finUpdate, finCons]
    by_cases h : (⟨kv', Nat.lt_of_succ_lt_succ hk⟩ : Fin n) = i
    · subst h; simp
    · have h' : (⟨kv' + 1, hk⟩ : Fin (n + 1)) ≠ i.succ := by
        intro heq; apply h; apply Fin.ext; exact Nat.succ.inj (congrArg Fin.val heq)
      simp [h, h']

lemma finSwapAdj_cons_zero {α : Type} {n : Nat} (x y : α) (xs : Fin n → α) :
    finSwapAdj (finCons x (finCons y xs)) 0 (Nat.succ_lt_succ (Nat.zero_lt_succ n)) =
      finCons y (finCons x xs) := by
  funext k
  rcases k with ⟨kv, hk⟩
  cases kv with
  | zero => simp [finSwapAdj, finCons]
  | succ kv' =>
    cases kv' with
    | zero => simp [finSwapAdj, finCons]
    | succ kv'' => simp [finSwapAdj, finCons]

lemma totalDeg_cons {n : Nat} (x : HomInput L) (xs : Fin n → HomInput L) :
    totalDeg (finCons x xs) = x.deg + totalDeg xs := by
  simp only [totalDeg, natFinSum, finCons]
  rfl

lemma totalDeg_remove {n : Nat} (i : Fin (n + 1)) (xs : Fin (n + 1) → HomInput L) :
    totalDeg xs = (xs i).deg + totalDeg (finRemove i xs) := by
  exact natFinSum_remove i (fun k => (xs k).deg)

lemma totalDeg_update_same {n : Nat} (xs : Fin n → HomInput L) (i : Fin n) (x : HomInput L)
    (hd : x.deg = (xs i).deg) :
    totalDeg (finUpdate xs i x) = totalDeg xs := by
  have h := natFinSum_update (fun k => (xs k).deg) i x.deg
  have hfn : (fun k => (finUpdate xs i x k).deg) = finUpdate (fun k => (xs k).deg) i x.deg := by
    funext k
    simp only [finUpdate]
    split <;> rfl
  simp only [totalDeg]
  rw [hfn]
  omega

lemma totalDeg_swapAdj {n : Nat} (xs : Fin n → HomInput L) (k : Nat) (hk : k + 1 < n) :
    totalDeg (finSwapAdj xs k hk) = totalDeg xs := by
  have hfn : (fun i => (finSwapAdj xs k hk i).deg) = finSwapAdj (fun i => (xs i).deg) k hk := by
    funext i
    simp only [finSwapAdj]
    split
    · rfl
    · split <;> rfl
  simp only [totalDeg]
  rw [hfn]
  exact natFinSum_swapAdj (fun i => (xs i).deg) k hk

lemma totalDeg_dTriv_arg {n : Nat} (xs : Fin (n + 2) → HomInput L)
    (i : Fin (n + 2)) (j' : Fin (n + 1)) :
    totalDeg (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))) =
      totalDeg xs := by
  rw [totalDeg_cons, homBracket]
  have h1 := totalDeg_remove i xs
  have h2 := totalDeg_remove j' (finRemove i xs)
  ((try simp only [Fin.val_mk, Fin.val_succ, finSkip_val] at *) <;> omega)

lemma prefixPar_zero {n : Nat} (xs : Fin n → HomInput L) : prefixPar xs 0 = false := by
  simp only [prefixPar]
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [boolFinXor, Nat.not_lt_zero, ↓reduceIte, Bool.false_xor]
    exact ih (fun i => xs i.succ)

lemma prefixPar_cons_succ {n : Nat} (x : HomInput L) (xs : Fin n → HomInput L) (k : Nat) :
    prefixPar (finCons x xs) (k + 1) = xor x.par (prefixPar xs k) := by
  simp only [prefixPar, boolFinXor, Nat.zero_lt_succ, ↓reduceIte, finCons_zero', finCons_succ', Fin.val_succ,
    Nat.add_lt_add_iff_right]

lemma prefixPar_finRemove_le {n : Nat} (xs : Fin (n + 1) → HomInput L)
    (i : Fin (n + 1)) (k : Nat) (hk : k ≤ i.val) :
    prefixPar (finRemove i xs) k = prefixPar xs k := by
  simp only [prefixPar]
  rw [boolFinXor_remove i]
  have hi : (if i.val < k then (xs i).par else false) = false := by
    have : ¬ i.val < k := by omega
    simp [this]
  rw [hi, Bool.false_xor]
  apply boolFinXor_congr
  intro m
  have key : (finSkip i m).val < k ↔ m.val < k := by
    rw [finSkip_val]; split <;> constructor <;> intro _ <;> omega
  simp only [finRemove, key]

lemma prefixPar_finRemove_ge {n : Nat} (xs : Fin (n + 1) → HomInput L)
    (i : Fin (n + 1)) (k : Nat) (hk : i.val ≤ k) :
    prefixPar (finRemove i xs) k = xor (prefixPar xs (k + 1)) (xs i).par := by
  simp only [prefixPar]
  rw [boolFinXor_remove i]
  have hi : (if i.val < k + 1 then (xs i).par else false) = (xs i).par := by
    have : i.val < k + 1 := by omega
    simp [this]
  rw [hi]
  have hcongr : boolFinXor (fun m : Fin n => if m.val < k then (finRemove i xs m).par else false) =
      boolFinXor (fun m : Fin n => if (finSkip i m).val < k + 1 then (xs (finSkip i m)).par else false) := by
    apply boolFinXor_congr
    intro m
    have key : (finSkip i m).val < k + 1 ↔ m.val < k := by
      rw [finSkip_val]; split <;> constructor <;> intro _ <;> omega
    simp only [finRemove, key]
  rw [hcongr]
  cases (xs i).par <;> cases boolFinXor (fun m : Fin n => if (finSkip i m).val < k + 1 then (xs (finSkip i m)).par else false) <;> rfl

lemma pullSignBool_cons_zero {n : Nat} (x : HomInput L) (xs : Fin n → HomInput L) :
    pullSignBool (finCons x xs) ⟨0, Nat.zero_lt_succ n⟩ = false := by
  simp [pullSignBool, prefixPar_zero]

lemma pullSignBool_cons_succ {n : Nat} (x : HomInput L) (xs : Fin n → HomInput L) (k : Fin n) :
    pullSignBool (finCons x xs) k.succ =
      xor true (xor ((xs k).par && x.par) (pullSignBool xs k)) := by
  simp only [pullSignBool, Fin.val_succ, finCons_succ', prefixPar_cons_succ]
  have hmod : ((k.val + 1) % 2 == 1) = xor true (k.val % 2 == 1) := mod2_succ_bool _
  rw [hmod]
  cases (k.val % 2 == 1) <;> cases (xs k).par <;> cases x.par <;> cases prefixPar xs k.val <;> rfl

lemma pullPairSignBool_cons_zero {n : Nat} (x : HomInput L) (xs : Fin (n + 1) → HomInput L)
    (b' : Fin (n + 1)) :
    pullPairSignBool (finCons x xs) ⟨0, Nat.zero_lt_succ (n + 1)⟩ b' = pullSignBool xs b' := by
  unfold pullPairSignBool; rw [pullSignBool_cons_zero, finRemove_cons_zero, Bool.false_xor]

lemma pullPairSignBool_cons_succ {n : Nat} (x : HomInput L) (xs : Fin (n + 1) → HomInput L)
    (a : Fin (n + 1)) (b' : Fin n) :
    pullPairSignBool (finCons x xs) a.succ b'.succ =
      xor (xor ((xs a).par && x.par) ((finRemove a xs b').par && x.par))
        (pullPairSignBool xs a b') := by
  simp only [pullPairSignBool, finRemove_cons_succ, pullSignBool_cons_succ]
  cases (xs a).par <;> cases (finRemove a xs b').par <;> cases x.par <;>
    cases pullSignBool xs a <;> cases pullSignBool (finRemove a xs) b' <;> rfl

lemma pullPairSignBool_comm {n : Nat} (xs : Fin (n + 2) → HomInput L)
    (i : Fin (n + 2)) (j' : Fin (n + 1)) (h : i.val ≤ j'.val) :
    pullPairSignBool xs i j' =
      xor true (xor ((xs i).par && (xs ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩).par)
        (pullPairSignBool xs ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
          ⟨i.val, Nat.lt_of_le_of_lt h j'.isLt⟩)) := by
  simp only [pullPairSignBool, pullSignBool]
  rw [finRemove_finSkip_of_le xs i j' h]
  rw [finRemove_finSkip_of_gt xs ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
    ⟨i.val, Nat.lt_of_le_of_lt h j'.isLt⟩ (by dsimp only; omega)]
  rw [prefixPar_finRemove_ge xs i j'.val h]
  rw [prefixPar_finRemove_le xs ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ i.val (by dsimp only; omega)]
  have hmod : (j'.val % 2 == 1) = xor true ((j'.val + 1) % 2 == 1) := mod2_pred_bool _
  rw [hmod]
  cases (i.val % 2 == 1) <;> cases ((j'.val + 1) % 2 == 1) <;>
    cases (xs i).par <;> cases (xs ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩).par <;>
    cases prefixPar xs i.val <;> cases prefixPar xs (j'.val + 1) <;> rfl

lemma pullSignBool_update_congr {n : Nat} (xs : Fin n → HomInput L) (i : Fin n)
    (x y : HomInput L) (hp : x.par = y.par) (j : Fin n) :
    pullSignBool (finUpdate xs i x) j = pullSignBool (finUpdate xs i y) j := by
  simp only [pullSignBool, prefixPar]
  have hpar : ∀ k : Fin n, (finUpdate xs i x k).par = (finUpdate xs i y k).par := by
    intro k
    simp only [finUpdate]
    split
    · exact hp
    · rfl
  rw [hpar j]
  congr 2
  apply boolFinXor_congr
  intro k
  split
  · exact hpar k
  · rfl

lemma pullPairSignBool_update_congr {n : Nat} (xs : Fin (n + 1) → HomInput L)
    (k : Fin (n + 1)) (x y : HomInput L) (hp : x.par = y.par)
    (i : Fin (n + 1)) (j' : Fin n) :
    pullPairSignBool (finUpdate xs k x) i j' = pullPairSignBool (finUpdate xs k y) i j' := by
  simp only [pullPairSignBool]
  rw [pullSignBool_update_congr xs k x y hp i]
  congr 1
  simp only [pullSignBool, prefixPar, finRemove]
  have hpar : ∀ m : Fin n, (finUpdate xs k x (finSkip i m)).par = (finUpdate xs k y (finSkip i m)).par := by
    intro m
    simp only [finUpdate]
    split
    · exact hp
    · rfl
  rw [hpar j']
  congr 2
  apply boolFinXor_congr
  intro m
  split
  · exact hpar m
  · rfl

lemma prefixPar_swapAdj_le {n : Nat} (xs : Fin n → HomInput L) (k : Nat) (hk : k + 1 < n)
    (i : Nat) (hi : i ≤ k) :
    prefixPar (finSwapAdj xs k hk) i = prefixPar xs i := by
  simp only [prefixPar]
  apply boolFinXor_congr
  intro m
  split
  · next hlt =>
    have h1 : m.val ≠ k := by omega
    have h2 : m.val ≠ k + 1 := by omega
    simp [finSwapAdj, h1, h2]
  · rfl

lemma prefixPar_swapAdj_ge {n : Nat} (xs : Fin n → HomInput L) (k : Nat) (hk : k + 1 < n)
    (i : Nat) (hi : k + 2 ≤ i) :
    prefixPar (finSwapAdj xs k hk) i = prefixPar xs i := by
  simp only [prefixPar]
  have hfn : (fun m : Fin n => if m.val < i then (finSwapAdj xs k hk m).par else false) =
      finSwapAdj (fun m : Fin n => if m.val < i then (xs m).par else false) k hk := by
    funext m
    simp only [finSwapAdj]
    by_cases h1 : m.val = k
    · have hm : m.val < i := by omega
      have hk1 : k + 1 < i := by omega
      simp [h1, hm, hk1] <;> (try intro _) <;> omega
    · by_cases h2 : m.val = k + 1
      · have hm : m.val < i := by omega
        have hk0 : k < i := by omega
        simp [h1, h2, hm, hk0] <;> (try intro _) <;> omega
      · simp [h1, h2]
  rw [hfn]
  exact boolFinXor_swapAdj _ k hk

lemma prefixPar_succ {n : Nat} (xs : Fin n → HomInput L) (k : Nat) (hk : k < n) :
    prefixPar xs (k + 1) = xor (prefixPar xs k) (xs ⟨k, hk⟩).par := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [prefixPar]
    rw [boolFinXor_remove ⟨k, hk⟩ (fun j : Fin (m + 1) => if j.val < k + 1 then (xs j).par else false)]
    rw [boolFinXor_remove ⟨k, hk⟩ (fun j : Fin (m + 1) => if j.val < k then (xs j).par else false)]
    simp only [Nat.lt_succ_self, ↓reduceIte, Nat.lt_irrefl, Bool.false_xor]
    have hcongr : boolFinXor (fun j : Fin m => if (finSkip ⟨k, hk⟩ j).val < k + 1 then (xs (finSkip ⟨k, hk⟩ j)).par else false) =
        boolFinXor (fun j : Fin m => if (finSkip ⟨k, hk⟩ j).val < k then (xs (finSkip ⟨k, hk⟩ j)).par else false) := by
      apply boolFinXor_congr
      intro j
      have key : (finSkip ⟨k, hk⟩ j).val < k + 1 ↔ (finSkip ⟨k, hk⟩ j).val < k := by
        simp only [finSkip_val, Fin.val_mk]; split <;> constructor <;> intro _ <;> omega
      simp only [key]
    rw [hcongr]
    cases (xs ⟨k, hk⟩).par <;>
      cases boolFinXor (fun j : Fin m => if (finSkip ⟨k, hk⟩ j).val < k then (xs (finSkip ⟨k, hk⟩ j)).par else false) <;> rfl

lemma prefixPar_swapAdj_mid {n : Nat} (xs : Fin n → HomInput L) (k : Nat) (hk : k + 1 < n) :
    prefixPar (finSwapAdj xs k hk) (k + 1) =
      xor (prefixPar xs k) (xs ⟨k + 1, hk⟩).par := by
  rw [prefixPar_succ (finSwapAdj xs k hk) k (Nat.lt_of_succ_lt hk), prefixPar_swapAdj_le xs k hk k (Nat.le_refl k)]
  congr 1
  simp [finSwapAdj]

lemma pullSignBool_swapAdj_left {n : Nat} (xs : Fin n → HomInput L) (k : Nat) (hk : k + 1 < n) :
    pullSignBool (finSwapAdj xs k hk) ⟨k, Nat.lt_of_succ_lt hk⟩ =
      xor (xor true ((xs ⟨k, Nat.lt_of_succ_lt hk⟩).par && (xs ⟨k + 1, hk⟩).par))
        (pullSignBool xs ⟨k + 1, hk⟩) := by
  simp only [pullSignBool, finSwapAdj, ↓reduceIte]
  rw [prefixPar_swapAdj_le xs k hk k (Nat.le_refl k)]
  rw [prefixPar_succ xs k (Nat.lt_of_succ_lt hk)]
  have hmod : (k % 2 == 1) = xor true ((k + 1) % 2 == 1) := mod2_pred_bool _
  rw [hmod]
  cases ((k + 1) % 2 == 1) <;> cases (xs ⟨k, Nat.lt_of_succ_lt hk⟩).par <;>
    cases (xs ⟨k + 1, hk⟩).par <;> cases prefixPar xs k <;> rfl

lemma pullSignBool_swapAdj_right {n : Nat} (xs : Fin n → HomInput L) (k : Nat) (hk : k + 1 < n) :
    pullSignBool (finSwapAdj xs k hk) ⟨k + 1, hk⟩ =
      xor (xor true ((xs ⟨k, Nat.lt_of_succ_lt hk⟩).par && (xs ⟨k + 1, hk⟩).par))
        (pullSignBool xs ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  simp only [pullSignBool, finSwapAdj]
  have hne : k + 1 ≠ k := by omega
  simp only [hne, ↓reduceIte]
  rw [prefixPar_swapAdj_mid xs k hk]
  have hmod : ((k + 1) % 2 == 1) = xor true (k % 2 == 1) := mod2_succ_bool _
  rw [hmod]
  cases (k % 2 == 1) <;> cases (xs ⟨k, Nat.lt_of_succ_lt hk⟩).par <;>
    cases (xs ⟨k + 1, hk⟩).par <;> cases prefixPar xs k <;> rfl

lemma pullSignBool_swapAdj_other {n : Nat} (xs : Fin n → HomInput L) (k : Nat) (hk : k + 1 < n)
    (i : Fin n) (h1 : i.val ≠ k) (h2 : i.val ≠ k + 1) :
    pullSignBool (finSwapAdj xs k hk) i = pullSignBool xs i := by
  simp only [pullSignBool, finSwapAdj, h1, h2, ↓reduceIte]
  by_cases hlt : i.val < k
  · rw [prefixPar_swapAdj_le xs k hk i.val (by omega)]
  · rw [prefixPar_swapAdj_ge xs k hk i.val (by omega)]

lemma finRemove_swapAdj_left {α : Type} {n : Nat} (xs : Fin (n + 1) → α) (k : Nat) (hk : k + 1 < n + 1) :
    finRemove ⟨k, Nat.lt_of_succ_lt hk⟩ (finSwapAdj xs k hk) = finRemove ⟨k + 1, hk⟩ xs := by
  funext m
  simp only [finRemove, finSwapAdj, finUpdate, finSkip_val, Fin.ext_iff, Fin.val_mk]
  split_ifs <;> first | rfl | omega | (congr 1; apply Fin.ext; (try simp only [finSkip_val, Fin.val_mk]); (try split_ifs) <;> omega)

lemma finRemove_swapAdj_right {α : Type} {n : Nat} (xs : Fin (n + 1) → α) (k : Nat) (hk : k + 1 < n + 1) :
    finRemove ⟨k + 1, hk⟩ (finSwapAdj xs k hk) = finRemove ⟨k, Nat.lt_of_succ_lt hk⟩ xs := by
  funext m
  simp only [finRemove, finSwapAdj, finUpdate, finSkip_val, Fin.ext_iff, Fin.val_mk]
  split_ifs <;> first | rfl | omega | (congr 1; apply Fin.ext; (try simp only [finSkip_val, Fin.val_mk]); (try split_ifs) <;> omega)

lemma finRemove_swapAdj_lt {α : Type} {n : Nat} (xs : Fin (n + 1) → α) (k : Nat) (hk : k + 1 < n + 1)
    (i : Fin (n + 1)) (hi : i.val < k) :
    finRemove i (finSwapAdj xs k hk) =
      finSwapAdj (finRemove i xs) (k - 1) (by omega) := by
  funext m
  simp only [finRemove, finSwapAdj, finUpdate, finSkip_val, Fin.ext_iff, Fin.val_mk]
  split_ifs <;> first | rfl | omega | (congr 1; apply Fin.ext; (try simp only [finSkip_val, Fin.val_mk]); (try split_ifs) <;> omega)

lemma finRemove_swapAdj_gt {α : Type} {n : Nat} (xs : Fin (n + 1) → α) (k : Nat) (hk : k + 1 < n + 1)
    (i : Fin (n + 1)) (hi : k + 1 < i.val) :
    finRemove i (finSwapAdj xs k hk) =
      finSwapAdj (finRemove i xs) k (by omega) := by
  funext m
  simp only [finRemove, finSwapAdj, finUpdate, finSkip_val, Fin.ext_iff, Fin.val_mk]
  split_ifs <;> first | rfl | omega | (congr 1; apply Fin.ext; (try simp only [finSkip_val, Fin.val_mk]); (try split_ifs) <;> omega)

lemma isSuperAlt_zero_of_zero {M : RMod R} {n : Nat}
    {f : (Fin n → HomInput L) → M.Carrier} (hf : IsSuperAltMultilinear L M f)
    (xs : Fin n → HomInput L) (i : Fin n) (x : HomInput L) (hx : x.val = L.mod.zero) :
    f (finUpdate xs i x) = M.zero := by
  have hsmul : homSmul L R.zero x = x := by
    cases x with
    | mk d dp p v ih =>
      simp only [homSmul] at *
      congr
      rw [mod_zero_smul, hx]
  have h1 := hf.2.1 xs i R.zero x
  rw [hsmul, mod_zero_smul] at h1
  exact h1

lemma isSuperAlt_neg {M : RMod R} {n : Nat}
    {f : (Fin n → HomInput L) → M.Carrier} (hf : IsSuperAltMultilinear L M f)
    (xs : Fin n → HomInput L) (i : Fin n) (x y : HomInput L)
    (hd : x.deg = y.deg) (hp : x.par = y.par) (hv : y.val = L.mod.neg x.val) :
    f (finUpdate xs i y) = M.neg (f (finUpdate xs i x)) := by
  apply mod_neg_unique M
  rw [← hf.1 xs i x y hd hp]
  apply isSuperAlt_zero_of_zero hf xs i (homAdd L x y hd hp)
  simp only [homAdd, hv, L.mod.add_neg]

lemma isSuperAlt_signSmul {M : RMod R} {n : Nat}
    {f : (Fin n → HomInput L) → M.Carrier} (hf : IsSuperAltMultilinear L M f)
    (xs : Fin n → HomInput L) (i : Fin n) (b : Bool) (x y : HomInput L)
    (hd : x.deg = y.deg) (hp : x.par = y.par) (hv : y.val = signSmul L.mod b x.val) :
    f (finUpdate xs i y) = signSmul M b (f (finUpdate xs i x)) := by
  cases b
  · have hxy : y = x := by
      cases x; cases y
      simp only at hd hp hv
      subst hd; subst hp; subst hv; rfl
    rw [hxy, signSmul_false]
  · exact isSuperAlt_neg hf xs i x y hd hp hv

lemma homBracket_add_left (x y z : HomInput L) (hd : x.deg = y.deg) (hp : x.par = y.par) :
    homBracket L (homAdd L x y hd hp) z =
      homAdd L (homBracket L x z) (homBracket L y z)
        (by simp [homBracket, hd]) (by simp [homBracket, hp]) := by
  cases x; cases y; cases z
  dsimp only at hd hp
  cases hd; cases hp
  simp only [homBracket, homAdd, L.bracket_add_left]

lemma homBracket_add_right (x y z : HomInput L) (hd : y.deg = z.deg) (hp : y.par = z.par) :
    homBracket L x (homAdd L y z hd hp) =
      homAdd L (homBracket L x y) (homBracket L x z)
        (by simp [homBracket, hd]) (by simp [homBracket, hp]) := by
  cases x; cases y; cases z
  dsimp only at hd hp
  cases hd; cases hp
  simp only [homBracket, homAdd, L.bracket_add_right]

lemma homBracket_smul_left (r : R.Carrier) (x y : HomInput L) :
    homBracket L (homSmul L r x) y = homSmul L r (homBracket L x y) := by
  cases x; cases y
  simp only [homBracket, homSmul]
  congr
  exact L.bracket_smul_left _ _ _

lemma homBracket_smul_right (r : R.Carrier) (x y : HomInput L) :
    homBracket L x (homSmul L r y) = homSmul L r (homBracket L x y) := by
  cases x; cases y
  simp only [homBracket, homSmul]
  congr
  exact L.bracket_smul_right _ _ _

lemma finRemove_update_eq {α : Type} {n : Nat} (xs : Fin (n + 1) → α) (i : Fin (n + 1)) (x : α) :
    finRemove i (finUpdate xs i x) = finRemove i xs := by
  funext k
  simp only [finRemove, finUpdate, finSkip_ne i k, ↓reduceIte]

lemma finRemove_update_lt {α : Type} {n : Nat} (xs : Fin (n + 1) → α)
    (i k : Fin (n + 1)) (h : k.val < i.val) (x : α) :
    finRemove i (finUpdate xs k x) =
      finUpdate (finRemove i xs) ⟨k.val, by omega⟩ x := by
  funext m
  simp only [finRemove, finSwapAdj, finUpdate, finSkip_val, Fin.ext_iff, Fin.val_mk]
  split_ifs <;> first | rfl | omega | (congr 1; apply Fin.ext; (try simp only [finSkip_val, Fin.val_mk]); (try split_ifs) <;> omega)

lemma finRemove_update_gt {α : Type} {n : Nat} (xs : Fin (n + 1) → α)
    (i k : Fin (n + 1)) (h : i.val < k.val) (x : α) :
    finRemove i (finUpdate xs k x) =
      finUpdate (finRemove i xs) ⟨k.val - 1, by omega⟩ x := by
  funext m
  simp only [finRemove, finSwapAdj, finUpdate, finSkip_val, Fin.ext_iff, Fin.val_mk]
  split_ifs <;> first | rfl | omega | (congr 1; apply Fin.ext; (try simp only [finSkip_val, Fin.val_mk]); (try split_ifs) <;> omega)

end TupleOps

-- Section 3: dTrivRaw, dAdjRaw, dCERaw preserve cochains and filtration

section Preserve

variable {R : CommRingData} {L : PosGradedLieSuperAlg R}

lemma dAdjRaw_isSuperAlt {n : Nat} {f : (Fin n → HomInput L) → L.mod.Carrier}
    (hf : IsSuperAltMultilinear L L.mod f) :
    IsSuperAltMultilinear L L.mod (dAdjRaw L f) := by
  refine ⟨?_, ?_, ?_⟩
  · -- additivity
    intro xs k x y hd hp
    simp only [dAdjRaw]
    rw [← modFinSum_add]
    apply modFinSum_congr
    intro i
    rw [pullSignBool_update_congr xs k (homAdd L x y hd hp) x rfl i]
    rw [pullSignBool_update_congr xs k y x hp.symm i]
    rw [← signSmul_add]
    congr 1
    by_cases hik : i = k
    · subst hik
      simp only [finUpdate, ↓reduceIte, homAdd, finRemove_update_eq]
      exact L.bracket_add_left x.val y.val (f (finRemove i xs))
    · have hxi : finUpdate xs k (homAdd L x y hd hp) i = xs i := by simp [finUpdate, hik]
      have hxi1 : finUpdate xs k x i = xs i := by simp [finUpdate, hik]
      have hxi2 : finUpdate xs k y i = xs i := by simp [finUpdate, hik]
      rw [hxi, hxi1, hxi2, ← L.bracket_add_right]
      congr 1
      by_cases hlt : k.val < i.val
      · rw [finRemove_update_lt xs i k hlt, finRemove_update_lt xs i k hlt, finRemove_update_lt xs i k hlt]
        exact hf.1 (finRemove i xs) ⟨k.val, by omega⟩ x y hd hp
      · have hgt : i.val < k.val := by
          have : i.val ≠ k.val := fun heq => hik (Fin.ext heq)
          omega
        rw [finRemove_update_gt xs i k hgt, finRemove_update_gt xs i k hgt, finRemove_update_gt xs i k hgt]
        exact hf.1 (finRemove i xs) ⟨k.val - 1, by omega⟩ x y hd hp
  · -- smul
    intro xs k r x
    simp only [dAdjRaw]
    rw [← modFinSum_smul]
    apply modFinSum_congr
    intro i
    rw [pullSignBool_update_congr xs k (homSmul L r x) x rfl i]
    rw [← signSmul_smul]
    congr 1
    by_cases hik : i = k
    · subst hik
      simp only [finUpdate, ↓reduceIte, homSmul, finRemove_update_eq]
      exact L.bracket_smul_left r x.val (f (finRemove i xs))
    · have hxi : finUpdate xs k (homSmul L r x) i = xs i := by simp [finUpdate, hik]
      have hxi1 : finUpdate xs k x i = xs i := by simp [finUpdate, hik]
      rw [hxi, hxi1, ← L.bracket_smul_right]
      congr 1
      by_cases hlt : k.val < i.val
      · rw [finRemove_update_lt xs i k hlt, finRemove_update_lt xs i k hlt]
        exact hf.2.1 (finRemove i xs) ⟨k.val, by omega⟩ r x
      · have hgt : i.val < k.val := by
          have : i.val ≠ k.val := fun heq => hik (Fin.ext heq)
          omega
        rw [finRemove_update_gt xs i k hgt, finRemove_update_gt xs i k hgt]
        exact hf.2.1 (finRemove i xs) ⟨k.val - 1, by omega⟩ r x
  · -- swapAdj
    intro xs k hk
    simp only [dAdjRaw]
    rw [← modFinSum_signSmul]
    rw [← modFinSum_swap_adj L.mod _ k hk]
    apply modFinSum_congr
    intro i
    by_cases h1 : i.val = k
    · have hi : i = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext h1
      subst hi
      simp only [finSwapAdj, ↓reduceIte, show k + 1 ≠ k by omega]
      rw [pullSignBool_swapAdj_right xs k hk, finRemove_swapAdj_right xs k hk]
      rw [← signSmul_signSmul]
    · by_cases h2 : i.val = k + 1
      · have hi : i = ⟨k + 1, hk⟩ := Fin.ext h2
        subst hi
        simp only [finSwapAdj, h1, ↓reduceIte]
        rw [pullSignBool_swapAdj_left xs k hk, finRemove_swapAdj_left xs k hk]
        rw [← signSmul_signSmul]
      · simp only [finSwapAdj, h1, h2, ↓reduceIte]
        rw [pullSignBool_swapAdj_other xs k hk i h1 h2]
        by_cases hlt : i.val < k
        · rw [finRemove_swapAdj_lt xs k hk i hlt]
          rw [hf.2.2 (finRemove i xs) (k - 1) (by omega)]
          have hp1 : (finRemove i xs ⟨k - 1, by omega⟩).par = (xs ⟨k, Nat.lt_of_succ_lt hk⟩).par := by
            simp only [finRemove, finSkip]
            have : ¬ k - 1 < i.val := by omega
            have hkeq : k - 1 + 1 = k := by omega
            simp [this, hkeq]
          have hp2 : (finRemove i xs ⟨k - 1 + 1, by omega⟩).par = (xs ⟨k + 1, hk⟩).par := by
            simp only [finRemove, finSkip]
            have : ¬ k - 1 + 1 < i.val := by omega
            have hkeq : k - 1 + 1 + 1 = k + 1 := by omega
            simp [this, hkeq]
          rw [hp1, hp2, bracket_signSmul_right, signSmul_signSmul, signSmul_signSmul]
          rw [Bool.xor_comm]
        · have hgt : k + 1 < i.val := by omega
          rw [finRemove_swapAdj_gt xs k hk i hgt]
          rw [hf.2.2 (finRemove i xs) k (by omega)]
          have hp1 : (finRemove i xs ⟨k, by omega⟩).par = (xs ⟨k, Nat.lt_of_succ_lt hk⟩).par := by
            simp only [finRemove, finSkip]
            have : k < i.val := by omega
            simp [this]
          have hp2 : (finRemove i xs ⟨k + 1, by omega⟩).par = (xs ⟨k + 1, hk⟩).par := by
            simp only [finRemove, finSkip]
            have : k + 1 < i.val := by omega
            simp [this]
          rw [hp1, hp2, bracket_signSmul_right, signSmul_signSmul, signSmul_signSmul]
          rw [Bool.xor_comm]

lemma dTrivRaw_isSuperAlt_term_add {M : RMod R} {m : Nat}
    {f : (Fin (m + 1) → HomInput L) → M.Carrier} (hf : IsSuperAltMultilinear L M f)
    (xs : Fin (m + 2) → HomInput L) (k : Fin (m + 2)) (x y : HomInput L)
    (hd : x.deg = y.deg) (hp : x.par = y.par)
    (i : Fin (m + 2)) (j' : Fin (m + 1)) (hij : i.val ≤ j'.val) :
    f (finCons (homBracket L (finUpdate xs k (homAdd L x y hd hp) i)
        (finRemove i (finUpdate xs k (homAdd L x y hd hp)) j'))
      (finRemove j' (finRemove i (finUpdate xs k (homAdd L x y hd hp))))) =
    M.add
      (f (finCons (homBracket L (finUpdate xs k x i) (finRemove i (finUpdate xs k x) j'))
        (finRemove j' (finRemove i (finUpdate xs k x)))))
      (f (finCons (homBracket L (finUpdate xs k y i) (finRemove i (finUpdate xs k y) j'))
        (finRemove j' (finRemove i (finUpdate xs k y))))) := by
  by_cases hik : i = k
  · subst hik
    simp only [finUpdate, ↓reduceIte, finRemove_update_eq]
    rw [homBracket_add_left x y _ hd hp]
    have h1 := hf.1 (finCons (homBracket L x (finRemove i xs j')) (finRemove j' (finRemove i xs)))
      ⟨0, Nat.zero_lt_succ m⟩ (homBracket L x (finRemove i xs j')) (homBracket L y (finRemove i xs j'))
      (by simp [homBracket, hd]) (by simp [homBracket, hp])
    simp only [finUpdate_cons_zero] at h1
    exact h1
  · have hxi : finUpdate xs k (homAdd L x y hd hp) i = xs i := by simp [finUpdate, hik]
    have hxi1 : finUpdate xs k x i = xs i := by simp [finUpdate, hik]
    have hxi2 : finUpdate xs k y i = xs i := by simp [finUpdate, hik]
    rw [hxi, hxi1, hxi2]
    by_cases hlt : k.val < i.val
    · rw [finRemove_update_lt xs i k hlt, finRemove_update_lt xs i k hlt, finRemove_update_lt xs i k hlt]
      have hkj : (⟨k.val, by omega⟩ : Fin (m + 1)) ≠ j' := by
        intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      have hkj_lt : k.val < j'.val := by omega
      have hne_jk : j' ≠ ⟨k.val, by omega⟩ := Ne.symm hkj
      simp only [finUpdate, hne_jk, ↓reduceIte]
      rw [finRemove_update_lt (finRemove i xs) j' ⟨k.val, by omega⟩ hkj_lt]
      rw [finRemove_update_lt (finRemove i xs) j' ⟨k.val, by omega⟩ hkj_lt]
      rw [finRemove_update_lt (finRemove i xs) j' ⟨k.val, by omega⟩ hkj_lt]
      have h1 := hf.1 (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))
        (⟨k.val, by omega⟩ : Fin m).succ x y hd hp
      simp only [finUpdate_cons_succ] at h1
      exact h1
    · have hgt : i.val < k.val := by
        have : i.val ≠ k.val := fun heq => hik (Fin.ext heq)
        omega
      rw [finRemove_update_gt xs i k hgt, finRemove_update_gt xs i k hgt, finRemove_update_gt xs i k hgt]
      by_cases hkj : (⟨k.val - 1, by omega⟩ : Fin (m + 1)) = j'
      · rw [hkj]
        simp only [finUpdate, ↓reduceIte, finRemove_update_eq]
        rw [homBracket_add_right (xs i) x y hd hp]
        have h1 := hf.1 (finCons (homBracket L (xs i) x) (finRemove j' (finRemove i xs)))
          ⟨0, Nat.zero_lt_succ m⟩ (homBracket L (xs i) x) (homBracket L (xs i) y)
          (by simp [homBracket, hd]) (by simp [homBracket, hp])
        simp only [finUpdate_cons_zero] at h1
        exact h1
      · have hne : j' ≠ ⟨k.val - 1, by omega⟩ := Ne.symm hkj
        simp only [finUpdate, hne, ↓reduceIte]
        by_cases hlt2 : k.val - 1 < j'.val
        · rw [finRemove_update_lt (finRemove i xs) j' ⟨k.val - 1, by omega⟩ hlt2]
          rw [finRemove_update_lt (finRemove i xs) j' ⟨k.val - 1, by omega⟩ hlt2]
          rw [finRemove_update_lt (finRemove i xs) j' ⟨k.val - 1, by omega⟩ hlt2]
          have h1 := hf.1 (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))
            (⟨k.val - 1, by omega⟩ : Fin m).succ x y hd hp
          simp only [finUpdate_cons_succ] at h1
          exact h1
        · have hgt2 : j'.val < k.val - 1 := by
            have : k.val - 1 ≠ j'.val := fun heq => hkj (Fin.ext heq)
            omega
          rw [finRemove_update_gt (finRemove i xs) j' ⟨k.val - 1, by omega⟩ hgt2]
          rw [finRemove_update_gt (finRemove i xs) j' ⟨k.val - 1, by omega⟩ hgt2]
          rw [finRemove_update_gt (finRemove i xs) j' ⟨k.val - 1, by omega⟩ hgt2]
          have h1 := hf.1 (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))
            (⟨k.val - 1 - 1, by omega⟩ : Fin m).succ x y hd hp
          simp only [finUpdate_cons_succ] at h1
          exact h1

lemma dTrivRaw_isSuperAlt_term_smul {M : RMod R} {m : Nat}
    {f : (Fin (m + 1) → HomInput L) → M.Carrier} (hf : IsSuperAltMultilinear L M f)
    (xs : Fin (m + 2) → HomInput L) (k : Fin (m + 2)) (r : R.Carrier) (x : HomInput L)
    (i : Fin (m + 2)) (j' : Fin (m + 1)) (hij : i.val ≤ j'.val) :
    f (finCons (homBracket L (finUpdate xs k (homSmul L r x) i)
        (finRemove i (finUpdate xs k (homSmul L r x)) j'))
      (finRemove j' (finRemove i (finUpdate xs k (homSmul L r x))))) =
    M.smul r
      (f (finCons (homBracket L (finUpdate xs k x i) (finRemove i (finUpdate xs k x) j'))
        (finRemove j' (finRemove i (finUpdate xs k x))))) := by
  by_cases hik : i = k
  · subst hik
    simp only [finUpdate, ↓reduceIte, finRemove_update_eq]
    rw [homBracket_smul_left r x]
    have h1 := hf.2.1 (finCons (homBracket L x (finRemove i xs j')) (finRemove j' (finRemove i xs)))
      ⟨0, Nat.zero_lt_succ m⟩ r (homBracket L x (finRemove i xs j'))
    simp only [finUpdate_cons_zero] at h1
    exact h1
  · have hxi : finUpdate xs k (homSmul L r x) i = xs i := by simp [finUpdate, hik]
    have hxi1 : finUpdate xs k x i = xs i := by simp [finUpdate, hik]
    rw [hxi, hxi1]
    by_cases hlt : k.val < i.val
    · rw [finRemove_update_lt xs i k hlt, finRemove_update_lt xs i k hlt]
      have hkj : (⟨k.val, by omega⟩ : Fin (m + 1)) ≠ j' := by
        intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      have hkj_lt : k.val < j'.val := by omega
      have hne_jk : j' ≠ ⟨k.val, by omega⟩ := Ne.symm hkj
      simp only [finUpdate, hne_jk, ↓reduceIte]
      rw [finRemove_update_lt (finRemove i xs) j' ⟨k.val, by omega⟩ hkj_lt]
      rw [finRemove_update_lt (finRemove i xs) j' ⟨k.val, by omega⟩ hkj_lt]
      have h1 := hf.2.1 (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))
        (⟨k.val, by omega⟩ : Fin m).succ r x
      simp only [finUpdate_cons_succ] at h1
      exact h1
    · have hgt : i.val < k.val := by
        have : i.val ≠ k.val := fun heq => hik (Fin.ext heq)
        omega
      rw [finRemove_update_gt xs i k hgt, finRemove_update_gt xs i k hgt]
      by_cases hkj : (⟨k.val - 1, by omega⟩ : Fin (m + 1)) = j'
      · rw [hkj]
        simp only [finUpdate, ↓reduceIte, finRemove_update_eq]
        rw [homBracket_smul_right r (xs i) x]
        have h1 := hf.2.1 (finCons (homBracket L (xs i) x) (finRemove j' (finRemove i xs)))
          ⟨0, Nat.zero_lt_succ m⟩ r (homBracket L (xs i) x)
        simp only [finUpdate_cons_zero] at h1
        exact h1
      · have hne : j' ≠ ⟨k.val - 1, by omega⟩ := Ne.symm hkj
        simp only [finUpdate, hne, ↓reduceIte]
        by_cases hlt2 : k.val - 1 < j'.val
        · rw [finRemove_update_lt (finRemove i xs) j' ⟨k.val - 1, by omega⟩ hlt2]
          rw [finRemove_update_lt (finRemove i xs) j' ⟨k.val - 1, by omega⟩ hlt2]
          have h1 := hf.2.1 (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))
            (⟨k.val - 1, by omega⟩ : Fin m).succ r x
          simp only [finUpdate_cons_succ] at h1
          exact h1
        · have hgt2 : j'.val < k.val - 1 := by
            have : k.val - 1 ≠ j'.val := fun heq => hkj (Fin.ext heq)
            omega
          rw [finRemove_update_gt (finRemove i xs) j' ⟨k.val - 1, by omega⟩ hgt2]
          rw [finRemove_update_gt (finRemove i xs) j' ⟨k.val - 1, by omega⟩ hgt2]
          have h1 := hf.2.1 (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))
            (⟨k.val - 1 - 1, by omega⟩ : Fin m).succ r x
          simp only [finUpdate_cons_succ] at h1
          exact h1

lemma modFinSum_pair_lt_eq {M : RMod R} {n : Nat} (g : Fin (n + 1) → Fin (n + 1) → M.Carrier) :
    modFinSum M (fun i : Fin (n + 1) => modFinSum M (fun j' : Fin n =>
      if i.val ≤ j'.val then g i (finSkip i j') else M.zero)) =
    modFinSum M (fun i : Fin (n + 1) => modFinSum M (fun j : Fin (n + 1) =>
      if i.val < j.val then g i j else M.zero)) := by
  apply modFinSum_congr
  intro i
  symm
  rw [modFinSum_remove_zero M i _ (by simp)]
  apply modFinSum_congr
  intro j'
  simp only [finSkip]
  split
  · next hlt =>
    have h1 : ¬ i.val < j'.val := by omega
    have h2 : ¬ i.val ≤ j'.val := by omega
    simp [h1, h2]
  · next hge =>
    have h1 : i.val < j'.val + 1 := by omega
    have h2 : i.val ≤ j'.val := by omega
    simp [h1, h2]

lemma dTrivRaw_eq_pairSum {M : RMod R} {m : Nat}
    (f : (Fin (m + 1) → HomInput L) → M.Carrier) (xs : Fin (m + 2) → HomInput L) :
    dTrivRaw L M f xs =
      M.neg (modFinSum M (fun i : Fin (m + 2) => modFinSum M (fun j : Fin (m + 2) =>
        if h : i.val < j.val then
          signSmul M (pullPairSignBool xs i ⟨j.val - 1, by omega⟩)
            (f (finCons (homBracket L (xs i) (xs j))
              (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs))))
        else M.zero))) := by
  simp only [dTrivRaw]
  congr 1
  have hrew := modFinSum_pair_lt_eq (M := M) (n := m + 1) (fun i j =>
    if h : i.val < j.val then
      signSmul M (pullPairSignBool xs i ⟨j.val - 1, by omega⟩)
        (f (finCons (homBracket L (xs i) (xs j))
          (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs))))
    else M.zero)
  refine Eq.trans ?a (Eq.trans hrew ?b)
  case b =>
    apply modFinSum_congr; intro i; apply modFinSum_congr; intro j
    by_cases h : i.val < j.val <;> simp [h]
  apply modFinSum_congr
  intro i
  apply modFinSum_congr
  intro j'
  by_cases hij : i.val ≤ j'.val
  · have hlt : i.val < (finSkip i j').val := by
      simp only [finSkip_val]; split <;> omega
    have hj' : (⟨(finSkip i j').val - 1, by omega⟩ : Fin (m + 1)) = j' := by
      apply Fin.ext; simp only [finSkip_val]; split <;> omega
    simp only [hij, ↓reduceIte, hlt, ↓reduceDIte]
    rw [hj']
    rfl
  · simp [hij]

lemma dTrivRaw_isSuperAlt {M : RMod R} {n : Nat}
    {f : (Fin n → HomInput L) → M.Carrier} (hf : IsSuperAltMultilinear L M f) :
    IsSuperAltMultilinear L M (dTrivRaw L M f) := by
  cases n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ _; simp [dTrivRaw, M.zero_add]
    · intro _ _ _ _; simp [dTrivRaw, mod_smul_zero]
    · intro _ _ _; simp [dTrivRaw, signSmul_zero]
  | succ m =>
    refine ⟨?_, ?_, ?_⟩
    · -- additivity
      intro xs k x y hd hp
      simp only [dTrivRaw]
      rw [← mod_neg_add_distrib, ← modFinSum_add]
      congr 1
      apply modFinSum_congr
      intro i
      rw [← modFinSum_add]
      apply modFinSum_congr
      intro j'
      by_cases hij : i.val ≤ j'.val
      · simp only [hij, ↓reduceIte]
        rw [pullPairSignBool_update_congr xs k (homAdd L x y hd hp) x rfl i j']
        rw [pullPairSignBool_update_congr xs k y x hp.symm i j']
        rw [← signSmul_add]
        congr 1
        exact dTrivRaw_isSuperAlt_term_add hf xs k x y hd hp i j' hij
      · simp [hij, M.zero_add]
    · -- smul
      intro xs k r x
      simp only [dTrivRaw]
      rw [mod_smul_neg, ← modFinSum_smul]
      congr 1
      apply modFinSum_congr
      intro i
      rw [← modFinSum_smul]
      apply modFinSum_congr
      intro j'
      by_cases hij : i.val ≤ j'.val
      · simp only [hij, ↓reduceIte]
        rw [pullPairSignBool_update_congr xs k (homSmul L r x) x rfl i j']
        rw [← signSmul_smul]
        congr 1
        exact dTrivRaw_isSuperAlt_term_smul hf xs k r x i j' hij
      · simp [hij, mod_smul_zero]
    · -- swapAdj
      intro xs k hk
      rw [dTrivRaw_eq_pairSum, dTrivRaw_eq_pairSum]
      rw [signSmul_neg]
      congr 1
      rw [← modFinSum_signSmul]
      -- Swap outer index at k, k+1
      rw [← modFinSum_swap_adj M _ k hk]
      -- Now swap inner index at k, k+1 for every outer i
      have hinner : ∀ i : Fin (m + 2),
          modFinSum M (fun j : Fin (m + 2) =>
            if h : i.val < j.val then
              signSmul M (pullPairSignBool (finSwapAdj xs k hk) i ⟨j.val - 1, by omega⟩)
                (f (finCons (homBracket L (finSwapAdj xs k hk i) (finSwapAdj xs k hk j))
                  (finRemove ⟨j.val - 1, by omega⟩ (finRemove i (finSwapAdj xs k hk)))))
            else M.zero) =
          modFinSum M (finSwapAdj (fun j : Fin (m + 2) =>
            if h : i.val < j.val then
              signSmul M (pullPairSignBool (finSwapAdj xs k hk) i ⟨j.val - 1, by omega⟩)
                (f (finCons (homBracket L (finSwapAdj xs k hk i) (finSwapAdj xs k hk j))
                  (finRemove ⟨j.val - 1, by omega⟩ (finRemove i (finSwapAdj xs k hk)))))
            else M.zero) k hk) := by
        intro i; symm; exact modFinSum_swap_adj M _ k hk
      -- Actually, simpler: swap outer first on LHS, then inner on LHS
      let F := fun (i j : Fin (m + 2)) =>
        if h : i.val < j.val then
          signSmul M (pullPairSignBool (finSwapAdj xs k hk) i ⟨j.val - 1, by omega⟩)
            (f (finCons (homBracket L (finSwapAdj xs k hk i) (finSwapAdj xs k hk j))
              (finRemove ⟨j.val - 1, by omega⟩ (finRemove i (finSwapAdj xs k hk)))))
        else M.zero
      let G := fun (i j : Fin (m + 2)) =>
        if h : i.val < j.val then
          signSmul M (pullPairSignBool xs i ⟨j.val - 1, by omega⟩)
            (f (finCons (homBracket L (xs i) (xs j))
              (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs))))
        else M.zero
      change modFinSum M (finSwapAdj (fun i => modFinSum M (fun j => F i j)) k hk) =
        modFinSum M (fun i => signSmul M (xor true ((xs ⟨k, Nat.lt_of_succ_lt hk⟩).par && (xs ⟨k + 1, hk⟩).par))
          (modFinSum M (fun j => G i j)))
      have hLHS : modFinSum M (finSwapAdj (fun i => modFinSum M (fun j => F i j)) k hk) =
          modFinSum M (fun i => modFinSum M (fun j =>
            let i' : Fin (m + 2) := if i.val = k then ⟨k + 1, hk⟩ else if i.val = k + 1 then ⟨k, Nat.lt_of_succ_lt hk⟩ else i
            let j' : Fin (m + 2) := if j.val = k then ⟨k + 1, hk⟩ else if j.val = k + 1 then ⟨k, Nat.lt_of_succ_lt hk⟩ else j
            F i' j')) := by
        apply modFinSum_congr
        intro i
        have hi_eq : finSwapAdj (fun i => modFinSum M (fun j => F i j)) k hk i =
            modFinSum M (fun j => F (if i.val = k then ⟨k + 1, hk⟩ else if i.val = k + 1 then ⟨k, Nat.lt_of_succ_lt hk⟩ else i) j) := by
          simp only [finSwapAdj]
          split
          · rfl
          · split <;> rfl
        rw [hi_eq, ← modFinSum_swap_adj M _ k hk]
        apply modFinSum_congr
        intro j
        simp only [finSwapAdj]
        split
        · rfl
        · split <;> rfl
      rw [hLHS]
      -- Wait: for (i, j) = (k, k+1), (i', j') = (k+1, k) which has ¬ i' < j', while for (i, j) = (k+1, k), (i', j') = (k, k+1)!
      -- So let's keep the (k, k+1) term at (k, k+1) by splitting the double sum into the (k, k+1) pair and the rest!
      -- Even simpler: prove modFinSum i (modFinSum j (F i' j')) = modFinSum i (modFinSum j (if i=k ∧ j=k+1 then F k (k+1) else if i=k+1 ∧ j=k then 0 else F i' j'))!
      have hswap_kk1 :
          modFinSum M (fun i : Fin (m + 2) => modFinSum M (fun j : Fin (m + 2) =>
            let i' : Fin (m + 2) := if i.val = k then ⟨k + 1, hk⟩ else if i.val = k + 1 then ⟨k, Nat.lt_of_succ_lt hk⟩ else i
            let j' : Fin (m + 2) := if j.val = k then ⟨k + 1, hk⟩ else if j.val = k + 1 then ⟨k, Nat.lt_of_succ_lt hk⟩ else j
            F i' j')) =
          modFinSum M (fun i : Fin (m + 2) => modFinSum M (fun j : Fin (m + 2) =>
            let i' : Fin (m + 2) := if i.val = k then ⟨k + 1, hk⟩ else if i.val = k + 1 then ⟨k, Nat.lt_of_succ_lt hk⟩ else i
            let j' : Fin (m + 2) := if j.val = k then ⟨k + 1, hk⟩ else if j.val = k + 1 then ⟨k, Nat.lt_of_succ_lt hk⟩ else j
            if i.val = k ∧ j.val = k + 1 then F ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩
            else if i.val = k + 1 ∧ j.val = k then M.zero
            else F i' j')) := by
        -- Compare the difference: only (k, k+1) and (k+1, k) differ, and F (k+1) k = 0!
        have hF0 : F ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ = M.zero := by
          simp only [F]
          split
          · dsimp only at *; omega
          · rfl
        -- Pull out i = k and i = k+1 on both sides? Or use modFinSum_remove!
        let A := fun (i j : Fin (m + 2)) =>
          let i' : Fin (m + 2) := if i.val = k then ⟨k + 1, hk⟩ else if i.val = k + 1 then ⟨k, Nat.lt_of_succ_lt hk⟩ else i
          let j' : Fin (m + 2) := if j.val = k then ⟨k + 1, hk⟩ else if j.val = k + 1 then ⟨k, Nat.lt_of_succ_lt hk⟩ else j
          F i' j'
        let B := fun (i j : Fin (m + 2)) =>
          let i' : Fin (m + 2) := if i.val = k then ⟨k + 1, hk⟩ else if i.val = k + 1 then ⟨k, Nat.lt_of_succ_lt hk⟩ else i
          let j' : Fin (m + 2) := if j.val = k then ⟨k + 1, hk⟩ else if j.val = k + 1 then ⟨k, Nat.lt_of_succ_lt hk⟩ else j
          if i.val = k ∧ j.val = k + 1 then F ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩
          else if i.val = k + 1 ∧ j.val = k then M.zero
          else F i' j'
        change modFinSum M (fun i => modFinSum M (fun j => A i j)) =
          modFinSum M (fun i => modFinSum M (fun j => B i j))
        rw [modFinSum_remove M ⟨k, Nat.lt_of_succ_lt hk⟩ (fun i => modFinSum M (fun j => A i j))]
        rw [modFinSum_remove M ⟨k, Nat.lt_of_succ_lt hk⟩ (fun i => modFinSum M (fun j => B i j))]
        rw [modFinSum_remove M ⟨k, by omega⟩ (fun i : Fin (m + 1) => modFinSum M (fun j => A (finSkip ⟨k, Nat.lt_of_succ_lt hk⟩ i) j))]
        rw [modFinSum_remove M ⟨k, by omega⟩ (fun i : Fin (m + 1) => modFinSum M (fun j => B (finSkip ⟨k, Nat.lt_of_succ_lt hk⟩ i) j))]
        have hskip_k : finSkip (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (m + 2)) ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
          apply Fin.ext; simp [finSkip]
        rw [hskip_k]
        have hrest : modFinSum M (fun i : Fin m => modFinSum M (fun j => A (finSkip ⟨k, Nat.lt_of_succ_lt hk⟩ (finSkip ⟨k, by omega⟩ i)) j)) =
            modFinSum M (fun i : Fin m => modFinSum M (fun j => B (finSkip ⟨k, Nat.lt_of_succ_lt hk⟩ (finSkip ⟨k, by omega⟩ i)) j)) := by
          apply modFinSum_congr; intro i; apply modFinSum_congr; intro j
          have hne1 : (finSkip ⟨k, Nat.lt_of_succ_lt hk⟩ (finSkip ⟨k, by omega⟩ i)).val ≠ k := by
            simp only [finSkip]; split <;> dsimp only at * <;> (try split) <;> (try dsimp only at *) <;> omega
          have hne2 : (finSkip ⟨k, Nat.lt_of_succ_lt hk⟩ (finSkip ⟨k, by omega⟩ i)).val ≠ k + 1 := by
            simp only [finSkip]; split <;> dsimp only at * <;> (try split) <;> (try dsimp only at *) <;> omega
          simp [A, B, hne1, hne2]
        rw [hrest, ← M.add_assoc, ← M.add_assoc]
        congr 1
        rw [modFinSum_remove M ⟨k + 1, hk⟩ (fun j => A ⟨k, Nat.lt_of_succ_lt hk⟩ j)]
        rw [modFinSum_remove M ⟨k + 1, hk⟩ (fun j => B ⟨k, Nat.lt_of_succ_lt hk⟩ j)]
        rw [modFinSum_remove M ⟨k, Nat.lt_of_succ_lt hk⟩ (fun j => A ⟨k + 1, hk⟩ j)]
        rw [modFinSum_remove M ⟨k, Nat.lt_of_succ_lt hk⟩ (fun j => B ⟨k + 1, hk⟩ j)]
        have hAk : A ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ = M.zero := by
          simp only [A, ↓reduceIte, Nat.ne_of_gt (Nat.lt_succ_self k)]; exact hF0
        have hBk : B ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ = F ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ := by
          simp [B]
        have hAk1 : A ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ = F ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ := by
          simp [A]
        have hBk1 : B ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ = M.zero := by
          simp [B]
        have hrest1 : modFinSum M (fun j : Fin (m + 1) => A ⟨k, Nat.lt_of_succ_lt hk⟩ (finSkip ⟨k + 1, hk⟩ j)) =
            modFinSum M (fun j : Fin (m + 1) => B ⟨k, Nat.lt_of_succ_lt hk⟩ (finSkip ⟨k + 1, hk⟩ j)) := by
          apply modFinSum_congr; intro j
          have hne : (finSkip ⟨k + 1, hk⟩ j).val ≠ k + 1 := fun h => finSkip_ne ⟨k + 1, hk⟩ j (Fin.ext h)
          simp [A, B, hne]
        have hrest2 : modFinSum M (fun j : Fin (m + 1) => A ⟨k + 1, hk⟩ (finSkip ⟨k, Nat.lt_of_succ_lt hk⟩ j)) =
            modFinSum M (fun j : Fin (m + 1) => B ⟨k + 1, hk⟩ (finSkip ⟨k, Nat.lt_of_succ_lt hk⟩ j)) := by
          apply modFinSum_congr; intro j
          have hne : (finSkip ⟨k, Nat.lt_of_succ_lt hk⟩ j).val ≠ k := fun h => finSkip_ne ⟨k, Nat.lt_of_succ_lt hk⟩ j (Fin.ext h)
          simp [A, B, hne]
        rw [hAk, hBk, hAk1, hBk1, hrest1, hrest2, M.zero_add, M.zero_add]
        rw [M.add_comm (modFinSum M (fun j : Fin (m + 1) => B ⟨k, Nat.lt_of_succ_lt hk⟩ (finSkip ⟨k + 1, hk⟩ j)))]
        rw [M.add_assoc, M.add_assoc]
        congr 1
        exact M.add_comm _ _
      rw [hswap_kk1]
      apply modFinSum_congr
      intro i
      rw [← modFinSum_signSmul]
      apply modFinSum_congr
      intro j
      -- Now term-by-term comparison!
      let sgn := xor true ((xs ⟨k, Nat.lt_of_succ_lt hk⟩).par && (xs ⟨k + 1, hk⟩).par)
      by_cases hik1 : i.val = k ∧ j.val = k + 1
      · rcases hik1 with ⟨hi, hj⟩
        have hi' : i = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext hi
        have hj' : j = ⟨k + 1, hk⟩ := Fin.ext hj
        subst hi'; subst hj'
        simp only [and_self, ↓reduceIte, F, G, Nat.lt_succ_self, ↓reduceDIte]
        have hksub : (⟨k + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hksub]
        have hrem : finRemove ⟨k, by omega⟩ (finRemove ⟨k, Nat.lt_of_succ_lt hk⟩ (finSwapAdj xs k hk)) =
            finRemove ⟨k, by omega⟩ (finRemove ⟨k, Nat.lt_of_succ_lt hk⟩ xs) := by
          rw [finRemove_swapAdj_left xs k hk]
          have := finRemove_finRemove_comm xs ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k, by omega⟩ (Nat.le_refl k)
          exact this.symm
        rw [hrem]
        have hpps : pullPairSignBool (finSwapAdj xs k hk) ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k, by omega⟩ =
            pullPairSignBool xs ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k, by omega⟩ := by
          simp only [pullPairSignBool, pullSignBool, finRemove_swapAdj_left, finSwapAdj, ↓reduceIte]
          rw [finRemove_finSkip_of_le xs ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k, by omega⟩ (Nat.le_refl k)]
          rw [finRemove_finSkip_of_gt xs ⟨k + 1, hk⟩ ⟨k, by omega⟩ (Nat.lt_succ_self k)]
          rw [prefixPar_swapAdj_le xs k hk k (Nat.le_refl k)]
          rw [prefixPar_finRemove_le xs ⟨k + 1, hk⟩ k (by omega)]
          rw [prefixPar_finRemove_ge xs ⟨k, Nat.lt_of_succ_lt hk⟩ k (Nat.le_refl k)]
          rw [prefixPar_succ xs k (Nat.lt_of_succ_lt hk)]
          cases (k % 2 == 1) <;> cases (xs ⟨k, Nat.lt_of_succ_lt hk⟩).par <;>
            cases (xs ⟨k + 1, hk⟩).par <;> cases prefixPar xs k <;> rfl
        rw [hpps, signSmul_signSmul, Bool.xor_comm, ← signSmul_signSmul]
        congr 1
        have hs1 : finSwapAdj xs k hk ⟨k, Nat.lt_of_succ_lt hk⟩ = xs ⟨k + 1, hk⟩ := by simp [finSwapAdj]
        have hs2 : finSwapAdj xs k hk ⟨k + 1, hk⟩ = xs ⟨k, Nat.lt_of_succ_lt hk⟩ := by
          simp [finSwapAdj]
        rw [hs1, hs2]
        have hsk := isSuperAlt_signSmul hf
          (finCons (homBracket L (xs ⟨k, Nat.lt_of_succ_lt hk⟩) (xs ⟨k + 1, hk⟩))
            (finRemove ⟨k, by omega⟩ (finRemove ⟨k, Nat.lt_of_succ_lt hk⟩ xs)))
          ⟨0, Nat.zero_lt_succ m⟩ sgn
          (homBracket L (xs ⟨k, Nat.lt_of_succ_lt hk⟩) (xs ⟨k + 1, hk⟩))
          (homBracket L (xs ⟨k + 1, hk⟩) (xs ⟨k, Nat.lt_of_succ_lt hk⟩))
          (by simp [homBracket, Nat.add_comm])
          (by simp [homBracket, Bool.xor_comm])
          (by
            simp only [homBracket, sgn]
            rw [L.bracket_skew _ _ _ _ _ _ (xs ⟨k + 1, hk⟩).is_hom (xs ⟨k, Nat.lt_of_succ_lt hk⟩).is_hom]
            rw [Bool.and_comm])
        simp only [finUpdate_cons_zero] at hsk
        exact hsk
      · by_cases hik2 : i.val = k + 1 ∧ j.val = k
        · rcases hik2 with ⟨hi, hj⟩
          simp only [hi, hj, and_self, ↓reduceIte, Nat.ne_of_gt (Nat.lt_succ_self k), false_and, G]
          have hnot : ¬ (k + 1 < k) := by omega
          simp [hnot, signSmul_zero]
        · simp only [hik1, hik2, ↓reduceIte]
          let i' : Fin (m + 2) := if i.val = k then ⟨k + 1, hk⟩ else if i.val = k + 1 then ⟨k, Nat.lt_of_succ_lt hk⟩ else i
          let j' : Fin (m + 2) := if j.val = k then ⟨k + 1, hk⟩ else if j.val = k + 1 then ⟨k, Nat.lt_of_succ_lt hk⟩ else j
          change F i' j' = signSmul M sgn (G i j)
          have hlt_iff : i'.val < j'.val ↔ i.val < j.val := by
            simp only [i', j']
            split <;> split <;> try split
            all_goals try split
            all_goals ((try dsimp only); omega)
          have hF_eval : ∀ (a b : Fin (m + 2)) (hab : a.val < b.val),
              F a b = signSmul M (pullPairSignBool (finSwapAdj xs k hk) a ⟨b.val - 1, by omega⟩)
                (f (finCons (homBracket L (finSwapAdj xs k hk a) (finSwapAdj xs k hk b))
                  (finRemove ⟨b.val - 1, by omega⟩ (finRemove a (finSwapAdj xs k hk))))) :=
            fun a b hab => dif_pos hab
          have hG_eval : ∀ (a b : Fin (m + 2)) (hab : a.val < b.val),
              G a b = signSmul M (pullPairSignBool xs a ⟨b.val - 1, by omega⟩)
                (f (finCons (homBracket L (xs a) (xs b))
                  (finRemove ⟨b.val - 1, by omega⟩ (finRemove a xs)))) :=
            fun a b hab => dif_pos hab
          by_cases hij : i.val < j.val
          · have hij' : i'.val < j'.val := hlt_iff.mpr hij
            have hxi' : finSwapAdj xs k hk i' = xs i := by
              simp only [i', finSwapAdj]
              by_cases h1 : i.val = k
              · have hi : i = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext h1
                subst hi; simp
              · by_cases h2 : i.val = k + 1
                · have hi : i = ⟨k + 1, hk⟩ := Fin.ext h2
                  subst hi; simp
                · simp [h1, h2]
            have hxj' : finSwapAdj xs k hk j' = xs j := by
              simp only [j', finSwapAdj]
              by_cases h1 : j.val = k
              · have hj : j = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext h1
                subst hj; simp
              · by_cases h2 : j.val = k + 1
                · have hj : j = ⟨k + 1, hk⟩ := Fin.ext h2
                  subst hj; simp
                · simp [h1, h2]
            -- Case split on whether i ∈ {k, k+1} or j ∈ {k, k+1} or neither
            by_cases hi1 : i.val = k
            · have hi_eq : i = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext hi1
              have hj_gt : k + 1 < j.val := by omega
              have hi'_eq : i' = ⟨k + 1, hk⟩ := by simp [i', hi1]
              have hj'_eq : j' = j := by simp [j', show j.val ≠ k by omega, show j.val ≠ k + 1 by omega]
              rw [hi'_eq] at hij' hxi' ⊢; rw [hj'_eq] at hij' hxj' ⊢
              rw [hi_eq] at hij hxi' ⊢
              rw [hF_eval _ _ hij', hG_eval _ _ hij, hxi', hxj']
              rw [finRemove_swapAdj_right xs k hk]
              rw [pullPairSignBool, pullPairSignBool, pullSignBool_swapAdj_right xs k hk, finRemove_swapAdj_right xs k hk]
              rw [signSmul_signSmul, Bool.xor_assoc]
            · by_cases hi2 : i.val = k + 1
              · have hi_eq : i = ⟨k + 1, hk⟩ := Fin.ext hi2
                have hj_gt : k + 1 < j.val := by omega
                have hi'_eq : i' = ⟨k, Nat.lt_of_succ_lt hk⟩ := by simp [i', hi2]
                have hj'_eq : j' = j := by simp [j', show j.val ≠ k by omega, show j.val ≠ k + 1 by omega]
                rw [hi'_eq] at hij' hxi' ⊢; rw [hj'_eq] at hij' hxj' ⊢
                rw [hi_eq] at hij hxi' ⊢
                rw [hF_eval _ _ hij', hG_eval _ _ hij, hxi', hxj']
                rw [finRemove_swapAdj_left xs k hk]
                rw [pullPairSignBool, pullPairSignBool, pullSignBool_swapAdj_left xs k hk, finRemove_swapAdj_left xs k hk]
                rw [signSmul_signSmul, Bool.xor_assoc]
              · by_cases hj1 : j.val = k
                · have hj_eq : j = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext hj1
                  have hi_lt : i.val < k := by omega
                  have hi'_eq : i' = i := by simp [i', hi1, hi2]
                  have hj'_eq : j' = ⟨k + 1, hk⟩ := by simp [j', hj1]
                  rw [hi'_eq] at hij' hxi' ⊢; rw [hj'_eq] at hij' hxj' ⊢
                  rw [hj_eq] at hij hxj' ⊢
                  rw [hF_eval _ _ hij', hG_eval _ _ hij, hxi', hxj']
                  dsimp only
                  rw [finRemove_swapAdj_lt xs k hk i hi_lt]
                  have hsub1 : (⟨k + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨k - 1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hsub1, finRemove_swapAdj_right (finRemove i xs) (k - 1) (by omega)]
                  rw [pullPairSignBool, pullPairSignBool, pullSignBool_swapAdj_other xs k hk i hi1 hi2]
                  rw [finRemove_swapAdj_lt xs k hk i hi_lt]
                  rw [pullSignBool_swapAdj_right (finRemove i xs) (k - 1) (by omega)]
                  have hp1 : (finRemove i xs ⟨k - 1, by omega⟩).par = (xs ⟨k, Nat.lt_of_succ_lt hk⟩).par := by
                    apply congrArg (fun t => (xs t).par)
                    apply Fin.ext
                    simp only [finSkip]
                    have h1 : ¬ k - 1 < i.val := by omega
                    simp only [h1, ↓reduceIte]
                    omega
                  have hp2 : (finRemove i xs ⟨k - 1 + 1, by omega⟩).par = (xs ⟨k + 1, hk⟩).par := by
                    apply congrArg (fun t => (xs t).par)
                    apply Fin.ext
                    simp only [finSkip]
                    have h1 : ¬ k - 1 + 1 < i.val := by omega
                    simp only [h1, ↓reduceIte]
                    omega
                  rw [hp1, hp2, signSmul_signSmul]
                  congr 1
                  dsimp only [sgn]
                  cases pullSignBool xs i <;> cases ((xs ⟨k, Nat.lt_of_succ_lt hk⟩).par && (xs ⟨k + 1, hk⟩).par) <;> cases pullSignBool (finRemove i xs) ⟨k - 1, by omega⟩ <;> rfl
                · by_cases hj2 : j.val = k + 1
                  · have hj_eq : j = ⟨k + 1, hk⟩ := Fin.ext hj2
                    have hi_lt : i.val < k := by omega
                    have hi'_eq : i' = i := by simp [i', hi1, hi2]
                    have hj'_eq : j' = ⟨k, Nat.lt_of_succ_lt hk⟩ := by simp [j', hj2]
                    rw [hi'_eq] at hij' hxi' ⊢; rw [hj'_eq] at hij' hxj' ⊢
                    rw [hj_eq] at hij hxj' ⊢
                    rw [hF_eval _ _ hij', hG_eval _ _ hij, hxi', hxj']
                    rw [finRemove_swapAdj_lt xs k hk i hi_lt]
                    have hsub1 : (⟨k + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨k - 1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                    rw [finRemove_swapAdj_left (finRemove i xs) (k - 1) (by omega), hsub1]
                    rw [pullPairSignBool, pullPairSignBool, pullSignBool_swapAdj_other xs k hk i hi1 hi2]
                    rw [finRemove_swapAdj_lt xs k hk i hi_lt]
                    rw [pullSignBool_swapAdj_left (finRemove i xs) (k - 1) (by omega)]
                    have hp1 : (finRemove i xs ⟨k - 1, by omega⟩).par = (xs ⟨k, Nat.lt_of_succ_lt hk⟩).par := by
                      apply congrArg (fun t => (xs t).par)
                      apply Fin.ext
                      simp only [finSkip]
                      have h1 : ¬ k - 1 < i.val := by omega
                      simp only [h1, ↓reduceIte]
                      omega
                    have hp2 : (finRemove i xs ⟨k - 1 + 1, by omega⟩).par = (xs ⟨k + 1, hk⟩).par := by
                      apply congrArg (fun t => (xs t).par)
                      apply Fin.ext
                      simp only [finSkip]
                      have h1 : ¬ k - 1 + 1 < i.val := by omega
                      simp only [h1, ↓reduceIte]
                      omega
                    rw [hp1, hp2, signSmul_signSmul]
                    congr 1
                    dsimp only [sgn]
                    cases pullSignBool xs i <;> cases ((xs ⟨k, Nat.lt_of_succ_lt hk⟩).par && (xs ⟨k + 1, hk⟩).par) <;> cases pullSignBool (finRemove i xs) ⟨k - 1 + 1, by omega⟩ <;> rfl
                  · -- Neither i nor j is in {k, k+1}
                    have hi'_eq : i' = i := by simp [i', hi1, hi2]
                    have hj'_eq : j' = j := by simp [j', hj1, hj2]
                    rw [hi'_eq] at hij' hxi' ⊢; rw [hj'_eq] at hij' hxj' ⊢
                    rw [hF_eval _ _ hij', hG_eval _ _ hij, hxi', hxj']
                    rw [pullPairSignBool, pullPairSignBool, pullSignBool_swapAdj_other xs k hk i hi1 hi2]
                    by_cases h1 : k + 1 < i.val
                    · -- k < k+1 < i < j
                      rw [finRemove_swapAdj_gt xs k hk i h1]
                      rw [pullSignBool_swapAdj_other (finRemove i xs) k (by omega) ⟨j.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
                      rw [finRemove_swapAdj_gt (finRemove i xs) k (by omega) ⟨j.val - 1, by omega⟩ (by dsimp only; omega)]
                      have hcons : finCons (homBracket L (xs i) (xs j)) (finSwapAdj (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs)) k (by omega)) =
                          finSwapAdj (finCons (homBracket L (xs i) (xs j)) (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs))) (k + 1) (by omega) := by
                        funext t; rcases t with ⟨tv, ht⟩; cases tv with
                        | zero => simp [finCons, finSwapAdj]
                        | succ tv' =>
                          simp only [finCons, finSwapAdj]
                          by_cases h1' : tv' = k
                          · simp [h1']
                          · by_cases h2' : tv' = k + 1
                            · simp [h2']
                            · simp [h1', h2']
                      rw [hcons, hf.2.2 _ (k + 1) (by omega)]
                      have hp1 : (finCons (homBracket L (xs i) (xs j)) (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs)) ⟨k + 1, by omega⟩).par =
                          (xs ⟨k, Nat.lt_of_succ_lt hk⟩).par := by
                        simp only [finCons, finRemove, finSkip]
                        have hlt1 : k < j.val - 1 := by omega
                        have hlt2 : k < i.val := by omega
                        simp [hlt1, hlt2]
                      have hp2 : (finCons (homBracket L (xs i) (xs j)) (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs)) ⟨k + 2, by omega⟩).par =
                          (xs ⟨k + 1, hk⟩).par := by
                        simp only [finCons, finRemove, finSkip]
                        have hlt1 : k + 1 < j.val - 1 := by omega
                        have hlt2 : k + 1 < i.val := by omega
                        simp [hlt1, hlt2]
                      rw [hp1, hp2, signSmul_signSmul, signSmul_signSmul, Bool.xor_comm]
                    · have hfc_pos : ∀ (X : HomInput L) (G : Fin m → HomInput L) (a : Nat) (ha : a < m + 1) (hpos : 0 < a),
                          finCons X G ⟨a, ha⟩ = G ⟨a - 1, by omega⟩ := by
                        intro X G a ha hpos
                        cases a with
                        | zero => omega
                        | succ a' => rfl
                      have hskip_val : ∀ {n : Nat} (a : Fin (n + 1)) (b : Fin n),
                          (finSkip a b).val = if b.val < a.val then b.val else b.val + 1 := by
                        intro n a b; dsimp only [finSkip]; split <;> rfl
                      by_cases h2 : j.val < k
                      · -- i < j < k < k+1
                        have hi_lt : i.val < k := by omega
                        rw [finRemove_swapAdj_lt xs k hk i hi_lt]
                        rw [pullSignBool_swapAdj_other (finRemove i xs) (k - 1) (by omega) ⟨j.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
                        rw [finRemove_swapAdj_lt (finRemove i xs) (k - 1) (by omega) ⟨j.val - 1, by omega⟩ (by dsimp only; omega)]
                        have hcons : finCons (homBracket L (xs i) (xs j)) (finSwapAdj (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs)) (k - 1 - 1) (by omega)) =
                            finSwapAdj (finCons (homBracket L (xs i) (xs j)) (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs))) (k - 1) (by omega) := by
                          funext t; rcases t with ⟨tv, ht⟩; cases tv with
                          | zero =>
                            dsimp only [finCons, finSwapAdj]
                            rw [if_neg (show ¬ (0 : Nat) = k - 1 by omega), if_neg (show ¬ (0 : Nat) = k - 1 + 1 by omega)]
                          | succ tv' =>
                            dsimp only [finCons, finSwapAdj]
                            by_cases h1' : tv' = k - 1 - 1
                            · rw [if_pos h1', if_pos (show tv' + 1 = k - 1 by omega)]
                              apply congrArg (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs))
                              apply Fin.ext; dsimp only; omega
                            · by_cases h2' : tv' = k - 1 - 1 + 1
                              · rw [if_neg h1', if_pos h2', if_neg (show ¬ tv' + 1 = k - 1 by omega), if_pos (show tv' + 1 = k - 1 + 1 by omega)]
                                exact (hfc_pos (homBracket L (xs i) (xs j)) (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs)) (k - 1) (by omega) (by omega)).symm
                              · rw [if_neg h1', if_neg h2', if_neg (show ¬ tv' + 1 = k - 1 by omega), if_neg (show ¬ tv' + 1 = k - 1 + 1 by omega)]
                        rw [hcons, hf.2.2 _ (k - 1) (by omega)]
                        have hp1 : (finCons (homBracket L (xs i) (xs j)) (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs)) ⟨k - 1, by omega⟩).par =
                            (xs ⟨k, Nat.lt_of_succ_lt hk⟩).par := by
                          rw [hfc_pos _ _ (k - 1) _ (by omega)]
                          dsimp only [finRemove]
                          apply congrArg (fun t => (xs t).par)
                          apply Fin.ext
                          rw [hskip_val, hskip_val]; dsimp only
                          rw [if_neg (show ¬ k - 1 - 1 < j.val - 1 by omega), if_neg (show ¬ k - 1 - 1 + 1 < i.val by omega)]
                          omega
                        have hp2 : (finCons (homBracket L (xs i) (xs j)) (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs)) ⟨k - 1 + 1, by omega⟩).par =
                            (xs ⟨k + 1, hk⟩).par := by
                          dsimp only [finCons, finRemove]
                          apply congrArg (fun t => (xs t).par)
                          apply Fin.ext
                          rw [hskip_val, hskip_val]; dsimp only
                          rw [if_neg (show ¬ k - 1 < j.val - 1 by omega), if_neg (show ¬ k - 1 + 1 < i.val by omega)]
                          omega
                        rw [hp1, hp2, signSmul_signSmul, signSmul_signSmul, Bool.xor_comm]
                      · -- i < k < k+1 < j
                        have hi_lt : i.val < k := by omega
                        have hj_gt : k + 1 < j.val := by omega
                        rw [finRemove_swapAdj_lt xs k hk i hi_lt]
                        rw [pullSignBool_swapAdj_other (finRemove i xs) (k - 1) (by omega) ⟨j.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
                        rw [finRemove_swapAdj_gt (finRemove i xs) (k - 1) (by omega) ⟨j.val - 1, by omega⟩ (by dsimp only; omega)]
                        have hcons : finCons (homBracket L (xs i) (xs j)) (finSwapAdj (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs)) (k - 1) (by omega)) =
                            finSwapAdj (finCons (homBracket L (xs i) (xs j)) (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs))) k (by omega) := by
                          funext t; rcases t with ⟨tv, ht⟩; cases tv with
                          | zero =>
                            dsimp only [finCons, finSwapAdj]
                            rw [if_neg (show ¬ (0 : Nat) = k by omega), if_neg (show ¬ (0 : Nat) = k + 1 by omega)]
                          | succ tv' =>
                            dsimp only [finCons, finSwapAdj]
                            by_cases h1' : tv' = k - 1
                            · rw [if_pos h1', if_pos (show tv' + 1 = k by omega)]
                              apply congrArg (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs))
                              apply Fin.ext; dsimp only; omega
                            · by_cases h2' : tv' = k - 1 + 1
                              · rw [if_neg h1', if_pos h2', if_neg (show ¬ tv' + 1 = k by omega), if_pos (show tv' + 1 = k + 1 by omega)]
                                exact (hfc_pos (homBracket L (xs i) (xs j)) (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs)) k (by omega) (by omega)).symm
                              · rw [if_neg h1', if_neg h2', if_neg (show ¬ tv' + 1 = k by omega), if_neg (show ¬ tv' + 1 = k + 1 by omega)]
                        rw [hcons, hf.2.2 _ k (by omega)]
                        have hp1 : (finCons (homBracket L (xs i) (xs j)) (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs)) ⟨k, by omega⟩).par =
                            (xs ⟨k, Nat.lt_of_succ_lt hk⟩).par := by
                          rw [hfc_pos _ _ k _ (by omega)]
                          dsimp only [finRemove]
                          apply congrArg (fun t => (xs t).par)
                          apply Fin.ext
                          rw [hskip_val, hskip_val]; dsimp only
                          rw [if_pos (show k - 1 < j.val - 1 by omega), if_neg (show ¬ k - 1 < i.val by omega)]
                          omega
                        have hp2 : (finCons (homBracket L (xs i) (xs j)) (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs)) ⟨k + 1, by omega⟩).par =
                            (xs ⟨k + 1, hk⟩).par := by
                          dsimp only [finCons, finRemove]
                          apply congrArg (fun t => (xs t).par)
                          apply Fin.ext
                          rw [hskip_val, hskip_val]; dsimp only
                          rw [if_pos (show k < j.val - 1 by omega), if_neg (show ¬ k < i.val by omega)]
                        rw [hp1, hp2, signSmul_signSmul, signSmul_signSmul, Bool.xor_comm]
          · have hnot' : ¬ i'.val < j'.val := fun h => hij (hlt_iff.mp h)
            rw [show F i' j' = M.zero from dif_neg hnot', show G i j = M.zero from dif_neg hij, signSmul_zero]

lemma isSuperAlt_add {M : RMod R} {n : Nat}
    {f g : (Fin n → HomInput L) → M.Carrier}
    (hf : IsSuperAltMultilinear L M f) (hg : IsSuperAltMultilinear L M g) :
    IsSuperAltMultilinear L M (fun xs => M.add (f xs) (g xs)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro xs i x y hd hp
    dsimp only
    rw [hf.1 xs i x y hd hp, hg.1 xs i x y hd hp]
    exact mod_add_add_add_comm M _ _ _ _
  · intro xs i r x
    dsimp only
    rw [hf.2.1 xs i r x, hg.2.1 xs i r x, M.smul_add]
  · intro xs i hi
    dsimp only
    rw [hf.2.2 xs i hi, hg.2.2 xs i hi, signSmul_add]

lemma dTrivRaw_isScalarCochain {p n : Nat} {f : (Fin n → HomInput L) → R.Carrier}
    (hf : IsScalarCochain L p n f) :
    IsScalarCochain L p (n + 1) (dTrivRaw L (rModSelf R) f) := by
  refine ⟨dTrivRaw_isSuperAlt hf.1, ?_⟩
  intro xs hdeg
  cases n with
  | zero => rfl
  | succ m =>
    simp only [dTrivRaw]
    have h0 : modFinSum (rModSelf R) (fun i : Fin (m + 2) =>
        modFinSum (rModSelf R) (fun j' : Fin (m + 1) =>
          if i.val ≤ j'.val then
            signSmul (rModSelf R) (pullPairSignBool xs i j')
              (f (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))))
          else (rModSelf R).zero)) = (rModSelf R).zero := by
      apply modFinSum_zero
      intro i
      apply modFinSum_zero
      intro j'
      split
      · exact Eq.trans (congrArg (signSmul (rModSelf R) _) (hf.2 _ (by rw [totalDeg_dTriv_arg]; exact hdeg))) (signSmul_zero (rModSelf R) _)
      · rfl
    rw [h0, mod_neg_zero (rModSelf R)]
    rfl

lemma dTrivRaw_isAdjCochain {m : Int} {n : Nat} {f : (Fin n → HomInput L) → L.mod.Carrier}
    (hf : IsAdjCochain L m n f) :
    IsAdjCochain L m (n + 1) (dTrivRaw L L.mod f) := by
  refine ⟨dTrivRaw_isSuperAlt hf.1, ?_⟩
  intro xs
  cases n with
  | zero => exact L.deg_zero _
  | succ k =>
    simp only [dTrivRaw]
    apply L.deg_neg
    apply modFinSum_deg
    intro i
    apply modFinSum_deg
    intro j'
    split
    · apply deg_signSmul
      have h := hf.2 (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))
      rw [totalDeg_dTriv_arg] at h
      exact h
    · exact L.deg_zero _

lemma dAdjRaw_isAdjCochain {m : Int} {n : Nat} {f : (Fin n → HomInput L) → L.mod.Carrier}
    (hf : IsAdjCochain L m n f) :
    IsAdjCochain L m (n + 1) (dAdjRaw L f) := by
  refine ⟨dAdjRaw_isSuperAlt hf.1, ?_⟩
  intro xs
  simp only [dAdjRaw]
  apply modFinSum_deg
  intro i
  apply deg_signSmul
  have h1 := L.bracket_deg (xs i).deg (Int.ofNat (totalDeg (finRemove i xs)) + m) (xs i).par
    (xs i).val (f (finRemove i xs)) (xs i).is_hom (hf.2 (finRemove i xs))
  have hdeg : Int.ofNat (xs i).deg + (Int.ofNat (totalDeg (finRemove i xs)) + m) =
      Int.ofNat (totalDeg xs) + m := by
    have htd := totalDeg_remove i xs
    rw [htd]
    simp only [Int.ofNat_eq_natCast]
    omega
  rw [hdeg] at h1
  exact h1

lemma dCERaw_isAdjCochain {m : Int} {n : Nat} {f : (Fin n → HomInput L) → L.mod.Carrier}
    (hf : IsAdjCochain L m n f) :
    IsAdjCochain L m (n + 1) (dCERaw L f) := by
  refine ⟨isSuperAlt_add (dTrivRaw_isAdjCochain hf).1 (dAdjRaw_isAdjCochain hf).1, ?_⟩
  intro xs
  exact L.deg_add _ _ _ ((dTrivRaw_isAdjCochain hf).2 xs) ((dAdjRaw_isAdjCochain hf).2 xs)

lemma dTrivRaw_inFilt {p n : Nat} {f : (Fin n → HomInput L) → L.mod.Carrier}
    (hf : InFilt L p f) :
    InFilt L p (dTrivRaw L L.mod f) := by
  intro xs hlt
  cases n with
  | zero => rfl
  | succ k =>
    simp only [dTrivRaw]
    have h0 : modFinSum L.mod (fun i : Fin (k + 2) =>
        modFinSum L.mod (fun j' : Fin (k + 1) =>
          if i.val ≤ j'.val then
            signSmul L.mod (pullPairSignBool xs i j')
              (f (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))))
          else L.mod.zero)) = L.mod.zero := by
      apply modFinSum_zero
      intro i
      apply modFinSum_zero
      intro j'
      split
      · rw [hf _ (by rw [totalDeg_dTriv_arg]; exact hlt), signSmul_zero]
      · rfl
    rw [h0, mod_neg_zero]

lemma dAdjRaw_inFilt {p n : Nat} {f : (Fin n → HomInput L) → L.mod.Carrier}
    (hf : InFilt L p f) :
    InFilt L (p + 1) (dAdjRaw L f) := by
  intro xs hlt
  simp only [dAdjRaw]
  apply modFinSum_zero
  intro i
  have htd := totalDeg_remove i xs
  have hpos := (xs i).deg_pos
  have hrem : totalDeg (finRemove i xs) < p := by omega
  rw [hf _ hrem, bracket_zero_right, signSmul_zero]

lemma dCERaw_inFilt {p n : Nat} {f : (Fin n → HomInput L) → L.mod.Carrier}
    (hf : InFilt L p f) :
    InFilt L p (dCERaw L f) := by
  intro xs hlt
  simp only [dCERaw]
  rw [dTrivRaw_inFilt hf xs hlt, dAdjRaw_inFilt hf xs (by omega), L.mod.zero_add]

end Preserve

-- Section 4: dTrivRaw^2 = 0 and dCERaw^2 = 0

section SquareZero

variable {R : CommRingData} {L : PosGradedLieSuperAlg R}

lemma dTrivRaw_add {M : RMod R} {n : Nat}
    (f g : (Fin n → HomInput L) → M.Carrier) (xs : Fin (n + 1) → HomInput L) :
    dTrivRaw L M (fun ys => M.add (f ys) (g ys)) xs =
      M.add (dTrivRaw L M f xs) (dTrivRaw L M g xs) := by
  cases n with
  | zero => simp [dTrivRaw, M.zero_add]
  | succ m =>
    simp only [dTrivRaw]
    rw [← mod_neg_add_distrib, ← modFinSum_add]
    congr 1
    apply modFinSum_congr
    intro i
    rw [← modFinSum_add]
    apply modFinSum_congr
    intro j'
    split
    · rw [signSmul_add]
    · rw [M.zero_add]

lemma dAdjRaw_add {n : Nat}
    (f g : (Fin n → HomInput L) → L.mod.Carrier) (xs : Fin (n + 1) → HomInput L) :
    dAdjRaw L (fun ys => L.mod.add (f ys) (g ys)) xs =
      L.mod.add (dAdjRaw L f xs) (dAdjRaw L g xs) := by
  simp only [dAdjRaw]
  rw [← modFinSum_add]
  apply modFinSum_congr
  intro i
  rw [L.bracket_add_right, signSmul_add]

lemma dTrivRaw_zero {M : RMod R} {n : Nat} (xs : Fin (n + 1) → HomInput L) :
    dTrivRaw L M (fun _ : Fin n → HomInput L => M.zero) xs = M.zero := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [dTrivRaw]
    have h0 : modFinSum M (fun i : Fin (m + 2) =>
        modFinSum M (fun j' : Fin (m + 1) =>
          if i.val ≤ j'.val then signSmul M (pullPairSignBool xs i j') M.zero else M.zero)) = M.zero := by
      apply modFinSum_zero; intro i; apply modFinSum_zero; intro j'
      split
      · exact signSmul_zero M _
      · rfl
    rw [h0, mod_neg_zero]

-- Canonical triple and quadruple sum helpers

lemma modFinSum_triple_expand {M : RMod R} {n : Nat}
    (F : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → M.Carrier) :
    modFinSum M (fun i : Fin (n + 2) => modFinSum M (fun j' : Fin (n + 1) =>
      if i.val ≤ j'.val then
        modFinSum M (fun k' : Fin n => F i (finSkip i j') (finSkip i (finSkip j' k')))
      else M.zero)) =
    modFinSum M (fun b : Fin (n + 2) => modFinSum M (fun c : Fin (n + 2) => modFinSum M (fun a : Fin (n + 2) =>
      if b.val < c.val ∧ a ≠ b ∧ a ≠ c then F b c a else M.zero))) := by
  apply modFinSum_congr
  intro i
  symm
  rw [modFinSum_remove_zero M i _ (by apply modFinSum_zero; intro a; simp)]
  apply modFinSum_congr
  intro j'
  by_cases hij : i.val ≤ j'.val
  · have hlt : i.val < (finSkip i j').val := by simp only [finSkip]; split <;> dsimp <;> omega
    simp only [hij, ↓reduceIte]
    rw [modFinSum_remove_zero M i _ (by simp)]
    rw [modFinSum_remove_zero M j' _ (by simp)]
    apply modFinSum_congr
    intro k'
    have h1 : finSkip i (finSkip j' k') ≠ i := finSkip_ne i _
    have h2 : finSkip i (finSkip j' k') ≠ finSkip i j' := fun h => finSkip_ne j' k' (finSkip_inj i h)
    simp [hlt, h1, h2]
  · have hnot : ¬ i.val < (finSkip i j').val := by simp only [finSkip]; split <;> dsimp <;> omega
    simp only [hij, ↓reduceIte]
    exact modFinSum_zero M _ (fun a => by simp [hnot])

lemma modFinSum_triple_expand_adj {M : RMod R} {n : Nat}
    (F : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → M.Carrier) :
    modFinSum M (fun a : Fin (n + 2) => modFinSum M (fun u : Fin (n + 1) => modFinSum M (fun v' : Fin n =>
      if u.val ≤ v'.val then F (finSkip a u) (finSkip a (finSkip u v')) a else M.zero))) =
    modFinSum M (fun b : Fin (n + 2) => modFinSum M (fun c : Fin (n + 2) => modFinSum M (fun a : Fin (n + 2) =>
      if b.val < c.val ∧ a ≠ b ∧ a ≠ c then F b c a else M.zero))) := by
  have h1 : ∀ a : Fin (n + 2),
      modFinSum M (fun u : Fin (n + 1) => modFinSum M (fun v' : Fin n =>
        if u.val ≤ v'.val then F (finSkip a u) (finSkip a (finSkip u v')) a else M.zero)) =
      modFinSum M (fun b : Fin (n + 2) => modFinSum M (fun c : Fin (n + 2) =>
        if b.val < c.val ∧ a ≠ b ∧ a ≠ c then F b c a else M.zero)) := by
    intro a
    rw [modFinSum_pair_lt_eq (M := M) (n := n) (fun u w => F (finSkip a u) (finSkip a w) a)]
    symm
    rw [modFinSum_remove_zero M a _ (by apply modFinSum_zero; intro c; simp)]
    apply modFinSum_congr
    intro u
    rw [modFinSum_remove_zero M a _ (by simp)]
    apply modFinSum_congr
    intro w
    have hne1 : a ≠ finSkip a u := Ne.symm (finSkip_ne a u)
    have hne2 : a ≠ finSkip a w := Ne.symm (finSkip_ne a w)
    simp only [hne1, hne2, finSkip_lt_iff, and_true, ne_eq, not_false_eq_true]
  have h2 : modFinSum M (fun a : Fin (n + 2) => modFinSum M (fun u : Fin (n + 1) => modFinSum M (fun v' : Fin n =>
      if u.val ≤ v'.val then F (finSkip a u) (finSkip a (finSkip u v')) a else M.zero))) =
    modFinSum M (fun a : Fin (n + 2) => modFinSum M (fun b : Fin (n + 2) => modFinSum M (fun c : Fin (n + 2) =>
      if b.val < c.val ∧ a ≠ b ∧ a ≠ c then F b c a else M.zero))) :=
    modFinSum_congr M h1
  rw [h2]
  rw [modFinSum_comm M (fun a b => modFinSum M (fun c => if b.val < c.val ∧ a ≠ b ∧ a ≠ c then F b c a else M.zero))]
  apply modFinSum_congr
  intro b
  rw [modFinSum_comm M (fun a c => if b.val < c.val ∧ a ≠ b ∧ a ≠ c then F b c a else M.zero)]

lemma modFinSum_quad_expand {M : RMod R} {n : Nat}
    (F : Fin (n + 3) → Fin (n + 3) → Fin (n + 3) → Fin (n + 3) → M.Carrier) :
    modFinSum M (fun i : Fin (n + 3) => modFinSum M (fun j' : Fin (n + 2) =>
      if i.val ≤ j'.val then
        modFinSum M (fun a' : Fin (n + 1) => modFinSum M (fun b'' : Fin n =>
          if a'.val ≤ b''.val then
            F i (finSkip i j') (finSkip i (finSkip j' a')) (finSkip i (finSkip j' (finSkip a' b'')))
          else M.zero))
      else M.zero)) =
    modFinSum M (fun a : Fin (n + 3) => modFinSum M (fun b : Fin (n + 3) =>
      modFinSum M (fun c : Fin (n + 3) => modFinSum M (fun d : Fin (n + 3) =>
        if a.val < b.val ∧ c.val < d.val ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b then F a b c d else M.zero)))) := by
  apply modFinSum_congr
  intro i
  symm
  rw [modFinSum_remove_zero M i _ (by
    apply modFinSum_zero; intro c; apply modFinSum_zero; intro d; simp)]
  apply modFinSum_congr
  intro j'
  by_cases hij : i.val ≤ j'.val
  · have hlt : i.val < (finSkip i j').val := by simp only [finSkip]; split <;> dsimp <;> omega
    simp only [hij, ↓reduceIte]
    rw [modFinSum_pair_lt_eq (M := M) (n := n)
      (fun a' c' => F i (finSkip i j') (finSkip i (finSkip j' a')) (finSkip i (finSkip j' c')))]
    rw [modFinSum_remove_zero M i _ (by apply modFinSum_zero; intro d; simp)]
    rw [modFinSum_remove_zero M j' _ (by apply modFinSum_zero; intro d; simp)]
    apply modFinSum_congr
    intro a'
    rw [modFinSum_remove_zero M i _ (by simp)]
    rw [modFinSum_remove_zero M j' _ (by simp)]
    apply modFinSum_congr
    intro c'
    have h1 : finSkip i (finSkip j' a') ≠ i := finSkip_ne i _
    have h2 : finSkip i (finSkip j' a') ≠ finSkip i j' := fun h => finSkip_ne j' a' (finSkip_inj i h)
    have h3 : finSkip i (finSkip j' c') ≠ i := finSkip_ne i _
    have h4 : finSkip i (finSkip j' c') ≠ finSkip i j' := fun h => finSkip_ne j' c' (finSkip_inj i h)
    simp only [hlt, h1, h2, h3, h4, finSkip_lt_iff, and_true, true_and, ne_eq, not_false_eq_true]
  · have hnot : ¬ i.val < (finSkip i j').val := by simp only [finSkip]; split <;> dsimp <;> omega
    simp only [hij, ↓reduceIte]
    apply modFinSum_zero; intro c; apply modFinSum_zero; intro d; simp [hnot]

-- Removing three elements and canonical triple sign

def removeIdx {n : Nat} (i : Fin (n + 1)) (k : Fin (n + 1)) (h : k ≠ i) : Fin n :=
  if hlt : k.val < i.val then ⟨k.val, by omega⟩
  else ⟨k.val - 1, by
    have hne : k.val ≠ i.val := fun heq => h (Fin.ext heq)
    omega⟩

lemma finSkip_removeIdx {n : Nat} (i k : Fin (n + 1)) (h : k ≠ i) :
    finSkip i (removeIdx i k h) = k := by
  apply Fin.ext
  simp only [removeIdx, finSkip]
  by_cases hlt : k.val < i.val
  · simp [hlt]
  · have hne : k.val ≠ i.val := fun heq => h (Fin.ext heq)
    have hnot : ¬ k.val - 1 < i.val := by omega
    simp [hlt, hnot]
    omega

lemma removeIdx_finSkip {n : Nat} (i : Fin (n + 1)) (k : Fin n) (h : finSkip i k ≠ i := finSkip_ne i k) :
    removeIdx i (finSkip i k) h = k := by
  apply finSkip_inj i
  exact finSkip_removeIdx i (finSkip i k) h

def pullTripleSign {n : Nat} (xs : Fin (n + 2) → HomInput L)
    (b c a : Fin (n + 2)) (hbc : b ≠ c) (hab : a ≠ b) (hac : a ≠ c) : Bool :=
  let j' := removeIdx b c (Ne.symm hbc)
  let a1 := removeIdx b a hab
  have ha1 : a1 ≠ j' := fun h => hac (by
    have := congrArg (finSkip b) h
    rw [finSkip_removeIdx, finSkip_removeIdx] at this
    exact this)
  let k' := removeIdx j' a1 ha1
  xor (pullPairSignBool xs b j') (pullSignBool (finRemove j' (finRemove b xs)) k')

def removeTriple {α : Type} {n : Nat} (xs : Fin (n + 2) → α)
    (b c a : Fin (n + 2)) (hbc : b ≠ c) (hab : a ≠ b) (hac : a ≠ c) : Fin (n - 1) → α :=
  match n with
  | 0 => fun k => Fin.elim0 k
  | m + 1 =>
    let j' := removeIdx b c (Ne.symm hbc)
    let a1 := removeIdx b a hab
    have ha1 : a1 ≠ j' := fun h => hac (by
      have := congrArg (finSkip b) h
      rw [finSkip_removeIdx, finSkip_removeIdx] at this
      exact this)
    let k' := removeIdx j' a1 ha1
    finRemove k' (finRemove j' (finRemove b xs))

lemma pullSignBool_finRemove_lt {n : Nat} (xs : Fin (n + 1) → HomInput L)
    (i k : Fin (n + 1)) (h : k.val < i.val) :
    pullSignBool (finRemove i xs) ⟨k.val, by omega⟩ = pullSignBool xs k := by
  simp only [pullSignBool]
  have hv : finRemove i xs ⟨k.val, by omega⟩ = xs k := by
    simp only [finRemove, finSkip, h, ↓reduceIte]
  rw [hv, prefixPar_finRemove_le xs i k.val (by omega)]

lemma pullSignBool_finRemove_gt {n : Nat} (xs : Fin (n + 1) → HomInput L)
    (i k : Fin (n + 1)) (h : i.val < k.val) :
    pullSignBool (finRemove i xs) ⟨k.val - 1, by omega⟩ =
      xor true (xor ((xs k).par && (xs i).par) (pullSignBool xs k)) := by
  simp only [pullSignBool]
  have hv : finRemove i xs ⟨k.val - 1, by omega⟩ = xs k := by
    simp only [finRemove, finSkip]
    have hnot : ¬ k.val - 1 < i.val := by omega
    have heq : k.val - 1 + 1 = k.val := by omega
    simp [hnot, heq]
  rw [hv]
  have hge : i.val ≤ k.val - 1 := by omega
  rw [prefixPar_finRemove_ge xs i (k.val - 1) hge]
  have heq : k.val - 1 + 1 = k.val := by omega
  rw [heq]
  have hmod : ((k.val - 1) % 2 == 1) = xor true (k.val % 2 == 1) := by
    have h2 : (k.val - 1) % 2 = 0 ∨ (k.val - 1) % 2 = 1 := by omega
    rcases h2 with h2 | h2
    · have hk2 : k.val % 2 = 1 := by omega
      simp [h2, hk2]
    · have hk2 : k.val % 2 = 0 := by omega
      simp [h2, hk2]
  rw [hmod]
  cases (k.val % 2 == 1) <;> cases (xs k).par <;> cases (xs i).par <;> cases prefixPar xs k.val <;> rfl

lemma pullSignBool_finRemove_general {n : Nat} (xs : Fin (n + 1) → HomInput L)
    (i k : Fin (n + 1)) (h : k ≠ i) :
    pullSignBool (finRemove i xs) (removeIdx i k h) =
      if k.val < i.val then pullSignBool xs k
      else xor true (xor ((xs k).par && (xs i).par) (pullSignBool xs k)) := by
  by_cases hlt : k.val < i.val
  · simp only [removeIdx, hlt, ↓reduceDIte, ↓reduceIte]
    exact pullSignBool_finRemove_lt xs i k hlt
  · have hgt : i.val < k.val := by
      have : k.val ≠ i.val := fun heq => h (Fin.ext heq)
      omega
    simp only [removeIdx, hlt, ↓reduceDIte, ↓reduceIte]
    exact pullSignBool_finRemove_gt xs i k hgt

lemma pullTripleSign_explicit {n : Nat} (xs : Fin (n + 2) → HomInput L)
    (b c a : Fin (n + 2)) (hbc : b ≠ c) (hab : a ≠ b) (hac : a ≠ c) :
    pullTripleSign xs b c a hbc hab hac =
      xor (pullSignBool xs b)
        (xor (if c.val < b.val then pullSignBool xs c
              else xor true (xor ((xs c).par && (xs b).par) (pullSignBool xs c)))
          (xor (if a.val < b.val then false else xor true ((xs a).par && (xs b).par))
            (xor (if a.val < c.val then false else xor true ((xs a).par && (xs c).par))
              (pullSignBool xs a)))) := by
  simp only [pullTripleSign, pullPairSignBool]
  rw [pullSignBool_finRemove_general xs b c (Ne.symm hbc)]
  rw [pullSignBool_finRemove_general (finRemove b xs) (removeIdx b c (Ne.symm hbc)) (removeIdx b a hab)]
  have ha1_val : (removeIdx b a hab).val < (removeIdx b c (Ne.symm hbc)).val ↔ a.val < c.val := by
    have h1 := finSkip_lt_iff b (removeIdx b a hab) (removeIdx b c (Ne.symm hbc))
    rw [finSkip_removeIdx, finSkip_removeIdx] at h1
    exact h1.symm
  have hva : (finRemove b xs (removeIdx b a hab)).par = (xs a).par := by
    simp only [finRemove, finSkip_removeIdx]
  have hvc : (finRemove b xs (removeIdx b c (Ne.symm hbc))).par = (xs c).par := by
    simp only [finRemove, finSkip_removeIdx]
  rw [hva, hvc, pullSignBool_finRemove_general xs b a hab]
  generalize (if c.val < b.val then pullSignBool xs c else xor true (xor ((xs c).par && (xs b).par) (pullSignBool xs c))) = sc
  by_cases h1 : a.val < c.val
  · have h1' : (removeIdx b a hab).val < (removeIdx b c (Ne.symm hbc)).val := ha1_val.mpr h1
    simp only [h1, h1', ↓reduceIte]
    by_cases h2 : a.val < b.val
    · simp only [h2, ↓reduceIte]
      cases pullSignBool xs b <;> cases pullSignBool xs a <;> cases sc <;> rfl
    · simp only [h2, ↓reduceIte]
      cases pullSignBool xs b <;> cases pullSignBool xs a <;> cases (xs a).par <;> cases (xs b).par <;> cases sc <;> rfl
  · have h1' : ¬ (removeIdx b a hab).val < (removeIdx b c (Ne.symm hbc)).val := fun h => h1 (ha1_val.mp h)
    simp only [h1, h1', ↓reduceIte]
    by_cases h2 : a.val < b.val
    · simp only [h2, ↓reduceIte]
      cases pullSignBool xs b <;> cases pullSignBool xs a <;> cases (xs a).par <;> cases (xs c).par <;> cases sc <;> rfl
    · simp only [h2, ↓reduceIte]
      cases pullSignBool xs b <;> cases pullSignBool xs a <;> cases (xs a).par <;> cases (xs b).par <;> cases (xs c).par <;> cases sc <;> rfl

lemma pullTripleSign_cycle {n : Nat} (xs : Fin (n + 2) → HomInput L)
    (b c a : Fin (n + 2)) (hbc : b.val < c.val) (hab : a ≠ b) (hac : a ≠ c) :
    pullTripleSign xs a b c hab (Ne.symm hac) (Ne.symm (by intro h; have := congrArg Fin.val h; omega)) =
      xor (pullTripleSign xs b c a (by intro h; have := congrArg Fin.val h; omega) hab hac)
        ((xs a).par && xor (xs b).par (xs c).par) := by
  have hbc_ne : b ≠ c := fun h => by have := congrArg Fin.val h; omega
  rw [pullTripleSign_explicit xs a b c hab (Ne.symm hac) (Ne.symm hbc_ne)]
  rw [pullTripleSign_explicit xs b c a hbc_ne hab hac]
  have h1 : ¬ c.val < b.val := by omega
  have h2 : ¬ c.val < a.val ↔ a.val < c.val := by
    have : a.val ≠ c.val := fun h => hac (Fin.ext h)
    omega
  have h3 : b.val < a.val ↔ ¬ a.val < b.val := by
    have : a.val ≠ b.val := fun h => hab (Fin.ext h)
    omega
  have h4 : c.val < a.val ↔ ¬ a.val < c.val := by
    have : a.val ≠ c.val := fun h => hac (Fin.ext h)
    omega
  simp only [h1, ↓reduceIte]
  by_cases hba : a.val < b.val
  · have hca : a.val < c.val := by omega
    have hba' : ¬ b.val < a.val := by omega
    have hca' : ¬ c.val < a.val := by omega
    simp only [hba, hca, hba', hca', ↓reduceIte]
    cases pullSignBool xs a <;> cases pullSignBool xs b <;> cases pullSignBool xs c <;>
      cases (xs a).par <;> cases (xs b).par <;> cases (xs c).par <;> rfl
  · by_cases hca : a.val < c.val
    · have hba' : b.val < a.val := h3.mpr hba
      have hca' : ¬ c.val < a.val := by omega
      simp only [hba, hca, hba', hca', ↓reduceIte]
      cases pullSignBool xs a <;> cases pullSignBool xs b <;> cases pullSignBool xs c <;>
        cases (xs a).par <;> cases (xs b).par <;> cases (xs c).par <;> rfl
    · have hba' : b.val < a.val := h3.mpr hba
      have hca' : c.val < a.val := h4.mpr hca
      simp only [hba, hca, hba', hca', ↓reduceIte]
      cases pullSignBool xs a <;> cases pullSignBool xs b <;> cases pullSignBool xs c <;>
        cases (xs a).par <;> cases (xs b).par <;> cases (xs c).par <;> rfl

lemma pullTripleSign_uv_w {n : Nat} (xs : Fin (n + 2) → HomInput L)
    (u v w : Fin (n + 2)) (huv : u.val < v.val) (hvw : v.val < w.val) :
    pullTripleSign xs u w v (by intro h; have := congrArg Fin.val h; omega)
      (by intro h; have := congrArg Fin.val h; omega) (by intro h; have := congrArg Fin.val h; omega) =
    xor (pullTripleSign xs u v w (by intro h; have := congrArg Fin.val h; omega)
      (by intro h; have := congrArg Fin.val h; omega) (by intro h; have := congrArg Fin.val h; omega))
      (xor true ((xs v).par && (xs w).par)) := by
  rw [pullTripleSign_explicit, pullTripleSign_explicit]
  have h1 : ¬ w.val < u.val := by omega
  have h2 : ¬ v.val < u.val := by omega
  have h3 : ¬ w.val < v.val := by omega
  simp only [h1, h2, h3, hvw, ↓reduceIte]
  cases pullSignBool xs u <;> cases pullSignBool xs v <;> cases pullSignBool xs w <;>
    cases (xs u).par <;> cases (xs v).par <;> cases (xs w).par <;> rfl

lemma pullTripleSign_vw_u {n : Nat} (xs : Fin (n + 2) → HomInput L)
    (u v w : Fin (n + 2)) (huv : u.val < v.val) (hvw : v.val < w.val) :
    pullTripleSign xs v w u (by intro h; have := congrArg Fin.val h; omega)
      (by intro h; have := congrArg Fin.val h; omega) (by intro h; have := congrArg Fin.val h; omega) =
    xor (pullTripleSign xs u v w (by intro h; have := congrArg Fin.val h; omega)
      (by intro h; have := congrArg Fin.val h; omega) (by intro h; have := congrArg Fin.val h; omega))
      ((xs u).par && xor (xs v).par (xs w).par) := by
  rw [pullTripleSign_explicit, pullTripleSign_explicit]
  have h1 : ¬ w.val < v.val := by omega
  have h2 : ¬ v.val < u.val := by omega
  have h3 : ¬ w.val < u.val := by omega
  have h4 : u.val < w.val := by omega
  simp only [h1, h2, h3, h4, huv, ↓reduceIte]
  cases pullSignBool xs u <;> cases pullSignBool xs v <;> cases pullSignBool xs w <;>
    cases (xs u).par <;> cases (xs v).par <;> cases (xs w).par <;> rfl

lemma finRemove_triple_comm1 {α : Type} {n : Nat} (xs : Fin (n + 3) → α)
    (b c a : Fin (n + 3)) (hbc : b.val < c.val) (hab : a ≠ b) (hac : a ≠ c) :
    let j' := removeIdx b c (by intro h; have := congrArg Fin.val h; omega)
    let a1 := removeIdx b a hab
    let k' := removeIdx j' a1 (fun h => hac (by
      have := congrArg (finSkip b) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this; exact this))
    let u := removeIdx a b (Ne.symm hab)
    let c1 := removeIdx a c (Ne.symm hac)
    let v' := removeIdx u c1 (fun h => by
      have := congrArg (finSkip a) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this
      have := congrArg Fin.val this; omega)
    finRemove k' (finRemove j' (finRemove b xs)) = finRemove v' (finRemove u (finRemove a xs)) := by
  intro j' a1 k' u c1 v'
  funext t
  simp only [finRemove]
  congr 1
  -- Both sides are the t-th element of Fin (n+3) skipping {a, b, c}!
  -- Prove by showing finSkip b (finSkip j' (finSkip k' t)) and finSkip a (finSkip u (finSkip v' t))
  -- both equal the unique strictly increasing enumeration of Fin (n+3) \ {a, b, c}.
  -- Even simpler: direct case split on relative order of a, b, c!
  have hskip_eq : ∀ {m : Nat} (x y : Fin (m + 2)) (hxy : x ≠ y) (z : Fin m),
      finSkip x (finSkip (removeIdx x y (Ne.symm hxy)) z) =
        finSkip y (finSkip (removeIdx y x hxy) z) := by
    intro m x y hxy z
    by_cases hlt : x.val < y.val
    · have h1 : removeIdx x y (Ne.symm hxy) = ⟨y.val - 1, by omega⟩ := by
        simp [removeIdx, show ¬ y.val < x.val by omega]
      have h2 : removeIdx y x hxy = ⟨x.val, by omega⟩ := by
        simp [removeIdx, hlt]
      rw [h1, h2]
      have hcomm := finSkip_finSkip_comm x ⟨y.val - 1, by omega⟩ (by dsimp only; omega) z
      have hy : (⟨y.val - 1 + 1, by omega⟩ : Fin (m + 2)) = y := Fin.ext (by dsimp; omega)
      rw [hy] at hcomm
      exact hcomm
    · have hgt : y.val < x.val := by
        have : x.val ≠ y.val := fun h => hxy (Fin.ext h); omega
      have h1 : removeIdx x y (Ne.symm hxy) = ⟨y.val, by omega⟩ := by
        simp [removeIdx, hgt]
      have h2 : removeIdx y x hxy = ⟨x.val - 1, by omega⟩ := by
        simp [removeIdx, show ¬ x.val < y.val by omega]
      rw [h1, h2]
      have hcomm := finSkip_finSkip_comm y ⟨x.val - 1, by omega⟩ (by dsimp only; omega) z
      have hx : (⟨x.val - 1 + 1, by omega⟩ : Fin (m + 2)) = x := Fin.ext (by dsimp; omega)
      rw [hx] at hcomm
      exact hcomm.symm
  -- First swap j' and a1 inside finSkip b
  have ha1_ne_j' : j' ≠ a1 := fun h => hac (by
    have := congrArg (finSkip b) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this; exact this.symm)
  rw [hskip_eq j' a1 ha1_ne_j' t]
  -- Now we have finSkip b (finSkip a1 (finSkip (removeIdx a1 j' _) t))
  -- Swap b and a
  rw [hskip_eq b a (Ne.symm hab) (finSkip (removeIdx a1 j' ha1_ne_j') t)]
  -- Now both sides start with finSkip a (finSkip u ...)
  -- Show removeIdx a1 j' ha1_ne_j' = v'
  have hrv : removeIdx a1 j' ha1_ne_j' = v' := by
    apply finSkip_inj u
    apply finSkip_inj a
    have hL : finSkip a (finSkip u (removeIdx a1 j' ha1_ne_j')) = c := by
      rw [← hskip_eq b a (Ne.symm hab) (removeIdx a1 j' ha1_ne_j')]
      rw [finSkip_removeIdx, finSkip_removeIdx]
    have hR : finSkip a (finSkip u v') = c := by
      rw [finSkip_removeIdx, finSkip_removeIdx]
    rw [hL, hR]
  rw [hrv]

lemma finRemove_triple_comm2 {α : Type} {n : Nat} (xs : Fin (n + 3) → α)
    (u v w : Fin (n + 3)) (huv : u.val < v.val) (hvw : v.val < w.val) :
    let j1 := removeIdx u v (by intro h; have := congrArg Fin.val h; omega)
    let w1 := removeIdx u w (by intro h; have := congrArg Fin.val h; omega)
    let k1 := removeIdx j1 w1 (by intro h; have := congrArg (finSkip u) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this; have := congrArg Fin.val this; omega)
    let j2 := removeIdx u w (by intro h; have := congrArg Fin.val h; omega)
    let v2 := removeIdx u v (by intro h; have := congrArg Fin.val h; omega)
    let k2 := removeIdx j2 v2 (by intro h; have := congrArg (finSkip u) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this; have := congrArg Fin.val this; omega)
    finRemove k1 (finRemove j1 (finRemove u xs)) = finRemove k2 (finRemove j2 (finRemove u xs)) := by
  intro j1 w1 k1 j2 v2 k2
  funext t
  simp only [finRemove]
  congr 1
  congr 1
  have hj1_lt_w1 : j1.val < w1.val := by
    have h := finSkip_lt_iff u j1 w1
    rw [finSkip_removeIdx, finSkip_removeIdx] at h
    exact h.mp hvw
  have hk1 : k1 = ⟨w1.val - 1, by omega⟩ := by
    simp only [k1, removeIdx, show ¬ w1.val < j1.val by omega, ↓reduceDIte]
  have hk2 : k2 = ⟨j1.val, by omega⟩ := by
    have hv2 : v2 = j1 := rfl
    have hj2 : j2 = w1 := rfl
    simp only [k2, removeIdx, hv2, hj2, hj1_lt_w1, ↓reduceDIte]
  rw [hk1, hk2]
  have hcomm := finSkip_finSkip_comm j1 ⟨w1.val - 1, by omega⟩ (by dsimp only; omega) t
  have hw1 : (⟨w1.val - 1 + 1, by omega⟩ : Fin (n + 2)) = j2 := Fin.ext (by dsimp; omega)
  rw [hw1] at hcomm
  exact hcomm

lemma removeIdx_finSkip2 {n : Nat} (i : Fin (n + 2)) (j' : Fin (n + 1)) (k' : Fin n)
    (h1 : finSkip i j' ≠ i) (h2 : finSkip i (finSkip j' k') ≠ i)
    (h3 : removeIdx i (finSkip i (finSkip j' k')) h2 ≠ removeIdx i (finSkip i j') h1) :
    removeIdx (removeIdx i (finSkip i j') h1) (removeIdx i (finSkip i (finSkip j' k')) h2) h3 = k' := by
  apply finSkip_inj (removeIdx i (finSkip i j') h1)
  rw [finSkip_removeIdx]
  apply finSkip_inj i
  rw [finSkip_removeIdx, removeIdx_finSkip]

lemma removeIdx_finSkip3 {n : Nat} (i : Fin (n + 3)) (j' : Fin (n + 2)) (a' : Fin (n + 1)) (b'' : Fin n)
    (h1 : finSkip i j' ≠ i)
    (h2 : finSkip i (finSkip j' a') ≠ i)
    (h3 : finSkip i (finSkip j' (finSkip a' b'')) ≠ i)
    (h4 : removeIdx i (finSkip i (finSkip j' a')) h2 ≠ removeIdx i (finSkip i j') h1)
    (h5 : removeIdx i (finSkip i (finSkip j' (finSkip a' b''))) h3 ≠ removeIdx i (finSkip i j') h1)
    (h6 : removeIdx (removeIdx i (finSkip i j') h1) (removeIdx i (finSkip i (finSkip j' (finSkip a' b''))) h3) h5 ≠
          removeIdx (removeIdx i (finSkip i j') h1) (removeIdx i (finSkip i (finSkip j' a')) h2) h4) :
    removeIdx
      (removeIdx (removeIdx i (finSkip i j') h1) (removeIdx i (finSkip i (finSkip j' a')) h2) h4)
      (removeIdx (removeIdx i (finSkip i j') h1) (removeIdx i (finSkip i (finSkip j' (finSkip a' b''))) h3) h5) h6 = b'' := by
  apply finSkip_inj (removeIdx (removeIdx i (finSkip i j') h1) (removeIdx i (finSkip i (finSkip j' a')) h2) h4)
  rw [finSkip_removeIdx]
  apply finSkip_inj (removeIdx i (finSkip i j') h1)
  rw [finSkip_removeIdx, removeIdx_finSkip2]
  apply finSkip_inj i
  rw [finSkip_removeIdx, removeIdx_finSkip]

-- Proof of dTrivRaw (dTrivRaw f) = 0

lemma dTrivRaw_sq_zero_part1 {M : RMod R} {m : Nat}
    {f : (Fin (m + 1) → HomInput L) → M.Carrier} (hf : IsSuperAltMultilinear L M f)
    (xs : Fin (m + 3) → HomInput L) :
    modFinSum M (fun i : Fin (m + 3) => modFinSum M (fun j' : Fin (m + 2) =>
      if i.val ≤ j'.val then
        modFinSum M (fun k' : Fin (m + 1) =>
          signSmul M (xor (pullPairSignBool xs i j')
            (pullSignBool (finRemove j' (finRemove i xs)) k'))
            (f (finCons (homBracket L (homBracket L (xs i) (finRemove i xs j'))
              (finRemove j' (finRemove i xs) k'))
              (finRemove k' (finRemove j' (finRemove i xs))))))
      else M.zero)) = M.zero := by
  let T : Fin (m + 3) → Fin (m + 3) → Fin (m + 3) → M.Carrier := fun b c a =>
    if h : b ≠ c ∧ a ≠ b ∧ a ≠ c then
      let j' := removeIdx b c (Ne.symm h.1)
      let a1 := removeIdx b a h.2.1
      let k' := removeIdx j' a1 (fun heq => h.2.2 (by
        have := congrArg (finSkip b) heq; rw [finSkip_removeIdx, finSkip_removeIdx] at this; exact this))
      signSmul M (pullTripleSign xs b c a h.1 h.2.1 h.2.2)
        (f (finCons (homBracket L (homBracket L (xs b) (xs c)) (xs a))
          (finRemove k' (finRemove j' (finRemove b xs)))))
    else M.zero
  have hLHS : modFinSum M (fun i : Fin (m + 3) => modFinSum M (fun j' : Fin (m + 2) =>
      if i.val ≤ j'.val then
        modFinSum M (fun k' : Fin (m + 1) =>
          signSmul M (xor (pullPairSignBool xs i j')
            (pullSignBool (finRemove j' (finRemove i xs)) k'))
            (f (finCons (homBracket L (homBracket L (xs i) (finRemove i xs j'))
              (finRemove j' (finRemove i xs) k'))
              (finRemove k' (finRemove j' (finRemove i xs))))))
      else M.zero)) =
    modFinSum M (fun b : Fin (m + 3) => modFinSum M (fun c : Fin (m + 3) => modFinSum M (fun a : Fin (m + 3) =>
      if b.val < c.val ∧ a ≠ b ∧ a ≠ c then T b c a else M.zero))) := by
    rw [← modFinSum_triple_expand T]
    apply modFinSum_congr; intro i
    apply modFinSum_congr; intro j'
    by_cases hij : i.val ≤ j'.val
    · simp only [hij, ↓reduceIte]
      apply modFinSum_congr; intro k'
      have h1 : i ≠ finSkip i j' := Ne.symm (finSkip_ne i j')
      have h2 : finSkip i (finSkip j' k') ≠ i := finSkip_ne i _
      have h3 : finSkip i (finSkip j' k') ≠ finSkip i j' := fun h => finSkip_ne j' k' (finSkip_inj i h)
      simp only [T]
      rw [dif_pos ⟨h1, h2, h3⟩]
      simp only [pullTripleSign, removeIdx_finSkip]
      rfl
    · simp [hij]
  rw [hLHS]
  -- Split b < c ∧ a ≠ b ∧ a ≠ c into (a < b < c), (b < a < c), (b < c < a)
  have hsplit : ∀ b c a : Fin (m + 3),
      (if b.val < c.val ∧ a ≠ b ∧ a ≠ c then T b c a else M.zero) =
      M.add (if a.val < b.val ∧ b.val < c.val then T b c a else M.zero)
        (M.add (if b.val < a.val ∧ a.val < c.val then T b c a else M.zero)
          (if b.val < c.val ∧ c.val < a.val then T b c a else M.zero)) := by
    intro b c a
    by_cases hbc : b.val < c.val
    · by_cases hab : a.val < b.val
      · have hne1 : a ≠ b := fun h => by have := congrArg Fin.val h; omega
        have hne2 : a ≠ c := fun h => by have := congrArg Fin.val h; omega
        have h2 : ¬ (b.val < a.val ∧ a.val < c.val) := by omega
        have h3 : ¬ c.val < a.val := by omega
        simp [hbc, hab, hne1, hne2, h2, h3, M.zero_add, mod_add_zero]
      · by_cases hac : a.val < c.val
        · by_cases heq : a = b
          · subst heq
            have h2 : ¬ (a.val < c.val ∧ c.val < a.val) := by omega
            simp [h2, M.zero_add]
          · have hlt : b.val < a.val := by have : a.val ≠ b.val := fun h => heq (Fin.ext h); omega
            have hne2 : a ≠ c := fun h => by have := congrArg Fin.val h; omega
            have h3 : ¬ c.val < a.val := by omega
            simp [hbc, hab, hac, hlt, heq, hne2, h3, M.zero_add, mod_add_zero]
        · by_cases heq : a = c
          · subst heq
            have h1 : ¬ (a.val < b.val ∧ b.val < a.val) := by omega
            simp [h1, M.zero_add]
          · have hgt : c.val < a.val := by have : a.val ≠ c.val := fun h => heq (Fin.ext h); omega
            have hne1 : a ≠ b := fun h => by have := congrArg Fin.val h; omega
            simp [hbc, hab, hac, hgt, heq, hne1, M.zero_add]
    · have h2 : ¬ (b.val < a.val ∧ a.val < c.val) := by omega
      simp [hbc, h2, M.zero_add]
  have h1 : modFinSum M (fun b => modFinSum M (fun c => modFinSum M (fun a =>
      if b.val < c.val ∧ a ≠ b ∧ a ≠ c then T b c a else M.zero))) =
    M.add
      (modFinSum M (fun b => modFinSum M (fun c => modFinSum M (fun a =>
        if a.val < b.val ∧ b.val < c.val then T b c a else M.zero))))
      (M.add
        (modFinSum M (fun b => modFinSum M (fun c => modFinSum M (fun a =>
          if b.val < a.val ∧ a.val < c.val then T b c a else M.zero))))
        (modFinSum M (fun b => modFinSum M (fun c => modFinSum M (fun a =>
          if b.val < c.val ∧ c.val < a.val then T b c a else M.zero))))) := by
    rw [← modFinSum_add, ← modFinSum_add]
    apply modFinSum_congr; intro b
    rw [← modFinSum_add, ← modFinSum_add]
    apply modFinSum_congr; intro c
    rw [← modFinSum_add, ← modFinSum_add]
    apply modFinSum_congr; intro a
    exact hsplit b c a
  rw [h1]
  -- Reorder dummy variables in first two sums so all three are ∑ u, ∑ v, ∑ w, (if u < v ∧ v < w ...)
  have hS1 : modFinSum M (fun b => modFinSum M (fun c => modFinSum M (fun a =>
      if a.val < b.val ∧ b.val < c.val then T b c a else M.zero))) =
    modFinSum M (fun u => modFinSum M (fun v => modFinSum M (fun w =>
      if u.val < v.val ∧ v.val < w.val then T v w u else M.zero))) := by
    have hstep1 : modFinSum M (fun b => modFinSum M (fun c => modFinSum M (fun a =>
        if a.val < b.val ∧ b.val < c.val then T b c a else M.zero))) =
      modFinSum M (fun b => modFinSum M (fun a => modFinSum M (fun c =>
        if a.val < b.val ∧ b.val < c.val then T b c a else M.zero))) := by
      apply modFinSum_congr; intro b; exact modFinSum_comm M _
    rw [hstep1]
    exact modFinSum_comm M (fun b a => modFinSum M (fun c => if a.val < b.val ∧ b.val < c.val then T b c a else M.zero))
  have hS2 : modFinSum M (fun b => modFinSum M (fun c => modFinSum M (fun a =>
      if b.val < a.val ∧ a.val < c.val then T b c a else M.zero))) =
    modFinSum M (fun u => modFinSum M (fun v => modFinSum M (fun w =>
      if u.val < v.val ∧ v.val < w.val then T u w v else M.zero))) := by
    apply modFinSum_congr; intro u
    exact modFinSum_comm M (fun c a => if u.val < a.val ∧ a.val < c.val then T u c a else M.zero)
  rw [hS1, hS2, ← modFinSum_add, ← modFinSum_add]
  apply modFinSum_zero; intro u
  rw [← modFinSum_add, ← modFinSum_add]
  apply modFinSum_zero; intro v
  rw [← modFinSum_add, ← modFinSum_add]
  apply modFinSum_zero; intro w
  by_cases huvw : u.val < v.val ∧ v.val < w.val
  · rcases huvw with ⟨huv, hvw⟩
    simp only [huv, hvw, and_self, ↓reduceIte]
    have huv_ne : u ≠ v := fun h => by have := congrArg Fin.val h; omega
    have hvw_ne : v ≠ w := fun h => by have := congrArg Fin.val h; omega
    have huw_ne : u ≠ w := fun h => by have := congrArg Fin.val h; omega
    simp only [T]
    rw [dif_pos ⟨hvw_ne, huv_ne, huw_ne⟩]
    rw [dif_pos ⟨huw_ne, Ne.symm huv_ne, hvw_ne⟩]
    rw [dif_pos ⟨huv_ne, Ne.symm huw_ne, Ne.symm hvw_ne⟩]
    -- All three finRemove triples are equal!
    have hrem1 := finRemove_triple_comm1 xs v w u hvw huv_ne huw_ne
    have hrem2 := finRemove_triple_comm2 xs u v w huv hvw
    -- Rewrite all three removed tuples to the (u, v, w) one
    rw [hrem1, ← hrem2]
    -- Relate the signs to pullTripleSign xs u v w
    rw [pullTripleSign_vw_u xs u v w huv hvw]
    rw [pullTripleSign_uv_w xs u v w huv hvw]
    let s0 := pullTripleSign xs u v w huv_ne (Ne.symm huw_ne) (Ne.symm hvw_ne)
    let j1 := removeIdx u v (Ne.symm huv_ne)
    let w1 := removeIdx u w (Ne.symm huw_ne)
    let k1 := removeIdx j1 w1 (fun h => hvw_ne (by
      have := congrArg (finSkip u) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this; exact this.symm))
    let rest := finRemove k1 (finRemove j1 (finRemove u xs))
    let x := xs u; let y := xs v; let z := xs w
    rw [← signSmul_signSmul, ← signSmul_signSmul, ← signSmul_add, ← signSmul_add]
    have hsum_zero :
        M.add (signSmul M (x.par && xor y.par z.par) (f (finCons (homBracket L (homBracket L y z) x) rest)))
          (M.add (signSmul M (xor true (y.par && z.par)) (f (finCons (homBracket L (homBracket L x z) y) rest)))
            (f (finCons (homBracket L (homBracket L x y) z) rest))) = M.zero := by
      -- Express each of the 3 homBrackets in terms of the Jacobi identity!
      -- Term 1: signSmul (x.par && xor y.par z.par) [[y, z], x] = -[x, [y, z]]
      have ht1 : signSmul M (x.par && xor y.par z.par) (f (finCons (homBracket L (homBracket L y z) x) rest)) =
          M.neg (f (finCons (homBracket L x (homBracket L y z)) rest)) := by
        have hval := isSuperAlt_signSmul hf (finCons (homBracket L x (homBracket L y z)) rest)
          ⟨0, Nat.zero_lt_succ m⟩ (xor true (x.par && xor y.par z.par))
          (homBracket L x (homBracket L y z)) (homBracket L (homBracket L y z) x)
          (by simp [homBracket]; omega)
          (by simp [homBracket]; cases x.par <;> cases y.par <;> cases z.par <;> rfl)
          (by
            show L.bracket (L.bracket y.val z.val) x.val =
              signSmul L.mod (xor true (x.par && xor y.par z.par)) (L.bracket x.val (L.bracket y.val z.val))
            rw [L.bracket_skew _ _ _ _ _ _ (L.bracket_hom _ _ _ _ _ _ y.is_hom z.is_hom) x.is_hom]
            rw [Bool.and_comm])
        simp only [finUpdate_cons_zero] at hval
        rw [hval, signSmul_signSmul]
        have hxor : xor (x.par && xor y.par z.par) (xor true (x.par && xor y.par z.par)) = true := by
          cases x.par <;> cases y.par <;> cases z.par <;> rfl
        rw [hxor, signSmul_true]
      -- Term 2: signSmul (xor true (y.par && z.par)) [[x, z], y] = signSmul (x.par && y.par) [y, [x, z]]
      have ht2 : signSmul M (xor true (y.par && z.par)) (f (finCons (homBracket L (homBracket L x z) y) rest)) =
          signSmul M (x.par && y.par) (f (finCons (homBracket L y (homBracket L x z)) rest)) := by
        have hval := isSuperAlt_signSmul hf (finCons (homBracket L y (homBracket L x z)) rest)
          ⟨0, Nat.zero_lt_succ m⟩ (xor true (y.par && xor x.par z.par))
          (homBracket L y (homBracket L x z)) (homBracket L (homBracket L x z) y)
          (by simp [homBracket]; omega)
          (by simp [homBracket]; cases x.par <;> cases y.par <;> cases z.par <;> rfl)
          (by
            show L.bracket (L.bracket x.val z.val) y.val =
              signSmul L.mod (xor true (y.par && xor x.par z.par)) (L.bracket y.val (L.bracket x.val z.val))
            rw [L.bracket_skew _ _ _ _ _ _ (L.bracket_hom _ _ _ _ _ _ x.is_hom z.is_hom) y.is_hom]
            rw [Bool.and_comm])
        simp only [finUpdate_cons_zero] at hval
        rw [hval, signSmul_signSmul]
        have hxor : xor (xor true (y.par && z.par)) (xor true (y.par && xor x.par z.par)) = (x.par && y.par) := by
          cases x.par <;> cases y.par <;> cases z.par <;> rfl
        rw [hxor]
      rw [ht1, ht2]
      -- Now use bracket_jacobi: [x, [y, z]] = [[x, y], z] + signSmul (x.par && y.par) [y, [x, z]]
      let s_yxz : HomInput L :=
        { deg := y.deg + (x.deg + z.deg)
          deg_pos := by have := y.deg_pos; omega
          par := xor y.par (xor x.par z.par)
          val := signSmul L.mod (x.par && y.par) (L.bracket y.val (L.bracket x.val z.val))
          is_hom := by
            cases hxy : x.par && y.par
            · exact (homBracket L y (homBracket L x z)).is_hom
            · exact L.hom_neg _ _ _ (homBracket L y (homBracket L x z)).is_hom }
      have hjac_eq : homBracket L x (homBracket L y z) =
          homAdd L (homBracket L (homBracket L x y) z) s_yxz
            (by simp [homBracket, s_yxz]; omega)
            (by simp [homBracket, s_yxz]; cases x.par <;> cases y.par <;> cases z.par <;> rfl) := by
        cases h1 : homBracket L x (homBracket L y z)
        cases h2 : homAdd L (homBracket L (homBracket L x y) z) s_yxz
            (by simp [homBracket, s_yxz]; omega)
            (by simp [homBracket, s_yxz]; cases x.par <;> cases y.par <;> cases z.par <;> rfl)
        have hdeg : (homBracket L x (homBracket L y z)).deg =
            (homAdd L (homBracket L (homBracket L x y) z) s_yxz
              (by simp [homBracket, s_yxz]; omega)
              (by simp [homBracket, s_yxz]; cases x.par <;> cases y.par <;> cases z.par <;> rfl)).deg := by
          simp [homBracket, homAdd]; omega
        have hpar : (homBracket L x (homBracket L y z)).par =
            (homAdd L (homBracket L (homBracket L x y) z) s_yxz
              (by simp [homBracket, s_yxz]; omega)
              (by simp [homBracket, s_yxz]; cases x.par <;> cases y.par <;> cases z.par <;> rfl)).par := by
          simp [homBracket, homAdd]
        have hval : (homBracket L x (homBracket L y z)).val =
            (homAdd L (homBracket L (homBracket L x y) z) s_yxz
              (by simp [homBracket, s_yxz]; omega)
              (by simp [homBracket, s_yxz]; cases x.par <;> cases y.par <;> cases z.par <;> rfl)).val := by
          simp only [homBracket, homAdd, s_yxz]
          exact L.bracket_jacobi x.deg y.deg z.deg x.par y.par z.par x.val y.val z.val x.is_hom y.is_hom z.is_hom
        rw [h1, h2] at hdeg hpar hval
        simp only at hdeg hpar hval
        subst hdeg; subst hpar; subst hval; rfl
      have hadd := hf.1 (finCons (homBracket L (homBracket L x y) z) rest) ⟨0, Nat.zero_lt_succ m⟩
        (homBracket L (homBracket L x y) z) s_yxz
        (by simp [homBracket, s_yxz]; omega)
        (by simp [homBracket, s_yxz]; cases x.par <;> cases y.par <;> cases z.par <;> rfl)
      simp only [finUpdate_cons_zero] at hadd
      have hs_yxz : f (finCons s_yxz rest) =
          signSmul M (x.par && y.par) (f (finCons (homBracket L y (homBracket L x z)) rest)) := by
        have h := isSuperAlt_signSmul hf (finCons (homBracket L y (homBracket L x z)) rest)
          ⟨0, Nat.zero_lt_succ m⟩ (x.par && y.par) (homBracket L y (homBracket L x z)) s_yxz
          rfl rfl rfl
        simp only [finUpdate_cons_zero] at h
        exact h
      rw [hjac_eq, hadd, hs_yxz, M.add_comm (signSmul M (x.par && y.par) _), mod_neg_add]
    rw [hsum_zero, signSmul_zero]
  · simp [huvw, M.zero_add]

lemma pullQuadSign_swap {n : Nat} (xs : Fin (n + 3) → HomInput L)
    (a b c d : Fin (n + 3))
    (hab : a.val < b.val) (hcd : c.val < d.val)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    let j1 := removeIdx a b (by intro h; have := congrArg Fin.val h; omega)
    let c1 := removeIdx a c hca
    let d1 := removeIdx a d hda
    let c2 := removeIdx j1 c1 (fun h => hcb (by have := congrArg (finSkip a) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this; exact this))
    let d2 := removeIdx j1 d1 (fun h => hdb (by have := congrArg (finSkip a) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this; exact this))
    let d3 := removeIdx c2 d2 (fun h => by
      have := congrArg (finSkip j1) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this
      have := congrArg (finSkip a) this; rw [finSkip_removeIdx, finSkip_removeIdx] at this
      have := congrArg Fin.val this; omega)
    let j1' := removeIdx c d (by intro h; have := congrArg Fin.val h; omega)
    let a1' := removeIdx c a (Ne.symm hca)
    let b1' := removeIdx c b (Ne.symm hcb)
    let a2' := removeIdx j1' a1' (fun h => hda (by have := congrArg (finSkip c) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this; exact this.symm))
    let b2' := removeIdx j1' b1' (fun h => hdb (by have := congrArg (finSkip c) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this; exact this.symm))
    let b3' := removeIdx a2' b2' (fun h => by
      have := congrArg (finSkip j1') h; rw [finSkip_removeIdx, finSkip_removeIdx] at this
      have := congrArg (finSkip c) this; rw [finSkip_removeIdx, finSkip_removeIdx] at this
      have := congrArg Fin.val this; omega)
    xor (pullPairSignBool xs a j1) (pullPairSignBool (finRemove j1 (finRemove a xs)) c2 d3) =
      xor (xor (pullPairSignBool xs c j1') (pullPairSignBool (finRemove j1' (finRemove c xs)) a2' b3'))
        (xor (xs a).par (xs b).par && xor (xs c).par (xs d).par) := by
  intro j1 c1 d1 c2 d2 d3 j1' a1' b1' a2' b2' b3'
  -- Express both sides using pullSignBool_finRemove_general!
  have expand_quad : ∀ (x y z w : Fin (n + 3)) (hxy : x.val < y.val) (hzw : z.val < w.val)
      (hzx : z ≠ x) (hzy : z ≠ y) (hwx : w ≠ x) (hwy : w ≠ y),
      let jy := removeIdx x y (by intro h; have := congrArg Fin.val h; omega)
      let zx := removeIdx x z hzx
      let wx := removeIdx x w hwx
      let zxy := removeIdx jy zx (fun h => hzy (by have := congrArg (finSkip x) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this; exact this))
      let wxy := removeIdx jy wx (fun h => hwy (by have := congrArg (finSkip x) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this; exact this))
      let wxyz := removeIdx zxy wxy (fun h => by
        have := congrArg (finSkip jy) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this
        have := congrArg (finSkip x) this; rw [finSkip_removeIdx, finSkip_removeIdx] at this
        have := congrArg Fin.val this; omega)
      xor (pullPairSignBool xs x jy) (pullPairSignBool (finRemove jy (finRemove x xs)) zxy wxyz) =
        xor (pullSignBool xs x)
          (xor (pullSignBool xs y)
            (xor (pullSignBool xs z)
              (xor (pullSignBool xs w)
                (xor ((xs y).par && (xs x).par)
                  (xor ((xs w).par && (xs z).par)
                    (xor (if z.val < x.val then false else xor true ((xs z).par && (xs x).par))
                      (xor (if z.val < y.val then false else xor true ((xs z).par && (xs y).par))
                        (xor (if w.val < x.val then false else xor true ((xs w).par && (xs x).par))
                          (if w.val < y.val then false else xor true ((xs w).par && (xs y).par)))))))))) := by
    intro x y z w hxy hzw hzx hzy hwx hwy jy zx wx zxy wxy wxyz
    simp only [pullPairSignBool]
    have h_y : pullSignBool (finRemove x xs) jy = xor true (xor ((xs y).par && (xs x).par) (pullSignBool xs y)) := by
      rw [pullSignBool_finRemove_general xs x y]
      have : ¬ y.val < x.val := by omega
      simp [this]
    have h_zxy : pullSignBool (finRemove jy (finRemove x xs)) zxy =
        xor (if z.val < x.val then false else xor true ((xs z).par && (xs x).par))
          (xor (if z.val < y.val then false else xor true ((xs z).par && (xs y).par)) (pullSignBool xs z)) := by
      rw [pullSignBool_finRemove_general (finRemove x xs) jy zx]
      have hlt_zy : zx.val < jy.val ↔ z.val < y.val := by
        have h := finSkip_lt_iff x zx jy; rw [finSkip_removeIdx, finSkip_removeIdx] at h; exact h.symm
      have hvz : (finRemove x xs zx).par = (xs z).par := by simp [finRemove, zx, finSkip_removeIdx]
      have hvy : (finRemove x xs jy).par = (xs y).par := by simp [finRemove, jy, finSkip_removeIdx]
      rw [hvz, hvy, pullSignBool_finRemove_general xs x z hzx]
      by_cases h1 : z.val < y.val
      · have h1' : zx.val < jy.val := hlt_zy.mpr h1
        simp only [h1, h1', ↓reduceIte]
        by_cases h2 : z.val < x.val
        · simp [h2]
        · simp only [h2, ↓reduceIte]
          cases (xs z).par <;> cases (xs x).par <;> cases pullSignBool xs z <;> rfl
      · have h1' : ¬ zx.val < jy.val := fun h => h1 (hlt_zy.mp h)
        simp only [h1, h1', ↓reduceIte]
        by_cases h2 : z.val < x.val
        · simp only [h2, ↓reduceIte]
          cases (xs z).par <;> cases (xs y).par <;> cases pullSignBool xs z <;> rfl
        · simp only [h2, ↓reduceIte]
          cases (xs z).par <;> cases (xs x).par <;> cases (xs y).par <;> cases pullSignBool xs z <;> rfl
    have h_wxyz : pullSignBool (finRemove zxy (finRemove jy (finRemove x xs))) wxyz =
        xor true (xor ((xs w).par && (xs z).par)
          (xor (if w.val < x.val then false else xor true ((xs w).par && (xs x).par))
            (xor (if w.val < y.val then false else xor true ((xs w).par && (xs y).par)) (pullSignBool xs w)))) := by
      rw [pullSignBool_finRemove_general (finRemove jy (finRemove x xs)) zxy wxy]
      have hlt_wz : ¬ wxy.val < zxy.val := by
        have h1 := finSkip_lt_iff jy wxy zxy; rw [finSkip_removeIdx, finSkip_removeIdx] at h1
        have h2 := finSkip_lt_iff x wx zx; rw [finSkip_removeIdx, finSkip_removeIdx] at h2
        omega
      have hvw : (finRemove jy (finRemove x xs) wxy).par = (xs w).par := by
        simp [finRemove, wxy, wx, finSkip_removeIdx]
      have hvz : (finRemove jy (finRemove x xs) zxy).par = (xs z).par := by
        simp [finRemove, zxy, zx, finSkip_removeIdx]
      simp only [hlt_wz, ↓reduceIte, hvw, hvz]
      rw [pullSignBool_finRemove_general (finRemove x xs) jy wx]
      have hlt_wy : wx.val < jy.val ↔ w.val < y.val := by
        have h := finSkip_lt_iff x wx jy; rw [finSkip_removeIdx, finSkip_removeIdx] at h; exact h.symm
      have hvw2 : (finRemove x xs wx).par = (xs w).par := by simp [finRemove, wx, finSkip_removeIdx]
      have hvy2 : (finRemove x xs jy).par = (xs y).par := by simp [finRemove, jy, finSkip_removeIdx]
      rw [hvw2, hvy2, pullSignBool_finRemove_general xs x w hwx]
      by_cases h1 : w.val < y.val
      · have h1' : wx.val < jy.val := hlt_wy.mpr h1
        simp only [h1, h1', ↓reduceIte]
        by_cases h2 : w.val < x.val
        · simp [h2]
        · simp only [h2, ↓reduceIte]
          cases (xs w).par <;> cases (xs z).par <;> cases (xs x).par <;> cases pullSignBool xs w <;> rfl
      · have h1' : ¬ wx.val < jy.val := fun h => h1 (hlt_wy.mp h)
        simp only [h1, h1', ↓reduceIte]
        by_cases h2 : w.val < x.val
        · simp only [h2, ↓reduceIte]
          cases (xs w).par <;> cases (xs z).par <;> cases (xs y).par <;> cases pullSignBool xs w <;> rfl
        · simp only [h2, ↓reduceIte]
          cases (xs w).par <;> cases (xs z).par <;> cases (xs x).par <;> cases (xs y).par <;> cases pullSignBool xs w <;> rfl
    rw [h_y, h_zxy, h_wxyz]
    have hrearr : ∀ (b1 b2 b3 b4 e1 e2 f1 f2 : Bool),
        xor (xor b1 (xor true (xor e1 b2)))
          (xor (xor f1 b3) (xor true (xor e2 (xor f2 b4)))) =
        xor b1 (xor b2 (xor b3 (xor b4 (xor e1 (xor e2 (xor f1 f2)))))) := by
      intro b1 b2 b3 b4 e1 e2 f1 f2
      have h1 : ∀ u v : Bool, xor (xor true u) (xor true v) = xor u v := by
        intro u v; cases u <;> cases v <;> rfl
      have h2 : ∀ a b c : Bool, xor a (xor true (xor b c)) = xor true (xor a (xor b c)) := by
        intro a b c; cases a <;> cases b <;> cases c <;> rfl
      have h3 : ∀ a b c : Bool, xor (xor a b) (xor true c) = xor true (xor (xor a b) c) := by
        intro a b c; cases a <;> cases b <;> cases c <;> rfl
      rw [h2, h3, h1]
      simp only [Bool.xor_assoc]
      congr 1
      rw [Bool.xor_left_comm e1 b2]
      congr 1
      cases b3 <;> cases b4 <;> cases e1 <;> cases e2 <;> cases f1 <;> cases f2 <;> rfl
    have haux := hrearr (pullSignBool xs x) (pullSignBool xs y) (pullSignBool xs z) (pullSignBool xs w)
      ((xs y).par && (xs x).par) ((xs w).par && (xs z).par)
      (xor (if z.val < x.val then false else xor true ((xs z).par && (xs x).par))
           (if z.val < y.val then false else xor true ((xs z).par && (xs y).par)))
      (xor (if w.val < x.val then false else xor true ((xs w).par && (xs x).par))
           (if w.val < y.val then false else xor true ((xs w).par && (xs y).par)))
    simp only [Bool.xor_assoc] at haux ⊢
    exact haux
  rw [expand_quad a b c d hab hcd hca hcb hda hdb]
  rw [expand_quad c d a b hcd hab (Ne.symm hca) (Ne.symm hda) (Ne.symm hcb) (Ne.symm hdb)]
  have h_ac : a.val < c.val ↔ ¬ c.val < a.val := by have : c.val ≠ a.val := fun h => hca (Fin.ext h); omega
  have h_ad : a.val < d.val ↔ ¬ d.val < a.val := by have : d.val ≠ a.val := fun h => hda (Fin.ext h); omega
  have h_bc : b.val < c.val ↔ ¬ c.val < b.val := by have : c.val ≠ b.val := fun h => hcb (Fin.ext h); omega
  have h_bd : b.val < d.val ↔ ¬ d.val < b.val := by have : d.val ≠ b.val := fun h => hdb (Fin.ext h); omega
  have hcomm_head : ∀ (p1 p2 p3 p4 q1 q2 tail1 tail2 : Bool),
      tail1 = tail2 →
      xor p1 (xor p2 (xor p3 (xor p4 (xor q1 (xor q2 tail1))))) =
      xor (xor p3 (xor p4 (xor p1 (xor p2 (xor q2 (xor q1 tail2)))))) false := by
    intro p1 p2 p3 p4 q1 q2 tail1 tail2 ht
    subst ht
    simp only [Bool.xor_false]
    cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> cases q1 <;> cases q2 <;> cases tail1 <;> rfl
  have hre : ∀ (pa pb pc pd : Bool) (h1 h2 h3 h4 : Prop) [Decidable h1] [Decidable h2] [Decidable h3] [Decidable h4],
      xor (if h1 then false else xor true (pc && pa))
        (xor (if h2 then false else xor true (pc && pb))
          (xor (if h3 then false else xor true (pd && pa))
            (if h4 then false else xor true (pd && pb)))) =
      xor (xor (if ¬ h1 then false else xor true (pa && pc))
        (xor (if ¬ h3 then false else xor true (pa && pd))
          (xor (if ¬ h2 then false else xor true (pb && pc))
            (if ¬ h4 then false else xor true (pb && pd)))))
        (xor pa pb && xor pc pd) := by
    intro pa pb pc pd h1 h2 h3 h4 _ _ _ _
    by_cases c1 : h1 <;> by_cases c2 : h2 <;> by_cases c3 : h3 <;> by_cases c4 : h4 <;>
      simp only [c1, c2, c3, c4, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
      cases pa <;> cases pb <;> cases pc <;> cases pd <;> rfl
  have htail := hre (xs a).par (xs b).par (xs c).par (xs d).par (c.val < a.val) (c.val < b.val) (d.val < a.val) (d.val < b.val)
  have hfinal := hcomm_head (pullSignBool xs a) (pullSignBool xs b) (pullSignBool xs c) (pullSignBool xs d)
    ((xs b).par && (xs a).par) ((xs d).par && (xs c).par) _ _ htail
  simp only [h_ac, h_ad, h_bc, h_bd, Bool.xor_false, Bool.xor_assoc] at hfinal ⊢
  exact hfinal

lemma finRemove_quad_swap {α : Type} {n : Nat} (xs : Fin (n + 4) → α)
    (a b c d : Fin (n + 4))
    (hab : a.val < b.val) (hcd : c.val < d.val)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    let j1 := removeIdx a b (by intro h; have := congrArg Fin.val h; omega)
    let c1 := removeIdx a c hca
    let d1 := removeIdx a d hda
    let c2 := removeIdx j1 c1 (fun h => hcb (by have := congrArg (finSkip a) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this; exact this))
    let d2 := removeIdx j1 d1 (fun h => hdb (by have := congrArg (finSkip a) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this; exact this))
    let d3 := removeIdx c2 d2 (fun h => by
      have := congrArg (finSkip j1) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this
      have := congrArg (finSkip a) this; rw [finSkip_removeIdx, finSkip_removeIdx] at this
      have := congrArg Fin.val this; omega)
    let j1' := removeIdx c d (by intro h; have := congrArg Fin.val h; omega)
    let a1' := removeIdx c a (Ne.symm hca)
    let b1' := removeIdx c b (Ne.symm hcb)
    let a2' := removeIdx j1' a1' (fun h => hda (by have := congrArg (finSkip c) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this; exact this.symm))
    let b2' := removeIdx j1' b1' (fun h => hdb (by have := congrArg (finSkip c) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this; exact this.symm))
    let b3' := removeIdx a2' b2' (fun h => by
      have := congrArg (finSkip j1') h; rw [finSkip_removeIdx, finSkip_removeIdx] at this
      have := congrArg (finSkip c) this; rw [finSkip_removeIdx, finSkip_removeIdx] at this
      have := congrArg Fin.val this; omega)
    finRemove d3 (finRemove c2 (finRemove j1 (finRemove a xs))) =
      finRemove b3' (finRemove a2' (finRemove j1' (finRemove c xs))) := by
  intro j1 c1 d1 c2 d2 d3 j1' a1' b1' a2' b2' b3'
  funext t
  simp only [finRemove]
  congr 1
  -- Step 1: on LHS, finSkip a (finSkip j1 (finSkip c2 ...)) = finSkip c (finSkip a1' (finSkip b_ac ...))
  have h_b_ac : finSkip a (finSkip j1 (finSkip c2 (finSkip d3 t))) =
      finSkip c (finSkip a1' (finSkip (removeIdx a1' b1' (fun h => by
        have := congrArg (finSkip c) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this
        have := congrArg Fin.val this; omega)) (finSkip d3 t))) :=
    congrFun (finRemove_triple_comm1 (fun k : Fin (n + 4) => k) a b c hab hca hcb) (finSkip d3 t)
  rw [h_b_ac]
  -- Now both sides start with finSkip c!
  -- Inside finSkip c, LHS skips a1', b_ac, d3; RHS skips j1', a2', b3'.
  -- Notice finRemove_triple_comm1 applied to (finRemove c xs) with (a1', b1', j1')!
  have ha1_lt_b1 : a1'.val < b1'.val := by
    have h := finSkip_lt_iff c a1' b1'; rw [finSkip_removeIdx, finSkip_removeIdx] at h; exact h.mp hab
  have hj1'_ne_a1' : j1' ≠ a1' := fun h => hda (by
    have := congrArg (finSkip c) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this; exact this)
  have hj1'_ne_b1' : j1' ≠ b1' := fun h => hdb (by
    have := congrArg (finSkip c) h; rw [finSkip_removeIdx, finSkip_removeIdx] at this; exact this)
  have h2 := congrFun (finRemove_triple_comm1 (fun k : Fin (n + 3) => k) a1' b1' j1' ha1_lt_b1 hj1'_ne_a1' hj1'_ne_b1') t
  -- Show d3 equals the 3rd index in h2!
  have hd3_eq : d3 = removeIdx (removeIdx a1' b1' (by intro h; have := congrArg Fin.val h; omega))
      (removeIdx a1' j1' hj1'_ne_a1') (by
        intro h; apply hj1'_ne_b1'
        have := congrArg (finSkip a1') h; rw [finSkip_removeIdx, finSkip_removeIdx] at this; exact this) := by
    apply finSkip_inj (removeIdx a1' b1' (by intro h; have := congrArg Fin.val h; omega))
    apply finSkip_inj a1'
    apply finSkip_inj c
    rw [finSkip_removeIdx, finSkip_removeIdx, finSkip_removeIdx]
    have hid := congrFun (finRemove_triple_comm1 (fun k : Fin (n + 4) => k) a b c hab hca hcb) d3
    simp only [finRemove] at hid
    rw [← hid]
    rw [finSkip_removeIdx, finSkip_removeIdx, finSkip_removeIdx]
  rw [hd3_eq]
  exact congrArg (finSkip c) h2

lemma dTrivRaw_sq_zero_part2 {M : RMod R} {m : Nat}
    {f : (Fin (m + 2) → HomInput L) → M.Carrier} (hf : IsSuperAltMultilinear L M f)
    (xs : Fin (m + 4) → HomInput L) :
    modFinSum M (fun i : Fin (m + 4) => modFinSum M (fun j' : Fin (m + 3) =>
      if i.val ≤ j'.val then
        modFinSum M (fun a' : Fin (m + 2) => modFinSum M (fun b'' : Fin (m + 1) =>
          if a'.val ≤ b''.val then
            signSmul M (xor (pullPairSignBool xs i j')
              (xor (xor ((finRemove j' (finRemove i xs) a').par && (homBracket L (xs i) (finRemove i xs j')).par)
                ((finRemove a' (finRemove j' (finRemove i xs)) b'').par && (homBracket L (xs i) (finRemove i xs j')).par))
                (pullPairSignBool (finRemove j' (finRemove i xs)) a' b'')))
              (f (finCons (homBracket L (finRemove j' (finRemove i xs) a') (finRemove a' (finRemove j' (finRemove i xs)) b''))
                (finCons (homBracket L (xs i) (finRemove i xs j'))
                  (finRemove b'' (finRemove a' (finRemove j' (finRemove i xs)))))))
          else M.zero))
      else M.zero)) = M.zero := by
  let P : Fin (m + 4) → Fin (m + 4) → Fin (m + 4) → Fin (m + 4) → M.Carrier := fun a b c d =>
    if h : a.val < b.val ∧ c.val < d.val ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b then
      let j1 := removeIdx a b (by intro heq; have := congrArg Fin.val heq; omega)
      let c1 := removeIdx a c h.2.2.1
      let d1 := removeIdx a d h.2.2.2.2.1
      let c2 := removeIdx j1 c1 (fun heq => h.2.2.2.1 (by have := congrArg (finSkip a) heq; rw [finSkip_removeIdx, finSkip_removeIdx] at this; exact this))
      let d2 := removeIdx j1 d1 (fun heq => h.2.2.2.2.2 (by have := congrArg (finSkip a) heq; rw [finSkip_removeIdx, finSkip_removeIdx] at this; exact this))
      let d3 := removeIdx c2 d2 (fun heq => by
        have := congrArg (finSkip j1) heq; rw [finSkip_removeIdx, finSkip_removeIdx] at this
        have := congrArg (finSkip a) this; rw [finSkip_removeIdx, finSkip_removeIdx] at this
        have := congrArg Fin.val this; omega)
      signSmul M (xor (pullPairSignBool xs a j1)
        (xor (xor ((xs c).par && (homBracket L (xs a) (xs b)).par)
          ((xs d).par && (homBracket L (xs a) (xs b)).par))
          (pullPairSignBool (finRemove j1 (finRemove a xs)) c2 d3)))
        (f (finCons (homBracket L (xs c) (xs d))
          (finCons (homBracket L (xs a) (xs b))
            (finRemove d3 (finRemove c2 (finRemove j1 (finRemove a xs)))))))
    else M.zero
  have hLHS :
      modFinSum M (fun i : Fin (m + 4) => modFinSum M (fun j' : Fin (m + 3) =>
        if i.val ≤ j'.val then
          modFinSum M (fun a' : Fin (m + 2) => modFinSum M (fun b'' : Fin (m + 1) =>
            if a'.val ≤ b''.val then
              signSmul M (xor (pullPairSignBool xs i j')
                (xor (xor ((finRemove j' (finRemove i xs) a').par && (homBracket L (xs i) (finRemove i xs j')).par)
                  ((finRemove a' (finRemove j' (finRemove i xs)) b'').par && (homBracket L (xs i) (finRemove i xs j')).par))
                  (pullPairSignBool (finRemove j' (finRemove i xs)) a' b'')))
                (f (finCons (homBracket L (finRemove j' (finRemove i xs) a') (finRemove a' (finRemove j' (finRemove i xs)) b''))
                  (finCons (homBracket L (xs i) (finRemove i xs j'))
                    (finRemove b'' (finRemove a' (finRemove j' (finRemove i xs)))))))
            else M.zero))
        else M.zero)) =
      modFinSum M (fun a : Fin (m + 4) => modFinSum M (fun b : Fin (m + 4) =>
        modFinSum M (fun c : Fin (m + 4) => modFinSum M (fun d : Fin (m + 4) =>
          if a.val < b.val ∧ c.val < d.val ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b then P a b c d else M.zero)))) := by
    rw [← modFinSum_quad_expand P]
    apply modFinSum_congr; intro i
    apply modFinSum_congr; intro j'
    by_cases hij : i.val ≤ j'.val
    · simp only [hij, ↓reduceIte]
      apply modFinSum_congr; intro a'
      apply modFinSum_congr; intro b''
      by_cases hab : a'.val ≤ b''.val
      · simp only [hab, ↓reduceIte]
        have h1 : i.val < (finSkip i j').val := by simp only [finSkip]; split <;> dsimp <;> omega
        have h2 : (finSkip i (finSkip j' a')).val < (finSkip i (finSkip j' (finSkip a' b''))).val := by
          rw [finSkip_lt_iff, finSkip_lt_iff]; simp only [finSkip]; split <;> dsimp <;> omega
        have h3 : finSkip i (finSkip j' a') ≠ i := finSkip_ne i _
        have h4 : finSkip i (finSkip j' a') ≠ finSkip i j' := fun h => finSkip_ne j' a' (finSkip_inj i h)
        have h5 : finSkip i (finSkip j' (finSkip a' b'')) ≠ i := finSkip_ne i _
        have h6 : finSkip i (finSkip j' (finSkip a' b'')) ≠ finSkip i j' := fun h => finSkip_ne j' _ (finSkip_inj i h)
        simp only [P]
        rw [dif_pos ⟨h1, h2, h3, h4, h5, h6⟩]
        simp only [removeIdx_finSkip]
        rfl
      · simp [hab]
    · simp [hij]
  rw [hLHS]
  -- Split by a.val < c.val vs c.val < a.val!
  have hsplit : ∀ a b c d : Fin (m + 4),
      (if a.val < b.val ∧ c.val < d.val ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b then P a b c d else M.zero) =
      M.add (if a.val < b.val ∧ c.val < d.val ∧ a.val < c.val ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b then P a b c d else M.zero)
        (if a.val < b.val ∧ c.val < d.val ∧ c.val < a.val ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b then P a b c d else M.zero) := by
    intro a b c d
    by_cases h : a.val < b.val ∧ c.val < d.val ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b
    · rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
      have hne : a.val ≠ c.val := fun heq => h3 (Fin.ext heq.symm)
      by_cases hac : a.val < c.val
      · have hnot : ¬ c.val < a.val := by omega
        simp [h1, h2, h3, h4, h5, h6, hac, hnot, mod_add_zero]
      · have hca : c.val < a.val := by omega
        simp [h1, h2, h3, h4, h5, h6, hac, hca, M.zero_add]
    · have h1 : ¬ (a.val < b.val ∧ c.val < d.val ∧ a.val < c.val ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b) := by
        intro ⟨ha, hb, hc, hd, he, hf⟩; exact h ⟨ha, hb, fun heq => by have := congrArg Fin.val heq; omega, hd, he, hf⟩
      have h2 : ¬ (a.val < b.val ∧ c.val < d.val ∧ c.val < a.val ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b) := by
        intro ⟨ha, hb, hc, hd, he, hf⟩; exact h ⟨ha, hb, fun heq => by have := congrArg Fin.val heq; omega, hd, he, hf⟩
      simp [h, h1, h2, M.zero_add]
  have hsum_split :
      modFinSum M (fun a => modFinSum M (fun b => modFinSum M (fun c => modFinSum M (fun d =>
        if a.val < b.val ∧ c.val < d.val ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b then P a b c d else M.zero)))) =
      M.add
        (modFinSum M (fun a => modFinSum M (fun b => modFinSum M (fun c => modFinSum M (fun d =>
          if a.val < b.val ∧ c.val < d.val ∧ a.val < c.val ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b then P a b c d else M.zero)))))
        (modFinSum M (fun a => modFinSum M (fun b => modFinSum M (fun c => modFinSum M (fun d =>
          if a.val < b.val ∧ c.val < d.val ∧ c.val < a.val ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b then P a b c d else M.zero))))) := by
    rw [← modFinSum_add]; apply modFinSum_congr; intro a
    rw [← modFinSum_add]; apply modFinSum_congr; intro b
    rw [← modFinSum_add]; apply modFinSum_congr; intro c
    rw [← modFinSum_add]; apply modFinSum_congr; intro d
    exact hsplit a b c d
  rw [hsum_split]
  -- Swap (a, b) and (c, d) in the second sum!
  have hswap_sum :
      modFinSum M (fun a => modFinSum M (fun b => modFinSum M (fun c => modFinSum M (fun d =>
        if a.val < b.val ∧ c.val < d.val ∧ c.val < a.val ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b then P a b c d else M.zero)))) =
      modFinSum M (fun a => modFinSum M (fun b => modFinSum M (fun c => modFinSum M (fun d =>
        if a.val < b.val ∧ c.val < d.val ∧ a.val < c.val ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b then P c d a b else M.zero)))) := by
    -- Move c to outer, then d to 2nd
    have s1 : modFinSum M (fun a => modFinSum M (fun b => modFinSum M (fun c => modFinSum M (fun d =>
        if a.val < b.val ∧ c.val < d.val ∧ c.val < a.val ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b then P a b c d else M.zero)))) =
      modFinSum M (fun a => modFinSum M (fun c => modFinSum M (fun b => modFinSum M (fun d =>
        if a.val < b.val ∧ c.val < d.val ∧ c.val < a.val ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b then P a b c d else M.zero)))) := by
      apply modFinSum_congr; intro a; exact modFinSum_comm M _
    rw [s1]
    rw [modFinSum_comm M (fun a c => modFinSum M (fun b => modFinSum M (fun d =>
      if a.val < b.val ∧ c.val < d.val ∧ c.val < a.val ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b then P a b c d else M.zero)))]
    apply modFinSum_congr; intro c
    have s2 : modFinSum M (fun a => modFinSum M (fun b => modFinSum M (fun d =>
        if a.val < b.val ∧ c.val < d.val ∧ c.val < a.val ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b then P a b c d else M.zero))) =
      modFinSum M (fun a => modFinSum M (fun d => modFinSum M (fun b =>
        if a.val < b.val ∧ c.val < d.val ∧ c.val < a.val ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b then P a b c d else M.zero))) := by
      apply modFinSum_congr; intro a; exact modFinSum_comm M _
    rw [s2]
    rw [modFinSum_comm M (fun a d => modFinSum M (fun b =>
      if a.val < b.val ∧ c.val < d.val ∧ c.val < a.val ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b then P a b c d else M.zero))]
    apply modFinSum_congr; intro d
    apply modFinSum_congr; intro a
    apply modFinSum_congr; intro b
    have hiff : (a.val < b.val ∧ c.val < d.val ∧ c.val < a.val ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b) ↔
        (c.val < d.val ∧ a.val < b.val ∧ c.val < a.val ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) := by
      constructor
      · intro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h2, h1, h3, Ne.symm h5, Ne.symm h4, Ne.symm h6⟩
      · intro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h2, h1, h3, Ne.symm h5, Ne.symm h4, Ne.symm h6⟩
    by_cases hc : c.val < d.val ∧ a.val < b.val ∧ c.val < a.val ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
    · simp [hc, hiff.mpr hc]
    · have hc' : ¬ (a.val < b.val ∧ c.val < d.val ∧ c.val < a.val ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b) :=
        fun h => hc (hiff.mp h)
      simp [hc, hc']
  rw [hswap_sum, ← modFinSum_add]
  apply modFinSum_zero; intro a
  rw [← modFinSum_add]; apply modFinSum_zero; intro b
  rw [← modFinSum_add]; apply modFinSum_zero; intro c
  rw [← modFinSum_add]; apply modFinSum_zero; intro d
  by_cases h : a.val < b.val ∧ c.val < d.val ∧ a.val < c.val ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b
  · rw [if_pos h, if_pos h]
    rcases h with ⟨hab, hcd, hac, hcb, hda, hdb⟩
    have hca : c ≠ a := fun heq => by have := congrArg Fin.val heq; omega
    simp only [P]
    rw [dif_pos ⟨hab, hcd, hca, hcb, hda, hdb⟩]
    rw [dif_pos ⟨hcd, hab, Ne.symm hca, Ne.symm hda, Ne.symm hcb, Ne.symm hdb⟩]
    -- Use finRemove_quad_swap + hf.2.2 at index 0 + pullQuadSign_swap!
    rw [finRemove_quad_swap xs a b c d hab hcd hca hcb hda hdb]
    have hswap0 : ∀ rest : Fin m → HomInput L,
        f (finCons (homBracket L (xs c) (xs d)) (finCons (homBracket L (xs a) (xs b)) rest)) =
          signSmul M (xor true ((homBracket L (xs a) (xs b)).par && (homBracket L (xs c) (xs d)).par))
            (f (finCons (homBracket L (xs a) (xs b)) (finCons (homBracket L (xs c) (xs d)) rest))) := by
      intro rest
      have h := hf.2.2 (finCons (homBracket L (xs a) (xs b)) (finCons (homBracket L (xs c) (xs d)) rest))
        0 (Nat.succ_lt_succ (Nat.zero_lt_succ m))
      rw [finSwapAdj_cons_zero] at h
      exact h
    rw [hswap0, signSmul_signSmul]
    have hq := pullQuadSign_swap xs a b c d hab hcd hca hcb hda hdb
    -- Compare the two sign bits: they are opposite!
    have hbits_aux : ∀ (s1 s2 t1 t2 pa pb pc pd : Bool),
        xor s1 s2 = xor (xor t1 t2) (xor pa pb && xor pc pd) →
        xor (xor s1 (xor (xor (pc && xor pa pb) (pd && xor pa pb)) s2))
          (xor true (xor pa pb && xor pc pd)) =
        xor true (xor t1 (xor (xor (pa && xor pc pd) (pb && xor pc pd)) t2)) := by
      intro s1 s2 t1 t2 pa pb pc pd hq'
      have hd1 : xor (pc && xor pa pb) (pd && xor pa pb) = (xor pa pb && xor pc pd) := by
        cases pa <;> cases pb <;> cases pc <;> cases pd <;> rfl
      have hd2 : xor (pa && xor pc pd) (pb && xor pc pd) = (xor pa pb && xor pc pd) := by
        cases pa <;> cases pb <;> cases pc <;> cases pd <;> rfl
      rw [hd1, hd2]
      generalize (xor pa pb && xor pc pd) = q at hq' ⊢
      cases s1 <;> cases s2 <;> cases t1 <;> cases t2 <;> cases q <;> first | rfl | exact Bool.noConfusion hq'
    simp only [homBracket]
    rw [hbits_aux _ _ _ _ _ _ _ _ hq, signSmul_xor_true, mod_neg_add]
  · simp [h, M.zero_add]

lemma dTrivRaw_sq_zero {M : RMod R} {n : Nat}
    {f : (Fin n → HomInput L) → M.Carrier} (hf : IsSuperAltMultilinear L M f) :
    dTrivRaw L M (dTrivRaw L M f) = fun _ => M.zero := by
  funext xs
  cases n with
  | zero =>
    exact dTrivRaw_zero (M := M) xs
  | succ m =>
    simp only [dTrivRaw]
    -- Push the inner M.neg outside, so we have M.neg (M.neg (...)) = (...)
    have h1 : modFinSum M (fun i : Fin (m + 3) => modFinSum M (fun j' : Fin (m + 2) =>
        if i.val ≤ j'.val then
          signSmul M (pullPairSignBool xs i j')
            (M.neg (modFinSum M (fun a : Fin (m + 2) => modFinSum M (fun b' : Fin (m + 1) =>
              if a.val ≤ b'.val then
                signSmul M (pullPairSignBool (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))) a b')
                  (f (finCons (homBracket L (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)) a)
                      (finRemove a (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))) b'))
                    (finRemove b' (finRemove a (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))))))
              else M.zero))))
        else M.zero)) =
      M.neg (modFinSum M (fun i : Fin (m + 3) => modFinSum M (fun j' : Fin (m + 2) =>
        if i.val ≤ j'.val then
          modFinSum M (fun a : Fin (m + 2) => modFinSum M (fun b' : Fin (m + 1) =>
            if a.val ≤ b'.val then
              signSmul M (xor (pullPairSignBool xs i j')
                (pullPairSignBool (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))) a b'))
                (f (finCons (homBracket L (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)) a)
                    (finRemove a (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))) b'))
                  (finRemove b' (finRemove a (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))))))
            else M.zero))
        else M.zero))) := by
      rw [← modFinSum_neg]
      apply modFinSum_congr; intro i
      rw [← modFinSum_neg]
      apply modFinSum_congr; intro j'
      by_cases hij : i.val ≤ j'.val
      · simp only [hij, ↓reduceIte]
        rw [signSmul_neg]
        congr 1
        rw [← modFinSum_signSmul]
        apply modFinSum_congr; intro a
        rw [← modFinSum_signSmul]
        apply modFinSum_congr; intro b'
        by_cases hab : a.val ≤ b'.val
        · simp only [hab, ↓reduceIte, signSmul_signSmul]
        · simp [hab, signSmul_zero]
      · simp [hij, mod_neg_zero]
    rw [h1, mod_neg_neg]
    -- Split the sum over a : Fin (m + 2) into a = 0 and a = a'.succ
    have hsplit : modFinSum M (fun i : Fin (m + 3) => modFinSum M (fun j' : Fin (m + 2) =>
        if i.val ≤ j'.val then
          modFinSum M (fun a : Fin (m + 2) => modFinSum M (fun b' : Fin (m + 1) =>
            if a.val ≤ b'.val then
              signSmul M (xor (pullPairSignBool xs i j')
                (pullPairSignBool (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))) a b'))
                (f (finCons (homBracket L (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)) a)
                    (finRemove a (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))) b'))
                  (finRemove b' (finRemove a (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))))))
            else M.zero))
        else M.zero)) =
      M.add
        (modFinSum M (fun i : Fin (m + 3) => modFinSum M (fun j' : Fin (m + 2) =>
          if i.val ≤ j'.val then
            modFinSum M (fun b' : Fin (m + 1) =>
              signSmul M (xor (pullPairSignBool xs i j')
                (pullSignBool (finRemove j' (finRemove i xs)) b'))
                (f (finCons (homBracket L (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs) b'))
                  (finRemove b' (finRemove j' (finRemove i xs))))))
          else M.zero)))
        (modFinSum M (fun i : Fin (m + 3) => modFinSum M (fun j' : Fin (m + 2) =>
          if i.val ≤ j'.val then
            modFinSum M (fun a' : Fin (m + 1) => modFinSum M (fun b' : Fin (m + 1) =>
              if a'.succ.val ≤ b'.val then
                signSmul M (xor (pullPairSignBool xs i j')
                  (pullPairSignBool (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))) a'.succ b'))
                  (f (finCons (homBracket L (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)) a'.succ)
                      (finRemove a'.succ (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))) b'))
                    (finRemove b' (finRemove a'.succ (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))))))
              else M.zero))
          else M.zero))) := by
      rw [← modFinSum_add]
      apply modFinSum_congr; intro i
      rw [← modFinSum_add]
      apply modFinSum_congr; intro j'
      by_cases hij : i.val ≤ j'.val
      · simp only [hij, ↓reduceIte]
        have hsum_succ : ∀ (g : Fin (m + 2) → M.Carrier),
            modFinSum M g =
              M.add (g ⟨0, Nat.zero_lt_succ (m + 1)⟩) (modFinSum M (fun a' : Fin (m + 1) => g a'.succ)) :=
          fun _ => rfl
        rw [hsum_succ]
        refine congrArg (fun x => M.add x _) ?_
        apply modFinSum_congr; intro b'
        simp only [Nat.zero_le, ↓reduceIte, finRemove_cons_zero, pullPairSignBool_cons_zero]
        rfl
      · simp [hij, M.zero_add]
    rw [hsplit, dTrivRaw_sq_zero_part1 hf xs, M.zero_add]
    cases m with
    | zero =>
      apply modFinSum_zero; intro i
      apply modFinSum_zero; intro j'
      split
      · apply modFinSum_zero; intro a'
        apply modFinSum_zero; intro b'
        have hnot : ¬ a'.succ.val ≤ b'.val := by dsimp only [Fin.succ]; omega
        exact if_neg hnot
      · rfl
    | succ m' =>
      have hpart2 : modFinSum M (fun i : Fin (m' + 4) => modFinSum M (fun j' : Fin (m' + 3) =>
          if i.val ≤ j'.val then
            modFinSum M (fun a' : Fin (m' + 2) => modFinSum M (fun b' : Fin (m' + 2) =>
              if a'.succ.val ≤ b'.val then
                signSmul M (xor (pullPairSignBool xs i j')
                  (pullPairSignBool (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))) a'.succ b'))
                  (f (finCons (homBracket L (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)) a'.succ)
                      (finRemove a'.succ (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))) b'))
                    (finRemove b' (finRemove a'.succ (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))))))
              else M.zero))
          else M.zero)) =
        modFinSum M (fun i : Fin (m' + 4) => modFinSum M (fun j' : Fin (m' + 3) =>
          if i.val ≤ j'.val then
            modFinSum M (fun a' : Fin (m' + 2) => modFinSum M (fun b'' : Fin (m' + 1) =>
              if a'.val ≤ b''.val then
                signSmul M (xor (pullPairSignBool xs i j')
                  (xor (xor ((finRemove j' (finRemove i xs) a').par && (homBracket L (xs i) (finRemove i xs j')).par)
                    ((finRemove a' (finRemove j' (finRemove i xs)) b'').par && (homBracket L (xs i) (finRemove i xs j')).par))
                    (pullPairSignBool (finRemove j' (finRemove i xs)) a' b'')))
                  (f (finCons (homBracket L (finRemove j' (finRemove i xs) a') (finRemove a' (finRemove j' (finRemove i xs)) b''))
                    (finCons (homBracket L (xs i) (finRemove i xs j'))
                      (finRemove b'' (finRemove a' (finRemove j' (finRemove i xs)))))))
              else M.zero))
          else M.zero)) := by
        apply modFinSum_congr; intro i
        apply modFinSum_congr; intro j'
        by_cases hij : i.val ≤ j'.val
        · simp only [hij, ↓reduceIte]
          apply modFinSum_congr; intro a'
          have hsum_succ : ∀ (g : Fin (m' + 2) → M.Carrier),
              modFinSum M g =
                M.add (g ⟨0, Nat.zero_lt_succ (m' + 1)⟩) (modFinSum M (fun b'' : Fin (m' + 1) => g b''.succ)) :=
            fun _ => rfl
          rw [hsum_succ]
          have h0 : ¬ a'.succ.val ≤ (⟨0, Nat.zero_lt_succ (m' + 1)⟩ : Fin (m' + 2)).val := by dsimp only [Fin.succ]; omega
          rw [if_neg h0, M.zero_add]
          apply modFinSum_congr; intro b''
          have hle : a'.succ.val ≤ b''.succ.val ↔ a'.val ≤ b''.val := by dsimp only [Fin.succ]; omega
          by_cases hab : a'.val ≤ b''.val
          · rw [if_pos (hle.mpr hab), if_pos hab, pullPairSignBool_cons_succ, finRemove_cons_succ, finRemove_cons_succ]
            rfl
          · have hnot : ¬ a'.succ.val ≤ b''.succ.val := fun h => hab (hle.mp h)
            rw [if_neg hnot, if_neg hab]
        · simp only [hij, ↓reduceIte]
      rw [hpart2]
      exact dTrivRaw_sq_zero_part2 hf xs

-- Proof of dCERaw (dCERaw f) = 0

lemma dAdjRaw_dAdjRaw_eq {m : Int} {n : Nat}
    {f : (Fin n → HomInput L) → L.mod.Carrier} (hf : IsAdjCochain L m n f)
    (xs : Fin (n + 2) → HomInput L) :
    dAdjRaw L (dAdjRaw L f) xs =
      modFinSum L.mod (fun i : Fin (n + 2) => modFinSum L.mod (fun j' : Fin (n + 1) =>
        if i.val ≤ j'.val then
          signSmul L.mod (pullPairSignBool xs i j')
            (L.bracket (L.bracket (xs i).val (finRemove i xs j').val) (f (finRemove j' (finRemove i xs))))
        else L.mod.zero)) := by
  simp only [dAdjRaw]
  have h1 : modFinSum L.mod (fun i : Fin (n + 2) =>
      signSmul L.mod (pullSignBool xs i)
        (L.bracket (xs i).val (modFinSum L.mod (fun j' : Fin (n + 1) =>
          signSmul L.mod (pullSignBool (finRemove i xs) j')
            (L.bracket (finRemove i xs j').val (f (finRemove j' (finRemove i xs)))))))) =
    modFinSum L.mod (fun i : Fin (n + 2) => modFinSum L.mod (fun j' : Fin (n + 1) =>
      signSmul L.mod (pullPairSignBool xs i j')
        (L.bracket (xs i).val (L.bracket (finRemove i xs j').val (f (finRemove j' (finRemove i xs))))))) := by
    apply modFinSum_congr; intro i
    rw [modFinSum_bracket_right, ← modFinSum_signSmul]
    apply modFinSum_congr; intro j'
    rw [bracket_signSmul_right, signSmul_signSmul]
    rfl
  rw [h1]
  -- Split into i ≤ j' and j' < i
  have hsplit : ∀ i : Fin (n + 2), ∀ j' : Fin (n + 1),
      signSmul L.mod (pullPairSignBool xs i j')
        (L.bracket (xs i).val (L.bracket (finRemove i xs j').val (f (finRemove j' (finRemove i xs))))) =
      L.mod.add
        (if i.val ≤ j'.val then
          signSmul L.mod (pullPairSignBool xs i j')
            (L.bracket (xs i).val (L.bracket (finRemove i xs j').val (f (finRemove j' (finRemove i xs)))))
         else L.mod.zero)
        (if j'.val < i.val then
          signSmul L.mod (pullPairSignBool xs i j')
            (L.bracket (xs i).val (L.bracket (finRemove i xs j').val (f (finRemove j' (finRemove i xs)))))
         else L.mod.zero) := by
    intro i j'
    by_cases h : i.val ≤ j'.val
    · have hnot : ¬ j'.val < i.val := by omega
      simp [h, hnot, mod_add_zero]
    · have hlt : j'.val < i.val := by omega
      simp [h, hlt, L.mod.zero_add]
  have h2 : modFinSum L.mod (fun i : Fin (n + 2) => modFinSum L.mod (fun j' : Fin (n + 1) =>
      signSmul L.mod (pullPairSignBool xs i j')
        (L.bracket (xs i).val (L.bracket (finRemove i xs j').val (f (finRemove j' (finRemove i xs))))))) =
    L.mod.add
      (modFinSum L.mod (fun i : Fin (n + 2) => modFinSum L.mod (fun j' : Fin (n + 1) =>
        if i.val ≤ j'.val then
          signSmul L.mod (pullPairSignBool xs i j')
            (L.bracket (xs i).val (L.bracket (finRemove i xs j').val (f (finRemove j' (finRemove i xs)))))
        else L.mod.zero)))
      (modFinSum L.mod (fun i : Fin (n + 2) => modFinSum L.mod (fun j' : Fin (n + 1) =>
        if j'.val < i.val then
          signSmul L.mod (pullPairSignBool xs i j')
            (L.bracket (xs i).val (L.bracket (finRemove i xs j').val (f (finRemove j' (finRemove i xs)))))
        else L.mod.zero))) := by
    rw [← modFinSum_add]; apply modFinSum_congr; intro i
    rw [← modFinSum_add]; apply modFinSum_congr; intro j'
    exact hsplit i j'
  rw [h2]
  -- Reindex the second sum (j' < i) to (i ≤ j') via (i_new = j', j'_new = i - 1)!
  have hreidx :
      modFinSum L.mod (fun i : Fin (n + 2) => modFinSum L.mod (fun j' : Fin (n + 1) =>
        if j'.val < i.val then
          signSmul L.mod (pullPairSignBool xs i j')
            (L.bracket (xs i).val (L.bracket (finRemove i xs j').val (f (finRemove j' (finRemove i xs)))))
        else L.mod.zero)) =
      modFinSum L.mod (fun i : Fin (n + 2) => modFinSum L.mod (fun j' : Fin (n + 1) =>
        if h : i.val ≤ j'.val then
          signSmul L.mod (pullPairSignBool xs ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ ⟨i.val, Nat.lt_of_le_of_lt h j'.isLt⟩)
            (L.bracket (finRemove i xs j').val (L.bracket (xs i).val (f (finRemove j' (finRemove i xs)))))
        else L.mod.zero)) := by
    -- Swap outer and inner on LHS: i ranges over Fin (n+2), j' over Fin (n+1)
    rw [modFinSum_comm L.mod]
    -- On LHS, j' : Fin (n+1), i : Fin (n+2) with j'.val < i.val.
    -- Split i = 0 (never j' < 0) and i = k.succ (where j'.val < k.val + 1 ↔ j'.val ≤ k.val)!
    -- On RHS, i : Fin (n+2) splits into i = ⟨n+1, _⟩ (never n+1 ≤ j') and i = ⟨k, _⟩!
    -- Even simpler: on RHS, remove i = ⟨n+1, _⟩ (which is 0 since ¬ n+1 ≤ j'.val)!
    symm
    rw [modFinSum_remove_zero L.mod ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ _ (by
      apply modFinSum_zero; intro j'
      have hnot : ¬ (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)).val ≤ j'.val := by dsimp; omega
      exact dif_neg hnot)]
    apply modFinSum_congr; intro j'
    have hskip_lt : finSkip (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) j' = ⟨j'.val, Nat.lt_trans j'.isLt (Nat.lt_succ_self (n + 1))⟩ := by
      apply Fin.ext; simp [finSkip, j'.isLt]
    rw [hskip_lt]
    symm
    rw [modFinSum_remove_zero L.mod ⟨0, Nat.zero_lt_succ (n + 1)⟩ _ (by simp)]
    apply modFinSum_congr; intro k
    rw [finSkip_zero]
    have hlt_iff : j'.val < k.succ.val ↔ j'.val ≤ k.val := by simp; omega
    by_cases h : j'.val ≤ k.val
    · simp only [h, hlt_iff.mpr h, ↓reduceIte, ↓reduceDIte]
      have hrem := finRemove_finRemove_comm xs ⟨j'.val, Nat.lt_trans j'.isLt (Nat.lt_succ_self (n + 1))⟩ k h
      rw [hrem]
      rw [finRemove_finSkip_of_le xs ⟨j'.val, Nat.lt_trans j'.isLt (Nat.lt_succ_self (n + 1))⟩ k h]
      rw [finRemove_finSkip_of_gt xs k.succ j' (by simp; omega)]
      rfl
    · have hnot : ¬ j'.val < k.succ.val := fun hlt => h (hlt_iff.mp hlt)
      simp only [h, hnot, ↓reduceIte, ↓reduceDIte]
  rw [hreidx, ← modFinSum_add]
  apply modFinSum_congr; intro i
  rw [← modFinSum_add]
  apply modFinSum_congr; intro j'
  by_cases h : i.val ≤ j'.val
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    have hpps := pullPairSignBool_comm xs i j' h
    have hpps' : pullPairSignBool xs ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ ⟨i.val, Nat.lt_of_le_of_lt h j'.isLt⟩ =
        xor (pullPairSignBool xs i j') (xor true ((xs i).par && (finRemove i xs j').par)) := by
      rw [finRemove_finSkip_of_le xs i j' h, hpps]
      cases pullPairSignBool xs ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ ⟨i.val, Nat.lt_of_le_of_lt h j'.isLt⟩ <;>
        cases (xs i).par <;> cases (xs ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩).par <;> rfl
    rw [hpps', ← signSmul_signSmul, ← signSmul_add]
    congr 1
    have hjac := L.bracket_jacobi_deg (xs i).deg (finRemove i xs j').deg
      (Int.ofNat (totalDeg (finRemove j' (finRemove i xs))) + m)
      (xs i).par (finRemove i xs j').par (xs i).val (finRemove i xs j').val
      (f (finRemove j' (finRemove i xs))) (xs i).is_hom (finRemove i xs j').is_hom (hf.2 _)
    rw [hjac, signSmul_xor_true, mod_add_neg_cancel_right]
  · simp [h, L.mod.zero_add]

lemma dCERaw_sq_zero {m : Int} {n : Nat}
    {f : (Fin n → HomInput L) → L.mod.Carrier} (hf : IsAdjCochain L m n f) :
    dCERaw L (dCERaw L f) = fun _ => L.mod.zero := by
  funext xs
  simp only [dCERaw]
  rw [show dCERaw L f = fun ys => L.mod.add (dTrivRaw L L.mod f ys) (dAdjRaw L f ys) from rfl]
  rw [dTrivRaw_add, dAdjRaw_add]
  have ht0 := congrFun (dTrivRaw_sq_zero hf.1) xs
  rw [ht0, L.mod.zero_add]
  cases n with
  | zero =>
    have hAT0 : dAdjRaw L (dTrivRaw L L.mod f) xs = L.mod.zero := by
      simp only [dAdjRaw, dTrivRaw]
      apply modFinSum_zero; intro i; rw [bracket_zero_right, signSmul_zero]
    have hTA0 : dTrivRaw L L.mod (dAdjRaw L f) xs =
        L.mod.neg (modFinSum L.mod (fun i : Fin 2 => modFinSum L.mod (fun j' : Fin 1 =>
          if i.val ≤ j'.val then
            signSmul L.mod (pullPairSignBool xs i j')
              (L.bracket (L.bracket (xs i).val (finRemove i xs j').val) (f (finRemove j' (finRemove i xs))))
          else L.mod.zero))) := by
      simp only [dTrivRaw, dAdjRaw]
      congr 1
      apply modFinSum_congr; intro i
      apply modFinSum_congr; intro j'
      by_cases hij : i.val ≤ j'.val
      · simp only [hij, ↓reduceIte, modFinSum]
        rw [mod_add_zero, pullSignBool_cons_zero, signSmul_false, finCons, finRemove_cons_zero]
        rfl
      · simp only [hij, ↓reduceIte]
    rw [hTA0, hAT0, dAdjRaw_dAdjRaw_eq hf xs, L.mod.zero_add, mod_neg_add]
  | succ k =>
    have hTA : dTrivRaw L L.mod (dAdjRaw L f) xs =
        L.mod.add
          (L.mod.neg (modFinSum L.mod (fun i : Fin (k + 3) => modFinSum L.mod (fun j' : Fin (k + 2) =>
            if i.val ≤ j'.val then
              signSmul L.mod (pullPairSignBool xs i j')
                (L.bracket (L.bracket (xs i).val (finRemove i xs j').val) (f (finRemove j' (finRemove i xs))))
            else L.mod.zero))))
          (L.mod.neg (modFinSum L.mod (fun i : Fin (k + 3) => modFinSum L.mod (fun j' : Fin (k + 2) =>
            if i.val ≤ j'.val then
              modFinSum L.mod (fun k' : Fin (k + 1) =>
                signSmul L.mod (xor (pullPairSignBool xs i j')
                  (xor true (xor ((finRemove j' (finRemove i xs) k').par && (homBracket L (xs i) (finRemove i xs j')).par)
                    (pullSignBool (finRemove j' (finRemove i xs)) k'))))
                  (L.bracket (finRemove j' (finRemove i xs) k').val
                    (f (finCons (homBracket L (xs i) (finRemove i xs j'))
                      (finRemove k' (finRemove j' (finRemove i xs)))))))
            else L.mod.zero)))) := by
      simp only [dTrivRaw, dAdjRaw]
      rw [← mod_neg_add_distrib, ← modFinSum_add]
      congr 1
      apply modFinSum_congr; intro i
      rw [← modFinSum_add]
      apply modFinSum_congr; intro j'
      by_cases hij : i.val ≤ j'.val
      · simp only [hij, ↓reduceIte]
        have hsum_succ : ∀ (g : Fin (k + 2) → L.mod.Carrier),
            modFinSum L.mod g =
              L.mod.add (g ⟨0, Nat.zero_lt_succ (k + 1)⟩) (modFinSum L.mod (fun k' : Fin (k + 1) => g k'.succ)) :=
          fun _ => rfl
        rw [hsum_succ, signSmul_add, pullSignBool_cons_zero, signSmul_false, finRemove_cons_zero]
        refine congrArg (L.mod.add _) ?_
        rw [← modFinSum_signSmul]
        apply modFinSum_congr; intro k'
        rw [pullSignBool_cons_succ, finRemove_cons_succ, signSmul_signSmul]
        rfl
      · simp [hij, L.mod.zero_add]
    rw [hTA, dAdjRaw_dAdjRaw_eq hf xs]
    let A := modFinSum L.mod (fun i : Fin (k + 3) => modFinSum L.mod (fun j' : Fin (k + 2) =>
      if i.val ≤ j'.val then
        signSmul L.mod (pullPairSignBool xs i j')
          (L.bracket (L.bracket (xs i).val (finRemove i xs j').val) (f (finRemove j' (finRemove i xs))))
      else L.mod.zero))
    let B := L.mod.neg (modFinSum L.mod (fun i : Fin (k + 3) => modFinSum L.mod (fun j' : Fin (k + 2) =>
      if i.val ≤ j'.val then
        modFinSum L.mod (fun k' : Fin (k + 1) =>
          signSmul L.mod (xor (pullPairSignBool xs i j')
            (xor true (xor ((finRemove j' (finRemove i xs) k').par && (homBracket L (xs i) (finRemove i xs j')).par)
              (pullSignBool (finRemove j' (finRemove i xs)) k'))))
            (L.bracket (finRemove j' (finRemove i xs) k').val
              (f (finCons (homBracket L (xs i) (finRemove i xs j'))
                (finRemove k' (finRemove j' (finRemove i xs)))))))
      else L.mod.zero)))
    change L.mod.add (L.mod.add (L.mod.neg A) B) (L.mod.add (dAdjRaw L (dTrivRaw L L.mod f) xs) A) = L.mod.zero
    have hcancelA : L.mod.add (L.mod.add (L.mod.neg A) B) (L.mod.add (dAdjRaw L (dTrivRaw L L.mod f) xs) A) =
        L.mod.add B (dAdjRaw L (dTrivRaw L L.mod f) xs) := by
      calc
        L.mod.add (L.mod.add (L.mod.neg A) B) (L.mod.add (dAdjRaw L (dTrivRaw L L.mod f) xs) A)
          = L.mod.add (L.mod.add (L.mod.neg A) A) (L.mod.add B (dAdjRaw L (dTrivRaw L L.mod f) xs)) := by
            rw [L.mod.add_comm (dAdjRaw L (dTrivRaw L L.mod f) xs) A, mod_add_add_add_comm]
        _ = L.mod.add B (dAdjRaw L (dTrivRaw L L.mod f) xs) := by
            rw [mod_neg_add, L.mod.zero_add]
    rw [hcancelA]
    let F : Fin (k + 3) → Fin (k + 3) → Fin (k + 3) → L.mod.Carrier := fun b c a =>
      if h : b ≠ c ∧ a ≠ b ∧ a ≠ c then
        let j' := removeIdx b c (Ne.symm h.1)
        let a1 := removeIdx b a h.2.1
        let k' := removeIdx j' a1 (fun heq => h.2.2 (by
          have := congrArg (finSkip b) heq; rw [finSkip_removeIdx, finSkip_removeIdx] at this; exact this))
        signSmul L.mod (xor (pullTripleSign xs b c a h.1 h.2.1 h.2.2) ((xs a).par && xor (xs b).par (xs c).par))
          (L.bracket (xs a).val (f (finCons (homBracket L (xs b) (xs c)) (finRemove k' (finRemove j' (finRemove b xs))))))
      else L.mod.zero
    have hB_eq : B = modFinSum L.mod (fun b : Fin (k + 3) => modFinSum L.mod (fun c : Fin (k + 3) => modFinSum L.mod (fun a : Fin (k + 3) =>
        if b.val < c.val ∧ a ≠ b ∧ a ≠ c then F b c a else L.mod.zero))) := by
      simp only [B]
      rw [← modFinSum_neg, ← modFinSum_triple_expand F]
      apply modFinSum_congr; intro i
      rw [← modFinSum_neg]
      apply modFinSum_congr; intro j'
      by_cases hij : i.val ≤ j'.val
      · simp only [hij, ↓reduceIte]
        rw [← modFinSum_neg]
        apply modFinSum_congr; intro k'
        have h1 : i ≠ finSkip i j' := Ne.symm (finSkip_ne i j')
        have h2 : finSkip i (finSkip j' k') ≠ i := finSkip_ne i _
        have h3 : finSkip i (finSkip j' k') ≠ finSkip i j' := fun h => finSkip_ne j' k' (finSkip_inj i h)
        simp only [F]
        rw [dif_pos ⟨h1, h2, h3⟩]
        simp only [pullTripleSign, removeIdx_finSkip]
        rw [← signSmul_true, signSmul_signSmul]
        have hxor5 : ∀ a b c d e : Bool,
            xor true (xor a (xor true (xor (c && xor d e) b))) = xor (xor a b) (c && xor d e) := by
          intro a b c d e; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
        exact congrArg
          (fun s => signSmul L.mod s
            (L.bracket (xs (finSkip i (finSkip j' k'))).val
              (f (finCons (homBracket L (xs i) (xs (finSkip i j')))
                (finRemove k' (finRemove j' (finRemove i xs)))))))
          (hxor5
            (pullPairSignBool xs i j')
            (pullSignBool (finRemove j' (finRemove i xs)) k')
            (xs (finSkip i (finSkip j' k'))).par
            (xs i).par
            (xs (finSkip i j')).par)
      · simp [hij, mod_neg_zero]
    have hAT_eq : dAdjRaw L (dTrivRaw L L.mod f) xs =
        L.mod.neg (modFinSum L.mod (fun b : Fin (k + 3) => modFinSum L.mod (fun c : Fin (k + 3) => modFinSum L.mod (fun a : Fin (k + 3) =>
          if b.val < c.val ∧ a ≠ b ∧ a ≠ c then F b c a else L.mod.zero)))) := by
      simp only [dAdjRaw, dTrivRaw]
      rw [← modFinSum_triple_expand_adj F, ← modFinSum_neg]
      apply modFinSum_congr; intro a
      rw [bracket_neg_right, signSmul_neg]
      congr 1
      rw [modFinSum_bracket_right, ← modFinSum_signSmul]
      apply modFinSum_congr; intro u
      rw [modFinSum_bracket_right, ← modFinSum_signSmul]
      apply modFinSum_congr; intro v'
      by_cases huv : u.val ≤ v'.val
      · simp only [huv, ↓reduceIte]
        rw [bracket_signSmul_right, signSmul_signSmul]
        have hbc : (finSkip a u).val < (finSkip a (finSkip u v')).val := by
          rw [finSkip_lt_iff]; simp only [finSkip]; split <;> dsimp <;> omega
        have h1 : finSkip a u ≠ finSkip a (finSkip u v') := fun h => by have := congrArg Fin.val h; omega
        have h2 : a ≠ finSkip a u := Ne.symm (finSkip_ne a u)
        have h3 : a ≠ finSkip a (finSkip u v') := Ne.symm (finSkip_ne a _)
        simp only [F]
        rw [dif_pos ⟨h1, h2, h3⟩]
        have hrem := finRemove_triple_comm1 xs (finSkip a u) (finSkip a (finSkip u v')) a hbc h2 h3
        rw [hrem]
        simp only [removeIdx_finSkip]
        have hcyc := pullTripleSign_cycle xs (finSkip a u) (finSkip a (finSkip u v')) a hbc h2 h3
        rw [← hcyc]
        simp only [pullTripleSign, pullPairSignBool, removeIdx_finSkip]
        rw [Bool.xor_assoc]
        rfl
      · simp [huv, bracket_zero_right, signSmul_zero]
    rw [hB_eq, hAT_eq, L.mod.add_neg]

end SquareZero

-- Section 5: E1Term isomorphism with Fin r → ScalarCoh

section E1Iso

variable {R : CommRingData} {L : PosGradedLieSuperAlg R}

lemma scalarCohRel_refl {p n : Nat} (f : ScalarCocycle L p n) : ScalarCohRel L p f f := by
  cases n with
  | zero => rfl
  | succ k =>
    refine ⟨fun _ => R.zero, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro _ _ _ _ _ _; symm; exact R.zero_add R.zero
    · intro _ _ r _; symm; exact mod_smul_zero (rModSelf R) r
    · intro _ _ _; symm; exact signSmul_zero (rModSelf R) _
    · intro _ _; rfl
    · intro xs; erw [dTrivRaw_zero (M := rModSelf R)]; exact (mod_add_zero (rModSelf R) _).symm

lemma scalarCohRel_symm {p n : Nat} {f g : ScalarCocycle L p n} (h : ScalarCohRel L p f g) :
    ScalarCohRel L p g f := by
  cases n with
  | zero => exact h.symm
  | succ k =>
    rcases h with ⟨hh, hsc, heq⟩
    refine ⟨fun xs => R.neg (hh xs), ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro xs i x y hd hp
      exact (congrArg R.neg (hsc.1.1 xs i x y hd hp)).trans (mod_neg_add_distrib (rModSelf R) _ _)
    · intro xs i r x
      exact (congrArg R.neg (hsc.1.2.1 xs i r x)).trans (mod_smul_neg (rModSelf R) _ _).symm
    · intro xs i hi
      exact (congrArg R.neg (hsc.1.2.2 xs i hi)).trans (signSmul_neg (rModSelf R) _ _).symm
    · intro xs hdeg
      exact (congrArg R.neg (hsc.2 xs hdeg)).trans (mod_neg_zero (rModSelf R))
    · intro xs
      have hneg_d : dTrivRaw L (rModSelf R) (fun ys => R.neg (hh ys)) xs =
          R.neg (dTrivRaw L (rModSelf R) hh xs) := by
        cases k with
        | zero => exact (mod_neg_zero (rModSelf R)).symm
        | succ k' =>
          simp only [dTrivRaw]
          congr 1
          erw [← modFinSum_neg (rModSelf R)]
          apply modFinSum_congr; intro i
          erw [← modFinSum_neg (rModSelf R)]
          apply modFinSum_congr; intro j'
          split
          · erw [signSmul_neg (rModSelf R)]
          · exact (mod_neg_zero (rModSelf R)).symm
      erw [hneg_d, heq xs]
      exact (mod_add_neg_cancel_right (rModSelf R) _ _).symm

lemma scalarCohRel_trans {p n : Nat} {f g e : ScalarCocycle L p n}
    (h1 : ScalarCohRel L p f g) (h2 : ScalarCohRel L p g e) :
    ScalarCohRel L p f e := by
  cases n with
  | zero => exact h1.trans h2
  | succ k =>
    rcases h1 with ⟨hh1, hsc1, heq1⟩
    rcases h2 with ⟨hh2, hsc2, heq2⟩
    refine ⟨fun xs => R.add (hh2 xs) (hh1 xs), ⟨isSuperAlt_add hsc2.1 hsc1.1, ?_⟩, ?_⟩
    · intro xs hdeg
      show R.add (hh2 xs) (hh1 xs) = R.zero
      rw [hsc2.2 xs hdeg, hsc1.2 xs hdeg]
      exact R.zero_add R.zero
    · intro xs
      have hadd : dTrivRaw L (rModSelf R) (fun ys => R.add (hh2 ys) (hh1 ys)) xs =
          R.add (dTrivRaw L (rModSelf R) hh2 xs) (dTrivRaw L (rModSelf R) hh1 xs) :=
        dTrivRaw_add (M := rModSelf R) hh2 hh1 xs
      erw [hadd, heq1 xs, heq2 xs]
      exact R.add_assoc _ _ _

lemma quot_scalarCoh_exact {p n : Nat} {a b : ScalarCocycle L p n}
    (h : Quot.mk (ScalarCohRel L p (n := n)) a = Quot.mk (ScalarCohRel L p (n := n)) b) :
    ScalarCohRel L p a b := by
  let P : ScalarCoh L p n → Prop :=
    Quot.lift (fun x => ScalarCohRel L p a x) (fun x y hxy =>
      propext ⟨fun hax => scalarCohRel_trans hax hxy, fun hay => scalarCohRel_trans hay (scalarCohRel_symm hxy)⟩)
  have ha : P (Quot.mk _ a) := scalarCohRel_refl a
  rw [h] at ha
  exact ha

lemma coord_dTrivRaw {m : Int} {p n r : Nat}
    (fc : FreeComponent L (Int.ofNat p + m) r) (j : Fin r)
    {f : (Fin n → HomInput L) → L.mod.Carrier} (hf : IsAdjCochain L m n f)
    (xs : Fin (n + 1) → HomInput L) (hdeg : totalDeg xs = p) :
    dTrivRaw L (rModSelf R) (fun ys => if totalDeg ys = p then fc.coord j (f ys) else R.zero) xs =
      fc.coord j (dTrivRaw L L.mod f xs) := by
  cases n with
  | zero =>
    simp only [dTrivRaw]
    exact (fc.coord_zero j).symm
  | succ k =>
    simp only [dTrivRaw]
    have hd_all : ∀ i : Fin (k + 2), ∀ j' : Fin (k + 1),
        L.IsDeg (Int.ofNat p + m)
          (if i.val ≤ j'.val then
            signSmul L.mod (pullPairSignBool xs i j')
              (f (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))))
          else L.mod.zero) := by
      intro i j'
      split
      · apply deg_signSmul
        have h := hf.2 (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))
        rw [totalDeg_dTriv_arg, hdeg] at h
        exact h
      · exact L.deg_zero _
    rw [fc.coord_neg j _ (modFinSum_deg L _ _ (fun i => modFinSum_deg L _ _ (hd_all i)))]
    rw [modFinSum_coord fc j _ (fun i => modFinSum_deg L _ _ (hd_all i))]
    congr 1
    apply modFinSum_congr; intro i
    rw [modFinSum_coord fc j _ (hd_all i)]
    apply modFinSum_congr; intro j'
    split
    · have htd : totalDeg (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))) = p := by
        rw [totalDeg_dTriv_arg, hdeg]
      have hfd : L.IsDeg (Int.ofNat p + m) (f (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))) := by
        have h := hf.2 (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))
        rw [htd] at h; exact h
      rw [coord_signSmul fc j _ _ hfd]
      exact congrArg (signSmul (rModSelf R) (pullPairSignBool xs i j')) (if_pos htd)
    · exact (fc.coord_zero j).symm

lemma coord_isScalarCochain {m : Int} {p n r : Nat}
    (fc : FreeComponent L (Int.ofNat p + m) r) (j : Fin r)
    {f : (Fin n → HomInput L) → L.mod.Carrier} (hf : IsAdjCochain L m n f) :
    IsScalarCochain L p n (fun xs => if totalDeg xs = p then fc.coord j (f xs) else R.zero) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro xs i x y hd hp
    dsimp only
    have h1 : totalDeg (finUpdate xs i (homAdd L x y hd hp)) = totalDeg (finUpdate xs i x) := by
      have a1 := natFinSum_update (fun k => (xs k).deg) i x.deg
      have a2 : (fun k => (finUpdate xs i (homAdd L x y hd hp) k).deg) = finUpdate (fun k => (xs k).deg) i x.deg := by
        funext k; simp only [finUpdate]; split <;> rfl
      have a3 : (fun k => (finUpdate xs i x k).deg) = finUpdate (fun k => (xs k).deg) i x.deg := by
        funext k; simp only [finUpdate]; split <;> rfl
      simp only [totalDeg, a2, a3]
    have h2 : totalDeg (finUpdate xs i y) = totalDeg (finUpdate xs i x) := by
      have a2 : (fun k => (finUpdate xs i y k).deg) = finUpdate (fun k => (xs k).deg) i x.deg := by
        funext k; simp only [finUpdate]
        split
        · exact hd.symm
        · rfl
      have a3 : (fun k => (finUpdate xs i x k).deg) = finUpdate (fun k => (xs k).deg) i x.deg := by
        funext k; simp only [finUpdate]; split <;> rfl
      simp only [totalDeg, a2, a3]
    rw [h1, h2]
    by_cases hp_eq : totalDeg (finUpdate xs i x) = p
    · simp only [hp_eq, ↓reduceIte]
      rw [hf.1.1 xs i x y hd hp]
      have hx : L.IsDeg (Int.ofNat p + m) (f (finUpdate xs i x)) := by
        have := hf.2 (finUpdate xs i x); rw [hp_eq] at this; exact this
      have hy : L.IsDeg (Int.ofNat p + m) (f (finUpdate xs i y)) := by
        have := hf.2 (finUpdate xs i y); rw [h2, hp_eq] at this; exact this
      exact fc.coord_add j _ _ hx hy
    · dsimp only [rModSelf]
      rw [if_neg hp_eq, if_neg hp_eq, if_neg hp_eq]
      exact (R.zero_add R.zero).symm
  · intro xs i c x
    dsimp only
    have h1 : totalDeg (finUpdate xs i (homSmul L c x)) = totalDeg (finUpdate xs i x) := by
      have a2 : (fun k => (finUpdate xs i (homSmul L c x) k).deg) = finUpdate (fun k => (xs k).deg) i x.deg := by
        funext k; simp only [finUpdate]; split <;> rfl
      have a3 : (fun k => (finUpdate xs i x k).deg) = finUpdate (fun k => (xs k).deg) i x.deg := by
        funext k; simp only [finUpdate]; split <;> rfl
      simp only [totalDeg, a2, a3]
    rw [h1]
    by_cases hp_eq : totalDeg (finUpdate xs i x) = p
    · simp only [hp_eq, ↓reduceIte]
      rw [hf.1.2.1 xs i c x]
      have hx : L.IsDeg (Int.ofNat p + m) (f (finUpdate xs i x)) := by
        have := hf.2 (finUpdate xs i x); rw [hp_eq] at this; exact this
      exact fc.coord_smul j c _ hx
    · rw [if_neg hp_eq, if_neg hp_eq]
      exact (mod_smul_zero (rModSelf R) c).symm
  · intro xs i hi
    dsimp only
    rw [totalDeg_swapAdj]
    by_cases hp_eq : totalDeg xs = p
    · simp only [hp_eq, ↓reduceIte]
      rw [hf.1.2.2 xs i hi]
      have hx : L.IsDeg (Int.ofNat p + m) (f xs) := by
        have := hf.2 xs; rw [hp_eq] at this; exact this
      exact coord_signSmul fc j _ _ hx
    · rw [if_neg hp_eq, if_neg hp_eq]
      exact (signSmul_zero (rModSelf R) _).symm
  · intro xs hne
    simp [hne]

def e1ToScalarCocycle {m : Int} {p n r : Nat}
    (fc : FreeComponent L (Int.ofNat p + m) r) (f : E1Cocycle L m p n) (j : Fin r) :
    ScalarCocycle L p n :=
  ⟨fun xs => if totalDeg xs = p then fc.coord j (f.1 xs) else R.zero,
   coord_isScalarCochain fc j f.2.1,
   by
    funext xs
    by_cases hdeg : totalDeg xs = p
    · refine Eq.trans (coord_dTrivRaw fc j f.2.1 xs hdeg) ?_
      have hce0 : dCERaw L f.1 xs = L.mod.zero := f.2.2.2 xs (by omega)
      have hadj0 : dAdjRaw L f.1 xs = L.mod.zero := dAdjRaw_inFilt f.2.2.1 xs (by omega)
      have htriv0 : dTrivRaw L L.mod f.1 xs = L.mod.zero := by
        have h1 : L.mod.add (dTrivRaw L L.mod f.1 xs) L.mod.zero = L.mod.zero :=
          Eq.trans (congrArg (L.mod.add (dTrivRaw L L.mod f.1 xs)) hadj0.symm) hce0
        exact Eq.trans (mod_add_zero L.mod _).symm h1
      exact Eq.trans (congrArg (fc.coord j) htriv0) (fc.coord_zero j)
    · exact (dTrivRaw_isScalarCochain (coord_isScalarCochain fc j f.2.1)).2 xs hdeg⟩

lemma e1ToScalar_respects {m : Int} {p n r : Nat}
    (fc : FreeComponent L (Int.ofNat p + m) r)
    (f g : E1Cocycle L m p n) (hrel : E1CohRel L m p f g) :
    (fun j : Fin r => Quot.mk (ScalarCohRel L p (n := n)) (e1ToScalarCocycle fc f j)) =
      (fun j : Fin r => Quot.mk (ScalarCohRel L p (n := n)) (e1ToScalarCocycle fc g j)) := by
  funext j
  apply Quot.sound
  cases n with
  | zero =>
    funext xs
    simp only [e1ToScalarCocycle]
    by_cases hdeg : totalDeg xs = p
    · simp [hdeg, hrel xs hdeg]
    · simp [hdeg]
  | succ k =>
    rcases hrel with ⟨hh, hadj, hfilt, heq⟩
    refine ⟨fun xs => if totalDeg xs = p then fc.coord j (hh xs) else R.zero,
      coord_isScalarCochain fc j hadj, ?_⟩
    intro xs
    simp only [e1ToScalarCocycle]
    by_cases hdeg : totalDeg xs = p
    · simp only [hdeg, ↓reduceIte]
      have hadj0 : dAdjRaw L hh xs = L.mod.zero := dAdjRaw_inFilt hfilt xs (by omega)
      have hce_eq : dCERaw L hh xs = dTrivRaw L L.mod hh xs := by
        show L.mod.add (dTrivRaw L L.mod hh xs) (dAdjRaw L hh xs) = dTrivRaw L L.mod hh xs
        rw [hadj0, mod_add_zero]
      have hg_deg : L.IsDeg (Int.ofNat p + m) (g.1 xs) := by
        have h := g.2.1.2 xs; erw [hdeg] at h; exact h
      have htriv_deg : L.IsDeg (Int.ofNat p + m) (dTrivRaw L L.mod hh xs) := by
        have h := (dTrivRaw_isAdjCochain hadj).2 xs; rw [hdeg] at h; exact h
      have hlhs : fc.coord j (f.1 xs) = R.add (fc.coord j (g.1 xs)) (fc.coord j (dTrivRaw L L.mod hh xs)) := by
        have h1 : f.1 xs = L.mod.add (g.1 xs) (dTrivRaw L L.mod hh xs) :=
          Eq.trans (heq xs hdeg) (congrArg (L.mod.add (g.1 xs)) hce_eq)
        exact Eq.trans (congrArg (fc.coord j) h1) (fc.coord_add j _ _ hg_deg htriv_deg)
      exact Eq.trans hlhs (congrArg (R.add (fc.coord j (g.1 xs))) (coord_dTrivRaw fc j hadj xs hdeg).symm)
    · have h0 := (dTrivRaw_isScalarCochain (coord_isScalarCochain fc j hadj)).2 xs hdeg
      rw [if_neg hdeg, if_neg hdeg]
      exact Eq.trans (R.zero_add R.zero).symm (congrArg (R.add R.zero) h0.symm)

lemma scalarList_isAdjCochain {m : Int} {p n r : Nat}
    (fc : FreeComponent L (Int.ofNat p + m) r)
    (c : Fin r → (Fin n → HomInput L) → R.Carrier)
    (hc : ∀ j, IsScalarCochain L p n (c j)) :
    IsAdjCochain L m n (fun xs => modFinSum L.mod (fun j : Fin r => L.mod.smul (c j xs) (fc.basis j))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro xs i x y hd hp
    dsimp only
    rw [← modFinSum_add]
    apply modFinSum_congr; intro j
    rw [(hc j).1.1 xs i x y hd hp]
    exact L.mod.add_smul _ _ _
  · intro xs i s x
    dsimp only
    rw [← modFinSum_smul]
    apply modFinSum_congr; intro j
    rw [(hc j).1.2.1 xs i s x]
    exact L.mod.mul_smul _ _ _
  · intro xs i hi
    dsimp only
    rw [← modFinSum_signSmul]
    apply modFinSum_congr; intro j
    rw [(hc j).1.2.2 xs i hi]
    cases (xor true ((xs ⟨i, Nat.lt_of_succ_lt hi⟩).par && (xs ⟨i + 1, hi⟩).par))
    · rfl
    · exact mod_neg_smul L.mod _ _
  · intro xs
    by_cases hdeg : totalDeg xs = p
    · rw [hdeg]
      apply modFinSum_deg
      intro j
      exact L.deg_smul _ _ _ (fc.basis_deg j)
    · dsimp only
      have h0 : modFinSum L.mod (fun j : Fin r => L.mod.smul (c j xs) (fc.basis j)) = L.mod.zero := by
        apply modFinSum_zero; intro j
        rw [(hc j).2 xs hdeg, mod_zero_smul]
      rw [h0]
      exact L.deg_zero _

lemma scalarList_inFilt {m : Int} {p n r : Nat}
    (fc : FreeComponent L (Int.ofNat p + m) r)
    (c : Fin r → (Fin n → HomInput L) → R.Carrier)
    (hc : ∀ j, IsScalarCochain L p n (c j)) :
    InFilt L p (fun xs => modFinSum L.mod (fun j : Fin r => L.mod.smul (c j xs) (fc.basis j))) := by
  intro xs hlt
  apply modFinSum_zero; intro j
  rw [(hc j).2 xs (by omega), mod_zero_smul]

lemma dTrivRaw_scalarList {m : Int} {p n r : Nat}
    (fc : FreeComponent L (Int.ofNat p + m) r)
    (c : Fin r → (Fin n → HomInput L) → R.Carrier)
    (xs : Fin (n + 1) → HomInput L) :
    dTrivRaw L L.mod (fun ys => modFinSum L.mod (fun j : Fin r => L.mod.smul (c j ys) (fc.basis j))) xs =
      modFinSum L.mod (fun j : Fin r => L.mod.smul (dTrivRaw L (rModSelf R) (c j) xs) (fc.basis j)) := by
  cases n with
  | zero =>
    simp only [dTrivRaw]
    symm
    apply modFinSum_zero; intro j
    exact mod_zero_smul L.mod _
  | succ k =>
    simp only [dTrivRaw]
    have hcomm : modFinSum L.mod (fun i : Fin (k + 2) => modFinSum L.mod (fun j' : Fin (k + 1) =>
        if i.val ≤ j'.val then
          signSmul L.mod (pullPairSignBool xs i j')
            (modFinSum L.mod (fun j : Fin r => L.mod.smul (c j (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))) (fc.basis j)))
        else L.mod.zero)) =
      modFinSum L.mod (fun j : Fin r => modFinSum L.mod (fun i : Fin (k + 2) => modFinSum L.mod (fun j' : Fin (k + 1) =>
        if i.val ≤ j'.val then
          signSmul L.mod (pullPairSignBool xs i j')
            (L.mod.smul (c j (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))) (fc.basis j))
        else L.mod.zero))) := by
      have h1 : modFinSum L.mod (fun i : Fin (k + 2) => modFinSum L.mod (fun j' : Fin (k + 1) =>
          if i.val ≤ j'.val then
            signSmul L.mod (pullPairSignBool xs i j')
              (modFinSum L.mod (fun j : Fin r => L.mod.smul (c j (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))) (fc.basis j)))
          else L.mod.zero)) =
        modFinSum L.mod (fun i : Fin (k + 2) => modFinSum L.mod (fun j : Fin r => modFinSum L.mod (fun j' : Fin (k + 1) =>
          if i.val ≤ j'.val then
            signSmul L.mod (pullPairSignBool xs i j')
              (L.mod.smul (c j (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs)))) (fc.basis j))
          else L.mod.zero))) := by
        apply modFinSum_congr; intro i
        rw [← modFinSum_comm L.mod]
        apply modFinSum_congr; intro j'
        split
        · rw [← modFinSum_signSmul]
        · symm; exact modFinSum_zero L.mod _ (fun _ => rfl)
      rw [h1, modFinSum_comm L.mod]
    refine Eq.trans (congrArg L.mod.neg hcomm) (Eq.trans (modFinSum_neg L.mod _).symm ?_)
    apply modFinSum_congr; intro j
    refine Eq.trans ?_ (mod_neg_smul L.mod _ (fc.basis j)).symm
    apply congrArg L.mod.neg
    have hsmul_sum : ∀ {a : Nat} (g : Fin a → R.Carrier) (v : L.mod.Carrier),
        modFinSum L.mod (fun t : Fin a => L.mod.smul (g t) v) = L.mod.smul (modFinSum (rModSelf R) g) v := by
      intro a g v
      induction a with
      | zero => exact (mod_zero_smul L.mod v).symm
      | succ a' ih =>
        simp only [modFinSum]
        rw [ih (fun t => g t.succ)]
        exact (L.mod.add_smul (g ⟨0, Nat.zero_lt_succ a'⟩) (modFinSum (rModSelf R) (fun t => g t.succ)) v).symm
    refine Eq.trans ?_ (hsmul_sum _ (fc.basis j))
    apply modFinSum_congr; intro i
    refine Eq.trans ?_ (hsmul_sum _ (fc.basis j))
    apply modFinSum_congr; intro j'
    split
    · cases pullPairSignBool xs i j'
      · rfl
      · exact (mod_neg_smul L.mod _ _).symm
    · exact (mod_zero_smul L.mod _).symm

def scalarListToE1Cocycle {m : Int} {p n r : Nat}
    (fc : FreeComponent L (Int.ofNat p + m) r)
    (c : Fin r → ScalarCocycle L p n) : E1Cocycle L m p n :=
  ⟨fun xs => modFinSum L.mod (fun j : Fin r => L.mod.smul ((c j).1 xs) (fc.basis j)),
   scalarList_isAdjCochain fc (fun j => (c j).1) (fun j => (c j).2.1),
   scalarList_inFilt fc (fun j => (c j).1) (fun j => (c j).2.1),
   by
    intro xs hlt
    simp only [dCERaw]
    rw [dTrivRaw_scalarList fc (fun j => (c j).1) xs]
    have ht0 : modFinSum L.mod (fun j : Fin r => L.mod.smul (dTrivRaw L (rModSelf R) (c j).1 xs) (fc.basis j)) = L.mod.zero := by
      apply modFinSum_zero; intro j
      rw [congrFun (c j).2.2 xs, mod_zero_smul]
    have ha0 : dAdjRaw L (fun xs => modFinSum L.mod (fun j : Fin r => L.mod.smul ((c j).1 xs) (fc.basis j))) xs = L.mod.zero :=
      dAdjRaw_inFilt (scalarList_inFilt fc (fun j => (c j).1) (fun j => (c j).2.1)) xs hlt
    rw [ht0, ha0, L.mod.zero_add]⟩

lemma e1_iso_exists {m : Int} {p n r : Nat}
    (fc : FreeComponent L (Int.ofNat p + m) r) :
    ∃ (toFun : E1Term L m p n → (Fin r → ScalarCoh L p n))
      (invFun : (Fin r → ScalarCoh L p n) → E1Term L m p n),
      (∀ x, invFun (toFun x) = x) ∧
      (∀ y, toFun (invFun y) = y) ∧
      (∀ (f : E1Cocycle L m p n) (j : Fin r),
        ∃ (c : ScalarCocycle L p n),
          toFun (Quot.mk _ f) j = Quot.mk _ c ∧
          ∀ xs, c.1 xs = if totalDeg xs = p then fc.coord j (f.1 xs) else R.zero) := by
  let toFun : E1Term L m p n → (Fin r → ScalarCoh L p n) :=
    Quot.lift (fun f j => Quot.mk _ (e1ToScalarCocycle fc f j)) (e1ToScalar_respects fc)
  let pickRep : (Fin r → ScalarCoh L p n) → Fin r → ScalarCocycle L p n :=
    fun y j => Classical.choose (Quot.exists_rep (y j))
  let invFun : (Fin r → ScalarCoh L p n) → E1Term L m p n :=
    fun y => Quot.mk _ (scalarListToE1Cocycle fc (pickRep y))
  refine ⟨toFun, invFun, ?_, ?_, ?_⟩
  · -- invFun (toFun x) = x
    apply Quot.ind
    intro f
    apply Quot.sound
    let c' := pickRep (toFun (Quot.mk _ f))
    have hrel : ∀ j : Fin r, ScalarCohRel L p (c' j) (e1ToScalarCocycle fc f j) := by
      intro j
      apply quot_scalarCoh_exact
      exact Classical.choose_spec (Quot.exists_rep (toFun (Quot.mk _ f) j))
    cases n with
    | zero =>
      intro xs hdeg
      simp only [scalarListToE1Cocycle]
      have hfdeg : L.IsDeg (Int.ofNat p + m) (f.1 xs) := by
        have := f.2.1.2 xs; rw [hdeg] at this; exact this
      rw [fc.expand (f.1 xs) hfdeg]
      apply modFinSum_congr; intro j
      have hcj := congrFun (hrel j) xs
      simp only [e1ToScalarCocycle, hdeg, ↓reduceIte] at hcj
      exact congrArg (fun r => L.mod.smul r (fc.basis j)) hcj
    | succ k =>
      have hex : ∀ j : Fin r, ∃ h : (Fin k → HomInput L) → R.Carrier,
          IsScalarCochain L p k h ∧
          ∀ xs, (c' j).1 xs = R.add ((e1ToScalarCocycle fc f j).1 xs) (dTrivRaw L (rModSelf R) h xs) := hrel
      let hj : Fin r → (Fin k → HomInput L) → R.Carrier := fun j => Classical.choose (hex j)
      have hj_sc : ∀ j, IsScalarCochain L p k (hj j) := fun j => (Classical.choose_spec (hex j)).1
      have hj_eq : ∀ j xs, (c' j).1 xs = R.add ((e1ToScalarCocycle fc f j).1 xs) (dTrivRaw L (rModSelf R) (hj j) xs) :=
        fun j => (Classical.choose_spec (hex j)).2
      refine ⟨fun xs => modFinSum L.mod (fun j : Fin r => L.mod.smul (hj j xs) (fc.basis j)),
        scalarList_isAdjCochain fc hj hj_sc, scalarList_inFilt fc hj hj_sc, ?_⟩
      intro xs hdeg
      simp only [scalarListToE1Cocycle, dCERaw]
      have hadj0 : dAdjRaw L (fun ys => modFinSum L.mod (fun j : Fin r => L.mod.smul (hj j ys) (fc.basis j))) xs = L.mod.zero :=
        dAdjRaw_inFilt (scalarList_inFilt fc hj hj_sc) xs (by omega)
      rw [hadj0, mod_add_zero, dTrivRaw_scalarList fc hj xs]
      have hfdeg : L.IsDeg (Int.ofNat p + m) (f.1 xs) := by
        have := f.2.1.2 xs; rw [hdeg] at this; exact this
      conv => rhs; rw [fc.expand (f.1 xs) hfdeg]
      rw [← modFinSum_add]
      apply modFinSum_congr; intro j
      have hc_scalar : (c' j).1 xs = R.add (fc.coord j (f.1 xs)) (dTrivRaw L (rModSelf R) (hj j) xs) :=
        Eq.trans (hj_eq j xs)
          (congrArg (fun a => R.add a (dTrivRaw L (rModSelf R) (hj j) xs))
            (if_pos hdeg : (e1ToScalarCocycle fc f j).1 xs = fc.coord j (f.1 xs)))
      exact Eq.trans (congrArg (fun r => L.mod.smul r (fc.basis j)) hc_scalar)
        (L.mod.add_smul (fc.coord j (f.1 xs)) (dTrivRaw L (rModSelf R) (hj j) xs) (fc.basis j))
  · -- toFun (invFun y) = y
    intro y
    funext j
    have hspec : Quot.mk _ (pickRep y j) = y j := Classical.choose_spec (Quot.exists_rep (y j))
    rw [← hspec]
    have heq_cocycle : e1ToScalarCocycle fc (scalarListToE1Cocycle fc (pickRep y)) j = pickRep y j := by
      apply Subtype.ext
      funext xs
      simp only [e1ToScalarCocycle, scalarListToE1Cocycle]
      by_cases hdeg : totalDeg xs = p
      · simp only [hdeg, ↓reduceIte]
        rw [modFinSum_coord fc j _ (fun i => L.deg_smul _ _ _ (fc.basis_deg i))]
        refine Eq.trans (modFinSum_single (rModSelf R) j _ ?_) ?_
        · intro i hij
          rw [fc.coord_smul j _ _ (fc.basis_deg i), fc.coord_basis i j]
          simp only [hij, ↓reduceIte]
          rw [R.mul_comm]
          exact mod_zero_smul (rModSelf R) _
        · rw [fc.coord_smul j _ _ (fc.basis_deg j), fc.coord_basis j j]
          simp only [↓reduceIte]
          rw [R.mul_comm, R.one_mul]
      · simp only [hdeg, ↓reduceIte]
        exact ((pickRep y j).2.1.2 xs hdeg).symm
    change Quot.mk _ (e1ToScalarCocycle fc (scalarListToE1Cocycle fc (pickRep y)) j) = Quot.mk _ (pickRep y j)
    rw [heq_cocycle]
  · -- formula for toFun
    intro f j
    exact ⟨e1ToScalarCocycle fc f j, rfl, fun _ => rfl⟩

end E1Iso

-- Section 6: Part 2 - Homogeneous degree decomposition of d_CE and d_r formulas

section HomDecomp

variable {R : CommRingData} {L : PosGradedLieSuperAlg R}

lemma dTrivRaw_homPartRaw {n : Nat} (f : (Fin n → HomInput L) → L.mod.Carrier)
    (k : Nat) (xs : Fin (n + 1) → HomInput L) (hdeg : totalDeg xs = k) :
    dTrivRaw L L.mod f xs = dTrivRaw L L.mod (homPartRaw L k f) xs := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [dTrivRaw]
    congr 1
    apply modFinSum_congr; intro i
    apply modFinSum_congr; intro j'
    split
    · simp only [homPartRaw, totalDeg_dTriv_arg, hdeg, ↓reduceIte]
    · rfl

lemma dTrivRaw_homPartRaw_ne {n : Nat} (f : (Fin n → HomInput L) → L.mod.Carrier)
    (k : Nat) (xs : Fin (n + 1) → HomInput L) (hne : totalDeg xs ≠ k) :
    dTrivRaw L L.mod (homPartRaw L k f) xs = L.mod.zero := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [dTrivRaw]
    have h0 : modFinSum L.mod (fun i : Fin (m + 2) => modFinSum L.mod (fun j' : Fin (m + 1) =>
        if i.val ≤ j'.val then
          signSmul L.mod (pullPairSignBool xs i j')
            (homPartRaw L k f (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))))
        else L.mod.zero)) = L.mod.zero := by
      apply modFinSum_zero; intro i
      apply modFinSum_zero; intro j'
      split
      · simp only [homPartRaw, totalDeg_dTriv_arg, hne, ↓reduceIte, signSmul_zero]
      · rfl
    rw [h0, mod_neg_zero]

lemma dAdjRaw_homDecomp {p n : Nat} (f : (Fin n → HomInput L) → L.mod.Carrier)
    (hfilt : InFilt L p f) (k : Nat) (xs : Fin (n + 1) → HomInput L) (hdeg : totalDeg xs = p + k) :
    dAdjRaw L f xs =
      modFinSum L.mod (fun j : Fin k =>
        dAdjDegRaw L (j.val + 1) (homPartRaw L (p + k - (j.val + 1)) f) xs) := by
  simp only [dAdjRaw, dAdjDegRaw]
  rw [modFinSum_comm L.mod]
  apply modFinSum_congr; intro i
  have htd := totalDeg_remove i xs
  have hpos := (xs i).deg_pos
  by_cases hle : (xs i).deg ≤ k
  · have hidx : (xs i).deg - 1 < k := by omega
    rw [modFinSum_single L.mod ⟨(xs i).deg - 1, hidx⟩]
    · have heq1 : (xs i).deg = (xs i).deg - 1 + 1 := by omega
      have heq2 : totalDeg (finRemove i xs) = p + k - ((xs i).deg - 1 + 1) := by omega
      dsimp only [homPartRaw]
      rw [if_pos heq1, if_pos heq2]
    · intro j hj
      have hne : (xs i).deg ≠ j.val + 1 := by
        intro heq; apply hj; apply Fin.ext; dsimp only; omega
      simp [hne]
  · have hrem : totalDeg (finRemove i xs) < p := by omega
    rw [hfilt _ hrem, bracket_zero_right, signSmul_zero]
    symm
    apply modFinSum_zero; intro j
    have hne : (xs i).deg ≠ j.val + 1 := by omega
    simp [hne]

lemma part2_all {m : Int} {p n : Nat} (f : (Fin n → HomInput L) → L.mod.Carrier)
    (hf : IsAdjCochain L m n f) (hfilt : InFilt L p f) :
    (∀ (k : Nat) (xs : Fin (n + 1) → HomInput L), totalDeg xs = p + k →
      dCERaw L f xs =
        L.mod.add (dTrivRaw L L.mod (homPartRaw L (p + k) f) xs)
          (modFinSum L.mod (fun j : Fin k =>
            dAdjDegRaw L (j.val + 1) (homPartRaw L (p + k - (j.val + 1)) f) xs))) ∧
    (∀ (r : Nat),
      InFilt L (p + r) (dCERaw L f) ↔
        ∀ (k : Nat), k < r → ∀ (xs : Fin (n + 1) → HomInput L), totalDeg xs = p + k →
          L.mod.add (dTrivRaw L L.mod (homPartRaw L (p + k) f) xs)
            (modFinSum L.mod (fun j : Fin k =>
              dAdjDegRaw L (j.val + 1) (homPartRaw L (p + k - (j.val + 1)) f) xs)) = L.mod.zero) ∧
    (∀ (r : Nat), 1 ≤ r → InFilt L (p + r) (dCERaw L f) →
      (∀ xs, totalDeg xs = p + r → homPartRaw L (p + r) f = (fun _ => L.mod.zero) →
        dCERaw L f xs =
          modFinSum L.mod (fun j : Fin r =>
            dAdjDegRaw L (j.val + 1) (homPartRaw L (p + r - (j.val + 1)) f) xs)) ∧
      dTrivRaw L L.mod (homPartRaw L (p + r) (dCERaw L f)) = fun _ => L.mod.zero) := by
  have h1 : ∀ (k : Nat) (xs : Fin (n + 1) → HomInput L), totalDeg xs = p + k →
      dCERaw L f xs =
        L.mod.add (dTrivRaw L L.mod (homPartRaw L (p + k) f) xs)
          (modFinSum L.mod (fun j : Fin k =>
            dAdjDegRaw L (j.val + 1) (homPartRaw L (p + k - (j.val + 1)) f) xs)) := by
    intro k xs hdeg
    simp only [dCERaw]
    rw [dTrivRaw_homPartRaw f (p + k) xs hdeg, dAdjRaw_homDecomp f hfilt k xs hdeg]
  refine ⟨h1, ?_, ?_⟩
  · intro r
    constructor
    · intro hfr k hkr xs hdeg
      rw [← h1 k xs hdeg]
      exact hfr xs (by omega)
    · intro hall xs hlt
      by_cases hltp : totalDeg xs < p
      · exact dCERaw_inFilt hfilt xs hltp
      · have hge : p ≤ totalDeg xs := by omega
        let k := totalDeg xs - p
        have hkr : k < r := by omega
        have hdeg : totalDeg xs = p + k := by omega
        rw [h1 k xs hdeg]
        exact hall k hkr xs hdeg
  · intro r _ hfr
    refine ⟨?_, ?_⟩
    · intro xs hdeg hzero
      rw [h1 r xs hdeg, hzero, dTrivRaw_zero, L.mod.zero_add]
    · funext xs
      by_cases hdeg : totalDeg xs = p + r
      · rw [← dTrivRaw_homPartRaw (dCERaw L f) (p + r) xs hdeg]
        have hce2 := congrFun (dCERaw_sq_zero hf) xs
        simp only [dCERaw] at hce2
        have hadj0 : dAdjRaw L (dCERaw L f) xs = L.mod.zero := dAdjRaw_inFilt hfr xs (by omega)
        rw [hadj0, mod_add_zero] at hce2
        exact hce2
      · exact dTrivRaw_homPartRaw_ne (dCERaw L f) (p + r) xs hdeg

end HomDecomp

-- Section 7: Part 3 - Concrete 5-dimensional truncated Neveu-Schwarz superalgebra over Int

section NSWitness

abbrev intRing : CommRingData where
  Carrier := Int
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_neg := fun x => by omega
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  mul_add := Int.mul_add
  add_mul := Int.add_mul

abbrev Vec5 := Int × Int × Int × Int × Int

abbrev vec5Mod : RMod intRing where
  Carrier := Vec5
  zero := (0, 0, 0, 0, 0)
  add := fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)
  neg := fun a => (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2.1, -a.2.2.2.2)
  smul := fun (r : Int) (a : Vec5) => (r * a.1, r * a.2.1, r * a.2.2.1, r * a.2.2.2.1, r * a.2.2.2.2)
  add_assoc := fun ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩ ⟨c1, c2, c3, c4, c5⟩ => by
    change ((a1 + b1) + c1, (a2 + b2) + c2, (a3 + b3) + c3, (a4 + b4) + c4, (a5 + b5) + c5) =
      (a1 + (b1 + c1), a2 + (b2 + c2), a3 + (b3 + c3), a4 + (b4 + c4), a5 + (b5 + c5))
    exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))
  zero_add := fun ⟨a1, a2, a3, a4, a5⟩ => by
    change ((0 : Int) + a1, (0 : Int) + a2, (0 : Int) + a3, (0 : Int) + a4, (0 : Int) + a5) = (a1, a2, a3, a4, a5)
    exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))
  add_comm := fun ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩ => by
    change (a1 + b1, a2 + b2, a3 + b3, a4 + b4, a5 + b5) = (b1 + a1, b2 + a2, b3 + a3, b4 + a4, b5 + a5)
    exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))
  add_neg := fun ⟨a1, a2, a3, a4, a5⟩ => by
    change (a1 + -a1, a2 + -a2, a3 + -a3, a4 + -a4, a5 + -a5) = ((0 : Int), 0, 0, 0, 0)
    exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))
  smul_add := fun (r : Int) ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩ => by
    change (r * (a1 + b1), r * (a2 + b2), r * (a3 + b3), r * (a4 + b4), r * (a5 + b5)) =
      (r * a1 + r * b1, r * a2 + r * b2, r * a3 + r * b3, r * a4 + r * b4, r * a5 + r * b5)
    exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))
  add_smul := fun (r : Int) (s : Int) ⟨a1, a2, a3, a4, a5⟩ => by
    change ((r + s) * a1, (r + s) * a2, (r + s) * a3, (r + s) * a4, (r + s) * a5) =
      (r * a1 + s * a1, r * a2 + s * a2, r * a3 + s * a3, r * a4 + s * a4, r * a5 + s * a5)
    exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))
  mul_smul := fun (r : Int) (s : Int) ⟨a1, a2, a3, a4, a5⟩ => by
    change ((r * s) * a1, (r * s) * a2, (r * s) * a3, (r * s) * a4, (r * s) * a5) =
      (r * (s * a1), r * (s * a2), r * (s * a3), r * (s * a4), r * (s * a5))
    exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))
  one_smul := fun ⟨a1, a2, a3, a4, a5⟩ => by
    change ((1 : Int) * a1, (1 : Int) * a2, (1 : Int) * a3, (1 : Int) * a4, (1 : Int) * a5) = (a1, a2, a3, a4, a5)
    exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))

def nsBracket (a b : Vec5) : Vec5 :=
  (0,
   2 * a.1 * b.1,
   0,
   2 * a.1 * b.2.2.1 + 2 * a.2.2.1 * b.1,
   -2 * a.2.1 * b.2.2.1 + 2 * a.2.2.1 * b.2.1 + a.2.2.2.1 * b.1 - a.1 * b.2.2.2.1)

def nsIsHom (d : Nat) (p : Bool) (v : Vec5) : Prop :=
  (v.1 ≠ 0 → d = 1 ∧ p = true) ∧
  (v.2.1 ≠ 0 → d = 2 ∧ p = false) ∧
  (v.2.2.1 ≠ 0 → d = 3 ∧ p = true) ∧
  (v.2.2.2.1 ≠ 0 → d = 4 ∧ p = false) ∧
  (v.2.2.2.2 ≠ 0 → d = 5 ∧ p = true)

def nsIsDeg (k : Int) (v : Vec5) : Prop :=
  (v.1 ≠ 0 → k = 1) ∧
  (v.2.1 ≠ 0 → k = 2) ∧
  (v.2.2.1 ≠ 0 → k = 3) ∧
  (v.2.2.2.1 ≠ 0 → k = 4) ∧
  (v.2.2.2.2 ≠ 0 → k = 5)

def nsAlg : PosGradedLieSuperAlg intRing where
  mod := vec5Mod
  bracket := nsBracket
  IsHom := nsIsHom
  IsDeg := nsIsDeg
  hom_zero := fun _ _ => by simp [nsIsHom]
  hom_add := fun d p x y hx hy => by
    rcases hx with ⟨h1, h2, h3, h4, h5⟩
    rcases hy with ⟨g1, g2, g3, g4, g5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; by_cases hx1 : x.1 = 0
      · exact g1 (by simp [hx1] at h; exact h)
      · exact h1 hx1
    · intro h; by_cases hx2 : x.2.1 = 0
      · exact g2 (by simp [hx2] at h; exact h)
      · exact h2 hx2
    · intro h; by_cases hx3 : x.2.2.1 = 0
      · exact g3 (by simp [hx3] at h; exact h)
      · exact h3 hx3
    · intro h; by_cases hx4 : x.2.2.2.1 = 0
      · exact g4 (by simp [hx4] at h; exact h)
      · exact h4 hx4
    · intro h; by_cases hx5 : x.2.2.2.2 = 0
      · exact g5 (by simp [hx5] at h; exact h)
      · exact h5 hx5
  hom_neg := fun d p x hx => by
    rcases hx with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h
    · exact h1 (by simp at h; omega)
    · exact h2 (by simp at h; omega)
    · exact h3 (by simp at h; omega)
    · exact h4 (by simp at h; omega)
    · exact h5 (by simp at h; omega)
  hom_smul := fun d p (r : Int) x hx => by
    rcases hx with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h
    · exact h1 (by intro h0; apply h; show (r : Int) * x.1 = 0; rw [h0, Int.mul_zero])
    · exact h2 (by intro h0; apply h; show (r : Int) * x.2.1 = 0; rw [h0, Int.mul_zero])
    · exact h3 (by intro h0; apply h; show (r : Int) * x.2.2.1 = 0; rw [h0, Int.mul_zero])
    · exact h4 (by intro h0; apply h; show (r : Int) * x.2.2.2.1 = 0; rw [h0, Int.mul_zero])
    · exact h5 (by intro h0; apply h; show (r : Int) * x.2.2.2.2 = 0; rw [h0, Int.mul_zero])
  deg_zero := fun _ => by simp [nsIsDeg]
  deg_add := fun k x y hx hy => by
    rcases hx with ⟨h1, h2, h3, h4, h5⟩
    rcases hy with ⟨g1, g2, g3, g4, g5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; by_cases hx1 : x.1 = 0
      · exact g1 (by simp [hx1] at h; exact h)
      · exact h1 hx1
    · intro h; by_cases hx2 : x.2.1 = 0
      · exact g2 (by simp [hx2] at h; exact h)
      · exact h2 hx2
    · intro h; by_cases hx3 : x.2.2.1 = 0
      · exact g3 (by simp [hx3] at h; exact h)
      · exact h3 hx3
    · intro h; by_cases hx4 : x.2.2.2.1 = 0
      · exact g4 (by simp [hx4] at h; exact h)
      · exact h4 hx4
    · intro h; by_cases hx5 : x.2.2.2.2 = 0
      · exact g5 (by simp [hx5] at h; exact h)
      · exact h5 hx5
  deg_neg := fun k x hx => by
    rcases hx with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h
    · exact h1 (by simp at h; omega)
    · exact h2 (by simp at h; omega)
    · exact h3 (by simp at h; omega)
    · exact h4 (by simp at h; omega)
    · exact h5 (by simp at h; omega)
  deg_smul := fun k (r : Int) x hx => by
    rcases hx with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h
    · exact h1 (by intro h0; apply h; show (r : Int) * x.1 = 0; rw [h0, Int.mul_zero])
    · exact h2 (by intro h0; apply h; show (r : Int) * x.2.1 = 0; rw [h0, Int.mul_zero])
    · exact h3 (by intro h0; apply h; show (r : Int) * x.2.2.1 = 0; rw [h0, Int.mul_zero])
    · exact h4 (by intro h0; apply h; show (r : Int) * x.2.2.2.1 = 0; rw [h0, Int.mul_zero])
    · exact h5 (by intro h0; apply h; show (r : Int) * x.2.2.2.2 = 0; rw [h0, Int.mul_zero])
  hom_to_deg := fun d p x hx => by
    rcases hx with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h
    · rw [(h1 h).1]; rfl
    · rw [(h2 h).1]; rfl
    · rw [(h3 h).1]; rfl
    · rw [(h4 h).1]; rfl
    · rw [(h5 h).1]; rfl
  bracket_add_left := fun x y z => by
    rcases x with ⟨x1, x2, x3, x4, x5⟩
    rcases y with ⟨y1, y2, y3, y4, y5⟩
    rcases z with ⟨z1, z2, z3, z4, z5⟩
    simp only [nsBracket, vec5Mod]
    exact Prod.ext rfl (Prod.ext (by grind) (Prod.ext rfl (Prod.ext (by grind) (by grind))))
  bracket_add_right := fun x y z => by
    rcases x with ⟨x1, x2, x3, x4, x5⟩
    rcases y with ⟨y1, y2, y3, y4, y5⟩
    rcases z with ⟨z1, z2, z3, z4, z5⟩
    simp only [nsBracket, vec5Mod]
    exact Prod.ext rfl (Prod.ext (by grind) (Prod.ext rfl (Prod.ext (by grind) (by grind))))
  bracket_smul_left := fun r x y => by
    rcases x with ⟨x1, x2, x3, x4, x5⟩
    rcases y with ⟨y1, y2, y3, y4, y5⟩
    simp only [nsBracket, vec5Mod]
    exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))
  bracket_smul_right := fun r x y => by
    rcases x with ⟨x1, x2, x3, x4, x5⟩
    rcases y with ⟨y1, y2, y3, y4, y5⟩
    simp only [nsBracket, vec5Mod]
    exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))
  bracket_hom := fun d₁ d₂ p₁ p₂ x y hx hy => by
    rcases hx with ⟨x1, x2, x3, x4, x5⟩
    rcases hy with ⟨y1, y2, y3, y4, y5⟩
    refine ⟨by simp [nsBracket], ?_, by simp [nsBracket], ?_, ?_⟩
    · intro h
      have hx1 : x.1 ≠ 0 := fun h0 => by simp [nsBracket, h0] at h
      have hy1 : y.1 ≠ 0 := fun h0 => by simp [nsBracket, h0] at h
      rcases x1 hx1 with ⟨hd1, hp1⟩; rcases y1 hy1 with ⟨hd2, hp2⟩
      subst hd1; subst hd2; subst hp1; subst hp2; exact ⟨rfl, rfl⟩
    · intro h
      by_cases h1 : x.1 ≠ 0 ∧ y.2.2.1 ≠ 0
      · rcases x1 h1.1 with ⟨hd1, hp1⟩; rcases y3 h1.2 with ⟨hd2, hp2⟩
        subst hd1; subst hd2; subst hp1; subst hp2; exact ⟨rfl, rfl⟩
      · have h2 : x.2.2.1 ≠ 0 ∧ y.1 ≠ 0 := by
          constructor
          · intro h0; apply h; simp only [nsBracket, h0, Int.mul_zero, Int.zero_mul, Int.add_zero]
            by_cases hx1 : x.1 = 0
            · simp [hx1]
            · have hy3 : y.2.2.1 = 0 := by
                apply Classical.byContradiction; intro hne; exact h1 ⟨hx1, hne⟩
              simp [hy3]
          · intro h0; apply h; simp only [nsBracket, h0, Int.mul_zero, Int.add_zero]
            by_cases hx1 : x.1 = 0
            · simp [hx1]
            · have hy3 : y.2.2.1 = 0 := by
                apply Classical.byContradiction; intro hne; exact h1 ⟨hx1, hne⟩
              simp [hy3]
        rcases x3 h2.1 with ⟨hd1, hp1⟩; rcases y1 h2.2 with ⟨hd2, hp2⟩
        subst hd1; subst hd2; subst hp1; subst hp2; exact ⟨rfl, rfl⟩
    · intro h
      by_cases h1 : x.2.1 ≠ 0 ∧ y.2.2.1 ≠ 0
      · rcases x2 h1.1 with ⟨hd1, hp1⟩; rcases y3 h1.2 with ⟨hd2, hp2⟩
        subst hd1; subst hd2; subst hp1; subst hp2; exact ⟨rfl, rfl⟩
      · by_cases h2 : x.2.2.1 ≠ 0 ∧ y.2.1 ≠ 0
        · rcases x3 h2.1 with ⟨hd1, hp1⟩; rcases y2 h2.2 with ⟨hd2, hp2⟩
          subst hd1; subst hd2; subst hp1; subst hp2; exact ⟨rfl, rfl⟩
        · by_cases h3 : x.2.2.2.1 ≠ 0 ∧ y.1 ≠ 0
          · rcases x4 h3.1 with ⟨hd1, hp1⟩; rcases y1 h3.2 with ⟨hd2, hp2⟩
            subst hd1; subst hd2; subst hp1; subst hp2; exact ⟨rfl, rfl⟩
          · by_cases h4 : x.1 ≠ 0 ∧ y.2.2.2.1 ≠ 0
            · rcases x1 h4.1 with ⟨hd1, hp1⟩; rcases y4 h4.2 with ⟨hd2, hp2⟩
              subst hd1; subst hd2; subst hp1; subst hp2; exact ⟨rfl, rfl⟩
            · exfalso; apply h; simp only [nsBracket]
              have e1 : x.2.1 * y.2.2.1 = 0 := by
                by_cases a : x.2.1 = 0
                · simp [a]
                · have b : y.2.2.1 = 0 := by apply Classical.byContradiction; intro hb; exact h1 ⟨a, hb⟩
                  simp [b]
              have e2 : x.2.2.1 * y.2.1 = 0 := by
                by_cases a : x.2.2.1 = 0
                · simp [a]
                · have b : y.2.1 = 0 := by apply Classical.byContradiction; intro hb; exact h2 ⟨a, hb⟩
                  simp [b]
              have e3 : x.2.2.2.1 * y.1 = 0 := by
                by_cases a : x.2.2.2.1 = 0
                · simp [a]
                · have b : y.1 = 0 := by apply Classical.byContradiction; intro hb; exact h3 ⟨a, hb⟩
                  simp [b]
              have e4 : x.1 * y.2.2.2.1 = 0 := by
                by_cases a : x.1 = 0
                · simp [a]
                · have b : y.2.2.2.1 = 0 := by apply Classical.byContradiction; intro hb; exact h4 ⟨a, hb⟩
                  simp [b]
              grind
  bracket_deg := fun d₁ k₂ p₁ x y hx hy => by
    rcases hx with ⟨x1, x2, x3, x4, x5⟩
    rcases hy with ⟨y1, y2, y3, y4, y5⟩
    refine ⟨by simp [nsBracket], ?_, by simp [nsBracket], ?_, ?_⟩
    · intro h
      have hx1 : x.1 ≠ 0 := fun h0 => by simp [nsBracket, h0] at h
      have hy1 : y.1 ≠ 0 := fun h0 => by simp [nsBracket, h0] at h
      rw [(x1 hx1).1, y1 hy1]; rfl
    · intro h
      by_cases h1 : x.1 ≠ 0 ∧ y.2.2.1 ≠ 0
      · rw [(x1 h1.1).1, y3 h1.2]; rfl
      · have h2 : x.2.2.1 ≠ 0 ∧ y.1 ≠ 0 := by
          constructor
          · intro h0; apply h; simp only [nsBracket, h0, Int.mul_zero, Int.zero_mul, Int.add_zero]
            by_cases hx1 : x.1 = 0
            · simp [hx1]
            · have hy3 : y.2.2.1 = 0 := by apply Classical.byContradiction; intro hne; exact h1 ⟨hx1, hne⟩
              simp [hy3]
          · intro h0; apply h; simp only [nsBracket, h0, Int.mul_zero, Int.add_zero]
            by_cases hx1 : x.1 = 0
            · simp [hx1]
            · have hy3 : y.2.2.1 = 0 := by apply Classical.byContradiction; intro hne; exact h1 ⟨hx1, hne⟩
              simp [hy3]
        rw [(x3 h2.1).1, y1 h2.2]; rfl
    · intro h
      by_cases h1 : x.2.1 ≠ 0 ∧ y.2.2.1 ≠ 0
      · rw [(x2 h1.1).1, y3 h1.2]; rfl
      · by_cases h2 : x.2.2.1 ≠ 0 ∧ y.2.1 ≠ 0
        · rw [(x3 h2.1).1, y2 h2.2]; rfl
        · by_cases h3 : x.2.2.2.1 ≠ 0 ∧ y.1 ≠ 0
          · rw [(x4 h3.1).1, y1 h3.2]; rfl
          · by_cases h4 : x.1 ≠ 0 ∧ y.2.2.2.1 ≠ 0
            · rw [(x1 h4.1).1, y4 h4.2]; rfl
            · exfalso; apply h; simp only [nsBracket]
              have e1 : x.2.1 * y.2.2.1 = 0 := by
                by_cases a : x.2.1 = 0
                · simp [a]
                · have b : y.2.2.1 = 0 := by apply Classical.byContradiction; intro hb; exact h1 ⟨a, hb⟩
                  simp [b]
              have e2 : x.2.2.1 * y.2.1 = 0 := by
                by_cases a : x.2.2.1 = 0
                · simp [a]
                · have b : y.2.1 = 0 := by apply Classical.byContradiction; intro hb; exact h2 ⟨a, hb⟩
                  simp [b]
              have e3 : x.2.2.2.1 * y.1 = 0 := by
                by_cases a : x.2.2.2.1 = 0
                · simp [a]
                · have b : y.1 = 0 := by apply Classical.byContradiction; intro hb; exact h3 ⟨a, hb⟩
                  simp [b]
              have e4 : x.1 * y.2.2.2.1 = 0 := by
                by_cases a : x.1 = 0
                · simp [a]
                · have b : y.2.2.2.1 = 0 := by apply Classical.byContradiction; intro hb; exact h4 ⟨a, hb⟩
                  simp [b]
              grind
  bracket_skew := fun d₁ d₂ p₁ p₂ x y hx hy => by
    rcases x with ⟨x1, x2, x3, x4, x5⟩
    rcases y with ⟨y1, y2, y3, y4, y5⟩
    rcases hx with ⟨hx1, hx2, hx3, hx4, hx5⟩
    rcases hy with ⟨hy1, hy2, hy3, hy4, hy5⟩
    cases p₁ <;> cases p₂ <;> simp only [signSmul, nsBracket, vec5Mod, Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_true, ↓reduceIte]
    · -- false, false
      have hx10 : x1 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx1 h).2
      have hx30 : x3 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx3 h).2
      have hy10 : y1 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy1 h).2
      have hy30 : y3 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy3 h).2
      subst hx10; subst hx30; subst hy10; subst hy30
      exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))
    · -- false, true
      have hx10 : x1 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx1 h).2
      have hx30 : x3 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx3 h).2
      have hy20 : y2 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy2 h).2
      have hy40 : y4 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy4 h).2
      subst hx10; subst hx30; subst hy20; subst hy40
      exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))
    · -- true, false
      have hx20 : x2 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx2 h).2
      have hx40 : x4 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx4 h).2
      have hy10 : y1 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy1 h).2
      have hy30 : y3 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy3 h).2
      subst hx20; subst hx40; subst hy10; subst hy30
      exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))
    · -- true, true
      have hx20 : x2 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx2 h).2
      have hx40 : x4 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx4 h).2
      have hy20 : y2 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy2 h).2
      have hy40 : y4 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy4 h).2
      subst hx20; subst hx40; subst hy20; subst hy40
      exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))
  bracket_jacobi := fun d₁ d₂ d₃ p₁ p₂ p₃ x y z hx hy _ => by
    rcases x with ⟨x1, x2, x3, x4, x5⟩
    rcases y with ⟨y1, y2, y3, y4, y5⟩
    rcases z with ⟨z1, z2, z3, z4, z5⟩
    rcases hx with ⟨hx1, hx2, hx3, hx4, hx5⟩
    rcases hy with ⟨hy1, hy2, hy3, hy4, hy5⟩
    cases p₁ <;> cases p₂ <;> simp only [signSmul, nsBracket, vec5Mod, Bool.and_false, Bool.and_true, ↓reduceIte]
    · have hx10 : x1 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx1 h).2
      have hx30 : x3 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx3 h).2
      have hy10 : y1 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy1 h).2
      have hy30 : y3 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy3 h).2
      subst hx10; subst hx30; subst hy10; subst hy30
      exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))
    · have hx10 : x1 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx1 h).2
      have hx30 : x3 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx3 h).2
      have hy20 : y2 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy2 h).2
      have hy40 : y4 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy4 h).2
      subst hx10; subst hx30; subst hy20; subst hy40
      exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))
    · have hx20 : x2 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx2 h).2
      have hx40 : x4 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx4 h).2
      have hy10 : y1 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy1 h).2
      have hy30 : y3 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy3 h).2
      subst hx20; subst hx40; subst hy10; subst hy30
      exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))
    · have hx20 : x2 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx2 h).2
      have hx40 : x4 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx4 h).2
      have hy20 : y2 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy2 h).2
      have hy40 : y4 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy4 h).2
      subst hx20; subst hx40; subst hy20; subst hy40
      exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))
  bracket_jacobi_deg := fun d₁ d₂ k₃ p₁ p₂ x y z hx hy _ => by
    rcases x with ⟨x1, x2, x3, x4, x5⟩
    rcases y with ⟨y1, y2, y3, y4, y5⟩
    rcases z with ⟨z1, z2, z3, z4, z5⟩
    rcases hx with ⟨hx1, hx2, hx3, hx4, hx5⟩
    rcases hy with ⟨hy1, hy2, hy3, hy4, hy5⟩
    cases p₁ <;> cases p₂ <;> simp only [signSmul, nsBracket, vec5Mod, Bool.and_false, Bool.and_true, ↓reduceIte]
    · have hx10 : x1 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx1 h).2
      have hx30 : x3 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx3 h).2
      have hy10 : y1 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy1 h).2
      have hy30 : y3 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy3 h).2
      subst hx10; subst hx30; subst hy10; subst hy30
      exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))
    · have hx10 : x1 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx1 h).2
      have hx30 : x3 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx3 h).2
      have hy20 : y2 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy2 h).2
      have hy40 : y4 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy4 h).2
      subst hx10; subst hx30; subst hy20; subst hy40
      exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))
    · have hx20 : x2 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx2 h).2
      have hx40 : x4 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx4 h).2
      have hy10 : y1 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy1 h).2
      have hy30 : y3 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy3 h).2
      subst hx20; subst hx40; subst hy10; subst hy30
      exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))
    · have hx20 : x2 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx2 h).2
      have hx40 : x4 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hx4 h).2
      have hy20 : y2 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy2 h).2
      have hy40 : y4 = 0 := by apply Classical.byContradiction; intro h; exact Bool.noConfusion (hy4 h).2
      subst hx20; subst hx40; subst hy20; subst hy40
      exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))))

def nsE1 : HomInput nsAlg := ⟨1, Nat.le_refl 1, true, (1, 0, 0, 0, 0), by simp [nsAlg, nsIsHom]⟩
def nsE2 : HomInput nsAlg := ⟨2, by omega, false, (0, 1, 0, 0, 0), by simp [nsAlg, nsIsHom]⟩
def nsE3 : HomInput nsAlg := ⟨3, by omega, true, (0, 0, 1, 0, 0), by simp [nsAlg, nsIsHom]⟩
def nsE4 : HomInput nsAlg := ⟨4, by omega, false, (0, 0, 0, 1, 0), by simp [nsAlg, nsIsHom]⟩
def nsE5 : HomInput nsAlg := ⟨5, by omega, true, (0, 0, 0, 0, 1), by simp [nsAlg, nsIsHom]⟩

def nsPsi (xs : Fin 1 → HomInput nsAlg) : Vec5 :=
  (0, 0, 0, (xs ⟨0, Nat.zero_lt_succ 0⟩).val.2.2.1, 0)

def nsEta (_ : Fin 0 → HomInput nsAlg) : Vec5 :=
  (0, 1, 0, 0, 0)

lemma part3_witness :
    ∃ (R : CommRingData) (L : PosGradedLieSuperAlg R)
      (e₁ e₂ e₃ e₄ e₅ : HomInput L),
      e₁.deg = 1 ∧ e₁.par = true ∧
      e₂.deg = 2 ∧ e₂.par = false ∧
      e₃.deg = 3 ∧ e₃.par = true ∧
      e₄.deg = 4 ∧ e₄.par = false ∧
      e₅.deg = 5 ∧ e₅.par = true ∧
      e₅.val ≠ L.mod.zero ∧
      L.bracket e₁.val e₁.val = L.mod.add e₂.val e₂.val ∧
      L.bracket e₁.val e₃.val = L.mod.add e₄.val e₄.val ∧
      L.bracket e₂.val e₃.val = L.mod.neg (L.mod.add e₅.val e₅.val) ∧
      L.bracket e₄.val e₁.val = e₅.val ∧
      (∃ (ψ : (Fin 1 → HomInput L) → L.mod.Carrier),
        IsAdjCochain L 1 1 ψ ∧ InFilt L 3 ψ ∧ InFilt L 4 (dCERaw L ψ) ∧
        dAdjDegRaw L 1 ψ (finCons e₁ (fun _ => e₃)) = L.mod.neg e₅.val ∧
        L.mod.neg e₅.val ≠ L.mod.zero ∧
        (∀ h : (Fin 1 → HomInput L) → L.mod.Carrier,
          IsAdjCochain L 1 1 h → InFilt L 4 h →
          dCERaw L h (finCons e₁ (fun _ => e₃)) ≠ dCERaw L ψ (finCons e₁ (fun _ => e₃)))) ∧
      (∃ (η : (Fin 0 → HomInput L) → L.mod.Carrier),
        IsAdjCochain L 2 0 η ∧ InFilt L 0 η ∧ InFilt L 3 (dCERaw L η) ∧
        dAdjDegRaw L 3 η (fun _ => e₃) = L.mod.add e₅.val e₅.val ∧
        L.mod.add e₅.val e₅.val ≠ L.mod.zero) := by
  refine ⟨intRing, nsAlg, nsE1, nsE2, nsE3, nsE4, nsE5,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by show ((0, 0, 0, 0, 1) : Vec5) ≠ (0, 0, 0, 0, 0); decide, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · -- witness ψ = nsPsi
    refine ⟨nsPsi, ?_, ?_, ?_, rfl, by show ((0, 0, 0, 0, -1) : Vec5) ≠ (0, 0, 0, 0, 0); decide, ?_⟩
    · -- IsAdjCochain nsAlg 1 1 nsPsi
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro xs i x y hd hp
        have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
        subst hi; simp [nsPsi, finUpdate, homAdd, nsAlg, vec5Mod]
      · intro xs i (r : Int) x
        have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
        subst hi
        simp [nsPsi, finUpdate, homSmul, nsAlg, vec5Mod, Int.mul_zero]
      · intro _ _ hi; omega
      · intro xs
        refine ⟨by simp [nsPsi], by simp [nsPsi], by simp [nsPsi], ?_, by simp [nsPsi]⟩
        intro h
        have h3 := (xs ⟨0, Nat.zero_lt_succ 0⟩).is_hom.2.2.1 h
        have htd : totalDeg xs = (xs ⟨0, Nat.zero_lt_succ 0⟩).deg := by simp [totalDeg, natFinSum]
        rw [htd, h3.1]; rfl
    · -- InFilt nsAlg 3 nsPsi
      intro xs hlt
      have htd : totalDeg xs = (xs ⟨0, Nat.zero_lt_succ 0⟩).deg := by simp [totalDeg, natFinSum]
      have h30 : (xs ⟨0, Nat.zero_lt_succ 0⟩).val.2.2.1 = 0 := by
        apply Classical.byContradiction; intro hne
        have := (xs ⟨0, Nat.zero_lt_succ 0⟩).is_hom.2.2.1 hne
        omega
      have h30' : (xs 0).val.2.2.1 = 0 := h30
      simp [nsPsi, h30', nsAlg]
    · -- InFilt nsAlg 4 (dCERaw nsAlg nsPsi)
      intro xs hlt
      have htd : totalDeg xs = (xs ⟨0, Nat.zero_lt_succ 1⟩).deg + (xs ⟨1, Nat.lt_succ_self 1⟩).deg := by
        simp [totalDeg, natFinSum]
      have hd0 : (xs ⟨0, Nat.zero_lt_succ 1⟩).deg < 3 := by
        have := (xs ⟨1, Nat.lt_succ_self 1⟩).deg_pos; omega
      have hd1 : (xs ⟨1, Nat.lt_succ_self 1⟩).deg < 3 := by
        have := (xs ⟨0, Nat.zero_lt_succ 1⟩).deg_pos; omega
      have hx0 : (xs ⟨0, Nat.zero_lt_succ 1⟩).val.2.2.1 = 0 := by
        apply Classical.byContradiction; intro hne; have := (xs ⟨0, Nat.zero_lt_succ 1⟩).is_hom.2.2.1 hne; omega
      have hx1 : (xs ⟨1, Nat.lt_succ_self 1⟩).val.2.2.1 = 0 := by
        apply Classical.byContradiction; intro hne; have := (xs ⟨1, Nat.lt_succ_self 1⟩).is_hom.2.2.1 hne; omega
      have hx0' : (xs 0).val.2.2.1 = 0 := hx0
      have hx1' : (xs 1).val.2.2.1 = 0 := hx1
      simp only [dCERaw, dTrivRaw, dAdjRaw, modFinSum, finRemove, finSkip, finCons, homBracket, nsPsi, nsAlg, nsBracket]
      simp [hx0', hx1', signSmul, Int.mul_zero]
    · -- non-coboundary
      intro h hadj hfilt heq
      have hpsi : dCERaw nsAlg nsPsi (finCons nsE1 (fun _ => nsE3)) = (0, 0, 0, 0, -1) := rfl
      rw [hpsi] at heq
      -- Compute dCERaw nsAlg h (finCons nsE1 (fun _ => nsE3))
      have he1_0 : h (fun _ => nsE1) = nsAlg.mod.zero :=
        hfilt (fun _ => nsE1) (by decide)
      have he3_0 : h (fun _ => nsE3) = nsAlg.mod.zero :=
        hfilt (fun _ => nsE3) (by decide)
      have hrem0 : finRemove ⟨0, Nat.zero_lt_succ 1⟩ (finCons nsE1 (fun _ : Fin 1 => nsE3)) = (fun _ => nsE3) := by
        funext ⟨k, hk⟩
        have hk0 : k = 0 := by omega
        subst hk0
        rfl
      have hrem1 : finRemove ⟨1, Nat.lt_succ_self 1⟩ (finCons nsE1 (fun _ : Fin 1 => nsE3)) = (fun _ => nsE1) := by
        funext ⟨k, hk⟩
        have hk0 : k = 0 := by omega
        subst hk0
        rfl
      have hcons_br :
          finCons (homBracket nsAlg nsE1 nsE3)
            (finRemove ⟨0, Nat.zero_lt_succ 0⟩ (finRemove ⟨0, Nat.zero_lt_succ 1⟩ (finCons nsE1 (fun _ : Fin 1 => nsE3)))) =
          finUpdate (fun _ : Fin 1 => nsE4) ⟨0, Nat.zero_lt_succ 0⟩ (homAdd nsAlg nsE4 nsE4 rfl rfl) := by
        funext ⟨k, hk⟩
        have hk0 : k = 0 := by omega
        subst hk0
        rfl
      have h_upd : finUpdate (fun _ : Fin 1 => nsE4) ⟨0, Nat.zero_lt_succ 0⟩ nsE4 = (fun _ : Fin 1 => nsE4) := by
        funext ⟨k, hk⟩
        have hk0 : k = 0 := by omega
        subst hk0
        rfl
      have hadd4 :
          h (finUpdate (fun _ : Fin 1 => nsE4) ⟨0, Nat.zero_lt_succ 0⟩ (homAdd nsAlg nsE4 nsE4 rfl rfl)) =
          nsAlg.mod.add (h (fun _ : Fin 1 => nsE4)) (h (fun _ : Fin 1 => nsE4)) := by
        have htmp := hadj.1.1 (fun _ : Fin 1 => nsE4) ⟨0, Nat.zero_lt_succ 0⟩ nsE4 nsE4 rfl rfl
        rw [h_upd] at htmp
        exact htmp
      have htriv_def :
          dTrivRaw nsAlg nsAlg.mod h (finCons nsE1 (fun _ => nsE3)) =
          nsAlg.mod.neg
            (nsAlg.mod.add
              (nsAlg.mod.add
                (h (finCons (homBracket nsAlg nsE1 nsE3)
                  (finRemove ⟨0, Nat.zero_lt_succ 0⟩ (finRemove ⟨0, Nat.zero_lt_succ 1⟩ (finCons nsE1 (fun _ => nsE3))))))
                nsAlg.mod.zero)
              (nsAlg.mod.add (nsAlg.mod.add nsAlg.mod.zero nsAlg.mod.zero) nsAlg.mod.zero)) := rfl
      have htriv :
          dTrivRaw nsAlg nsAlg.mod h (finCons nsE1 (fun _ => nsE3)) =
          nsAlg.mod.neg (nsAlg.mod.add (h (fun _ => nsE4)) (h (fun _ => nsE4))) := by
        simp only [htriv_def, mod_add_zero, hcons_br, hadd4]
      have hadj_val : dAdjRaw nsAlg h (finCons nsE1 (fun _ => nsE3)) = nsAlg.mod.zero := by
        dsimp only [dAdjRaw, modFinSum, Fin.succ]
        have hrem1' : finRemove ⟨0 + 1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (finCons nsE1 (fun _ : Fin 1 => nsE3)) = (fun _ => nsE1) := hrem1
        rw [hrem0, hrem1', he3_0, he1_0]
        simp only [bracket_zero_right, signSmul_zero, mod_add_zero]
      have hval_h : dCERaw nsAlg h (finCons nsE1 (fun _ => nsE3)) =
          nsAlg.mod.neg (nsAlg.mod.add (h (fun _ => nsE4)) (h (fun _ => nsE4))) := by
        show nsAlg.mod.add (dTrivRaw nsAlg nsAlg.mod h (finCons nsE1 (fun _ => nsE3)))
          (dAdjRaw nsAlg h (finCons nsE1 (fun _ => nsE3))) = _
        rw [htriv, hadj_val, mod_add_zero]
      rw [hval_h] at heq
      have h5 := congrArg (fun v : Vec5 => v.2.2.2.2) heq
      simp only [nsAlg, vec5Mod] at h5
      omega
  · -- witness η = nsEta
    refine ⟨nsEta, ?_, ?_, ?_, rfl, by show ((0, 0, 0, 0, 2) : Vec5) ≠ (0, 0, 0, 0, 0); decide⟩
    · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro _ i; exact Fin.elim0 i
      · intro _ i; exact Fin.elim0 i
      · intro _ _ hi; omega
      · intro _; simp [nsEta, nsAlg, nsIsDeg, totalDeg, natFinSum]
    · intro xs hlt; omega
    · intro xs hlt
      have htd : totalDeg xs = (xs ⟨0, Nat.zero_lt_succ 0⟩).deg := by simp [totalDeg, natFinSum]
      have hx3 : (xs ⟨0, Nat.zero_lt_succ 0⟩).val.2.2.1 = 0 := by
        apply Classical.byContradiction; intro hne; have := (xs ⟨0, Nat.zero_lt_succ 0⟩).is_hom.2.2.1 hne; omega
      have hx3' : (xs 0).val.2.2.1 = 0 := hx3
      simp only [dCERaw, dTrivRaw, dAdjRaw, modFinSum, pullSignBool, prefixPar, boolFinXor, nsEta, nsAlg, nsBracket, signSmul]
      simp [hx3']

end NSWitness

end OMA.P_mo_315164

theorem OMA.solution : type_of% @OMA.S_mo_315164.main := by
  refine ⟨?_, ?_, OMA.P_mo_315164.part3_witness⟩
  · intro R L m p n
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f hf
      exact ⟨OMA.P_mo_315164.dTrivRaw_isScalarCochain hf,
             OMA.P_mo_315164.dTrivRaw_sq_zero hf.1⟩
    · intro f hf
      exact ⟨OMA.P_mo_315164.dTrivRaw_isAdjCochain hf,
             OMA.P_mo_315164.dAdjRaw_isAdjCochain hf,
             OMA.P_mo_315164.dCERaw_isAdjCochain hf,
             OMA.P_mo_315164.dTrivRaw_sq_zero hf.1,
             OMA.P_mo_315164.dCERaw_sq_zero hf⟩
    · intro f hfilt
      exact ⟨OMA.P_mo_315164.dTrivRaw_inFilt hfilt,
             OMA.P_mo_315164.dAdjRaw_inFilt hfilt,
             OMA.P_mo_315164.dCERaw_inFilt hfilt⟩
    · intro r fc
      exact OMA.P_mo_315164.e1_iso_exists fc
  · intro R L m p n f hf hfilt
    exact OMA.P_mo_315164.part2_all f hf hfilt
