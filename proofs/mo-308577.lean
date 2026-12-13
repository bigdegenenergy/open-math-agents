import OMAStatements.S_mo_308577
import Mathlib.Tactic

open OMA.S_mo_308577

namespace OMA.P_mo_308577

/-! ### Ordered field bridge -/

structure OFBridge {k : Type} (F : OrderedField k) [Field k] [LinearOrder k] : Prop where
  zero_eq : F.zero = 0
  one_eq : F.one = 1
  add_eq : ∀ a b : k, F.add a b = a + b
  neg_eq : ∀ a : k, F.neg a = -a
  mul_eq : ∀ a b : k, F.mul a b = a * b
  inv_eq : ∀ a : k, a ≠ 0 → F.inv a = a⁻¹
  le_eq : ∀ a b : k, F.le a b ↔ a ≤ b
  lt_eq : ∀ a b : k, F.lt a b ↔ a < b

lemma with_ordered_field {k : Type} (F : OrderedField k) (P : Prop)
    (h : ∀ [Field k] [LinearOrder k] [IsStrictOrderedRing k], OFBridge F → P) : P := by
  have hadd_zero : ∀ a : k, F.add a F.zero = a :=
    fun a => (F.add_comm a F.zero).trans (F.zero_add a)
  have hmul_one : ∀ a : k, F.mul a F.one = a :=
    fun a => (F.mul_comm a F.one).trans (F.one_mul a)
  have hright_distrib : ∀ a b c : k, F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
    intro a b c
    rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
  have hadd_cancel : ∀ a b : k, F.add a b = a → b = F.zero := by
    intro a b hab
    have h1 := congrArg (fun t => F.add (F.neg a) t) hab
    rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h1
    exact h1
  have hzero_mul : ∀ a : k, F.mul F.zero a = F.zero := by
    intro a
    apply hadd_cancel (F.mul F.zero a)
    rw [← hright_distrib, F.zero_add]
  have hmul_zero : ∀ a : k, F.mul a F.zero = F.zero :=
    fun a => (F.mul_comm a F.zero).trans (hzero_mul a)
  letI : Zero k := ⟨F.zero⟩
  letI : One k := ⟨F.one⟩
  letI : Add k := ⟨F.add⟩
  letI : Neg k := ⟨F.neg⟩
  letI : Mul k := ⟨F.mul⟩
  letI : Inv k := ⟨fun a => by classical exact if a = F.zero then F.zero else F.inv a⟩
  letI : Field k :=
    { add_assoc := F.add_assoc
      zero_add := F.zero_add
      add_zero := hadd_zero
      nsmul := nsmulRec
      add_comm := F.add_comm
      neg_add_cancel := F.add_left_neg
      zsmul := zsmulRec
      mul_assoc := F.mul_assoc
      one_mul := F.one_mul
      mul_one := hmul_one
      left_distrib := F.left_distrib
      right_distrib := hright_distrib
      zero_mul := hzero_mul
      mul_zero := hmul_zero
      mul_comm := F.mul_comm
      npow := npowRec
      exists_pair_ne := ⟨F.zero, F.one, F.zero_ne_one⟩
      mul_inv_cancel := fun a ha => by
        change F.mul a (by classical exact if a = F.zero then F.zero else F.inv a) = F.one
        have ha' : a ≠ F.zero := ha
        split_ifs with heq
        · exact False.elim (ha' heq)
        · exact F.mul_inv_cancel a ha'
      inv_zero := by
        change (by classical exact if F.zero = F.zero then F.zero else F.inv F.zero) = F.zero
        split_ifs with heq
        · rfl
        · exact False.elim (heq rfl)
      nnqsmul := _
      nnqsmul_def := fun _ _ => rfl
      qsmul := _
      qsmul_def := fun _ _ => rfl }
  letI : LinearOrder k :=
    { le := F.le
      lt := F.lt
      le_refl := F.le_refl
      le_trans := F.le_trans
      le_antisymm := F.le_antisymm
      le_total := F.le_total
      lt_iff_le_not_ge := F.lt_iff_le_not_le
      toDecidableLE := Classical.decRel _
      toDecidableEq := Classical.decEq _
      toDecidableLT := Classical.decRel _ }
  letI : IsOrderedAddMonoid k :=
    { add_le_add_left := fun a b hab c => by
        change F.le (F.add a c) (F.add b c)
        rw [F.add_comm a c, F.add_comm b c]
        exact F.add_le_add_left a b c hab }
  letI : ZeroLEOneClass k := ⟨(F.lt_iff_le_not_le F.zero F.one).1 F.zero_lt_one |>.1⟩
  letI : IsStrictOrderedRing k := IsStrictOrderedRing.of_mul_pos (fun _ _ ha hb => F.mul_pos _ _ ha hb)
  have B : OFBridge F :=
    { zero_eq := rfl
      one_eq := rfl
      add_eq := fun _ _ => rfl
      neg_eq := fun _ => rfl
      mul_eq := fun _ _ => rfl
      inv_eq := fun a ha => by
        change F.inv a = (by classical exact if a = F.zero then F.zero else F.inv a)
        have ha' : a ≠ F.zero := ha
        split_ifs with heq
        · exact False.elim (ha' heq)
        · rfl
      le_eq := fun _ _ => Iff.rfl
      lt_eq := fun _ _ => Iff.rfl }
  exact h B

/-! ### Finite sums, vectors, and semi-Riemannian inner product -/

def basisVec {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    (F : OrderedField k) (B : OFBridge F) (n : Nat) (i : Fin n) : Fin n → k :=
  fun j => if j = i then 1 else 0

lemma finSum_zero {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) :
    ∀ {n : Nat}, (finSum F (fun _ : Fin n => (0 : k)) : k) = 0
  | 0 => B.zero_eq
  | n + 1 => by
    unfold finSum
    rw [B.add_eq, finSum_zero F B (n := n), add_zero]

lemma finSum_add {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) :
    ∀ {n : Nat} (f g : Fin n → k),
      (finSum F (fun i => f i + g i) : k) = finSum F f + finSum F g
  | 0, _, _ => by unfold finSum; rw [B.zero_eq, add_zero]
  | n + 1, f, g => by
    unfold finSum
    simp only [B.add_eq]
    rw [finSum_add F B (n := n)]
    ring

lemma finSum_smul {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) :
    ∀ {n : Nat} (c : k) (f : Fin n → k),
      (finSum F (fun i => c * f i) : k) = c * finSum F f
  | 0, c, _ => by unfold finSum; rw [B.zero_eq, mul_zero]
  | n + 1, c, f => by
    unfold finSum
    simp only [B.add_eq]
    rw [finSum_smul F B (n := n)]
    ring

lemma finSum_single {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) :
    ∀ {n : Nat} (f : Fin n → k) (a : Fin n),
      (∀ i, i ≠ a → f i = 0) → (finSum F f : k) = f a
  | 0, _, a, _ => Fin.elim0 a
  | n + 1, f, a, h => by
    unfold finSum
    rw [B.add_eq]
    by_cases ha : a.val = n
    · have ha' : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext ha
      subst ha'
      have hsub : (finSum F (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) : k) = 0 := by
        have h0 : (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = fun _ => 0 := by
          ext i
          apply h
          intro heq
          have : i.val = n := congrArg Fin.val heq
          omega
        rw [h0, finSum_zero F B]
      rw [hsub, zero_add]
    · have hlt : a.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt) ha
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = 0 := by
        apply h
        intro heq
        have : n = a.val := congrArg Fin.val heq
        exact ha this.symm
      let a' : Fin n := ⟨a.val, hlt⟩
      have hsub : (finSum F (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) : k) = f a := by
        have := finSum_single F B (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) a' (by
          intro i hi
          apply h
          intro heq
          apply hi
          exact Fin.ext (congrArg (Fin.val : Fin (n + 1) → Nat) heq))
        simpa [a'] using this
      rw [hsub, hlast, add_zero]

lemma finSum_fin3 {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (f : Fin 3 → k) :
    (finSum F f : k) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  unfold finSum; rw [B.add_eq]
  unfold finSum; rw [B.add_eq]
  unfold finSum; rw [B.add_eq]
  unfold finSum; rw [B.zero_eq]
  ring

lemma semiInner_symm {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat) (x y : Fin (p + q) → k) :
    (semiInner F p q x y : k) = semiInner F p q y x := by
  unfold semiInner
  congr 1
  ext i
  simp only [B.mul_eq]
  ring

lemma semiInner_add_left {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat)
    (x₁ x₂ y : Fin (p + q) → k) :
    (semiInner F p q (vecAdd F x₁ x₂) y : k) =
      semiInner F p q x₁ y + semiInner F p q x₂ y := by
  unfold semiInner vecAdd
  have hfun : (fun i : Fin (p + q) => F.mul (sigSign F p q i) (F.mul (F.add (x₁ i) (x₂ i)) (y i))) =
      (fun i => (sigSign F p q i : k) * (x₁ i * y i) + (sigSign F p q i : k) * (x₂ i * y i)) := by
    ext i
    simp only [B.mul_eq, B.add_eq]
    ring
  rw [hfun]
  simp only [B.mul_eq]
  exact finSum_add F B _ _

lemma semiInner_add_right {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat)
    (x y₁ y₂ : Fin (p + q) → k) :
    (semiInner F p q x (vecAdd F y₁ y₂) : k) =
      semiInner F p q x y₁ + semiInner F p q x y₂ := by
  rw [semiInner_symm F B, semiInner_add_left F B, semiInner_symm F B p q y₁ x, semiInner_symm F B p q y₂ x]

lemma semiInner_smul_left {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat)
    (c : k) (x y : Fin (p + q) → k) :
    (semiInner F p q (vecSmul F c x) y : k) = c * semiInner F p q x y := by
  unfold semiInner vecSmul
  have hfun : (fun i : Fin (p + q) => F.mul (sigSign F p q i) (F.mul (F.mul c (x i)) (y i))) =
      (fun i => c * ((sigSign F p q i : k) * (x i * y i))) := by
    ext i
    simp only [B.mul_eq]
    ring
  rw [hfun]
  simp only [B.mul_eq]
  exact finSum_smul F B c _

lemma semiInner_smul_right {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat)
    (c : k) (x y : Fin (p + q) → k) :
    (semiInner F p q x (vecSmul F c y) : k) = c * semiInner F p q x y := by
  rw [semiInner_symm F B, semiInner_smul_left F B, semiInner_symm F B]

lemma semiInner_basis_right {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat)
    (x : Fin (p + q) → k) (a : Fin (p + q)) :
    (semiInner F p q x (basisVec F B (p + q) a) : k) = sigSign F p q a * x a := by
  unfold semiInner
  rw [finSum_single F B _ a]
  · simp [B.mul_eq, basisVec, mul_comm]
  · intro i hi
    simp [B.mul_eq, basisVec, hi]

lemma semiInner_basis_left {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat)
    (a : Fin (p + q)) (y : Fin (p + q) → k) :
    (semiInner F p q (basisVec F B (p + q) a) y : k) = sigSign F p q a * y a := by
  rw [semiInner_symm F B, semiInner_basis_right F B]

lemma semiInner_basis_basis {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat) (a b : Fin (p + q)) :
    (semiInner F p q (basisVec F B (p + q) a) (basisVec F B (p + q) b) : k) =
      if a = b then sigSign F p q a else 0 := by
  rw [semiInner_basis_right F B]
  by_cases h : a = b
  · subst h; simp [basisVec]
  · simp [basisVec, h, Ne.symm h]

lemma sigSign_sq {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat) (i : Fin (p + q)) :
    (sigSign F p q i : k) * sigSign F p q i = 1 := by
  unfold sigSign
  split_ifs <;> simp [B.one_eq, B.neg_eq]

lemma sigSign_ne_zero {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat) (i : Fin (p + q)) :
    (sigSign F p q i : k) ≠ 0 := by
  intro h
  have hsq := sigSign_sq F B p q i
  rw [h, zero_mul] at hsq
  exact zero_ne_one hsq

lemma sigSign_eq_one_or_neg_one {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat) (i : Fin (p + q)) :
    (sigSign F p q i : k) = 1 ∨ (sigSign F p q i : k) = -1 := by
  unfold sigSign
  split_ifs <;> simp [B.one_eq, B.neg_eq]

lemma sigSign_add_eq_zero_of_ne {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat)
    {a b : Fin (p + q)} (h : (sigSign F p q a : k) ≠ sigSign F p q b) :
    (sigSign F p q a : k) + sigSign F p q b = 0 := by
  rcases sigSign_eq_one_or_neg_one F B p q a with ha | ha <;>
  rcases sigSign_eq_one_or_neg_one F B p q b with hb | hb <;>
  simp_all

lemma gramDet_symm {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat) (x y : Fin (p + q) → k) :
    (gramDet F p q x y : k) = gramDet F p q y x := by
  unfold gramDet
  simp only [B.add_eq, B.neg_eq, B.mul_eq]
  rw [semiInner_symm F B p q x y]
  ring

lemma gramDet_ortho {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat) {x y : Fin (p + q) → k}
    (h : (semiInner F p q x y : k) = 0) :
    (gramDet F p q x y : k) = semiInner F p q x x * semiInner F p q y y := by
  unfold gramDet
  simp only [B.add_eq, B.neg_eq, B.mul_eq, h]
  ring

lemma gramDet_add_smul_left {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat)
    (x y : Fin (p + q) → k) (c : k) :
    (gramDet F p q (vecAdd F x (vecSmul F c y)) y : k) = gramDet F p q x y := by
  unfold gramDet
  simp only [B.add_eq, B.neg_eq, B.mul_eq]
  simp only [semiInner_add_left F B, semiInner_add_right F B,
    semiInner_smul_left F B, semiInner_smul_right F B]
  rw [semiInner_symm F B p q y x]
  ring

/-! ### Algebraic curvature tensor identities -/

lemma R_add_right₂ {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) {n : Nat} (T : AlgCurvTensor F n)
    (x y₁ y₂ z w : Fin n → k) :
    (T.R x (vecAdd F y₁ y₂) z w : k) = T.R x y₁ z w + T.R x y₂ z w := by
  rw [T.skew_left, T.add_left, T.skew_left x y₁, T.skew_left x y₂]
  simp only [B.add_eq, B.neg_eq]
  ring

lemma R_smul_right₂ {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) {n : Nat} (T : AlgCurvTensor F n)
    (c : k) (x y z w : Fin n → k) :
    (T.R x (vecSmul F c y) z w : k) = c * T.R x y z w := by
  rw [T.skew_left, T.smul_left, T.skew_left x y]
  simp only [B.mul_eq, B.neg_eq]
  ring

lemma R_add_left₃ {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) {n : Nat} (T : AlgCurvTensor F n)
    (x y z₁ z₂ w : Fin n → k) :
    (T.R x y (vecAdd F z₁ z₂) w : k) = T.R x y z₁ w + T.R x y z₂ w := by
  rw [T.pair_symm, T.add_left, B.add_eq, T.pair_symm x y z₁ w, T.pair_symm x y z₂ w]

lemma R_smul_left₃ {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) {n : Nat} (T : AlgCurvTensor F n)
    (c : k) (x y z w : Fin n → k) :
    (T.R x y (vecSmul F c z) w : k) = c * T.R x y z w := by
  rw [T.pair_symm, T.smul_left, B.mul_eq, T.pair_symm x y z w]

lemma R_add_right₄ {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) {n : Nat} (T : AlgCurvTensor F n)
    (x y z w₁ w₂ : Fin n → k) :
    (T.R x y z (vecAdd F w₁ w₂) : k) = T.R x y z w₁ + T.R x y z w₂ := by
  rw [T.pair_symm, R_add_right₂ F B, T.pair_symm x y z w₁, T.pair_symm x y z w₂]

lemma R_smul_right₄ {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) {n : Nat} (T : AlgCurvTensor F n)
    (c : k) (x y z w : Fin n → k) :
    (T.R x y z (vecSmul F c w) : k) = c * T.R x y z w := by
  rw [T.pair_symm, R_smul_right₂ F B, T.pair_symm x y z w]

lemma R_skew_right {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) {n : Nat} (T : AlgCurvTensor F n)
    (x y z w : Fin n → k) :
    (T.R x y z w : k) = - T.R x y w z := by
  rw [T.pair_symm, T.skew_left, B.neg_eq, T.pair_symm w z x y]

lemma R_self_left {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) {n : Nat} (T : AlgCurvTensor F n)
    (x z w : Fin n → k) : (T.R x x z w : k) = 0 := by
  have h : (T.R x x z w : k) = - T.R x x z w := (T.skew_left x x z w).trans (B.neg_eq _)
  linarith

lemma R_self_right {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) {n : Nat} (T : AlgCurvTensor F n)
    (x y z : Fin n → k) : (T.R x y z z : k) = 0 := by
  rw [T.pair_symm]
  exact R_self_left F B T z x y

lemma R_add_smul_left {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) {n : Nat} (T : AlgCurvTensor F n)
    (x y : Fin n → k) (c : k) :
    (T.R (vecAdd F x (vecSmul F c y)) y (vecAdd F x (vecSmul F c y)) y : k) = T.R x y x y := by
  rw [T.add_left, T.smul_left]
  simp only [B.add_eq, B.mul_eq]
  rw [R_self_left F B, mul_zero, add_zero, R_add_left₃ F B, R_smul_left₃ F B, R_self_right F B, mul_zero, add_zero]

lemma R_quad_t {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) {n : Nat} (T : AlgCurvTensor F n)
    (u v y : Fin n → k) (t : k) :
    (T.R (vecAdd F u (vecSmul F t v)) y (vecAdd F u (vecSmul F t v)) y : k) =
      T.R u y u y + 2 * t * T.R u y v y + t ^ 2 * T.R v y v y := by
  rw [T.add_left, T.smul_left]
  simp only [B.add_eq, B.mul_eq]
  rw [R_add_left₃ F B, R_smul_left₃ F B, R_add_left₃ F B, R_smul_left₃ F B]
  have hp : (T.R v y u y : k) = T.R u y v y := T.pair_symm v y u y
  rw [hp]
  ring

lemma R_quad_s_right {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) {n : Nat} (T : AlgCurvTensor F n)
    (u v w : Fin n → k) (s : k) :
    (T.R u (vecAdd F v (vecSmul F s w)) u (vecAdd F v (vecSmul F s w)) : k) =
      T.R u v u v + 2 * s * T.R u v u w + s ^ 2 * T.R u w u w := by
  rw [T.skew_left, T.skew_left u v u _, T.skew_left u w u _]
  rw [R_skew_right F B T _ u u _, R_skew_right F B T v u u v, R_skew_right F B T w u u w]
  have h1 : (T.R (vecAdd F v (vecSmul F s w)) u (vecAdd F v (vecSmul F s w)) u : k) =
      T.R v u v u + 2 * s * T.R v u w u + s ^ 2 * T.R w u w u := R_quad_t F B T v w u s
  have hp : (T.R v u w u : k) = T.R u v u w := by
    rw [T.skew_left v u, R_skew_right F B T u v w u]
    simp only [B.neg_eq]
    ring
  simp only [B.neg_eq]
  rw [h1, hp]
  ring

lemma R_pm_diff {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) {n : Nat} (T : AlgCurvTensor F n)
    (u v y : Fin n → k)
    (hp : (T.R (vecAdd F u (vecSmul F (1 : k) v)) y (vecAdd F u (vecSmul F (1 : k) v)) y : k) = 0)
    (hm : (T.R (vecAdd F u (vecSmul F (-1 : k) v)) y (vecAdd F u (vecSmul F (-1 : k) v)) y : k) = 0) :
    (T.R u y v y : k) = 0 ∧ (T.R u y u y : k) + T.R v y v y = 0 := by
  rw [R_quad_t F B] at hp hm
  constructor <;> linarith

lemma R_quad_cross {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) {n : Nat} (T : AlgCurvTensor F n)
    (u₁ v₁ u₂ v₂ : Fin n → k)
    (h11 : (T.R (vecAdd F u₁ (vecSmul F (1 : k) v₁)) (vecAdd F u₂ (vecSmul F (1 : k) v₂))
      (vecAdd F u₁ (vecSmul F (1 : k) v₁)) (vecAdd F u₂ (vecSmul F (1 : k) v₂)) : k) = 0)
    (h1m : (T.R (vecAdd F u₁ (vecSmul F (1 : k) v₁)) (vecAdd F u₂ (vecSmul F (-1 : k) v₂))
      (vecAdd F u₁ (vecSmul F (1 : k) v₁)) (vecAdd F u₂ (vecSmul F (-1 : k) v₂)) : k) = 0)
    (hm1 : (T.R (vecAdd F u₁ (vecSmul F (-1 : k) v₁)) (vecAdd F u₂ (vecSmul F (1 : k) v₂))
      (vecAdd F u₁ (vecSmul F (-1 : k) v₁)) (vecAdd F u₂ (vecSmul F (1 : k) v₂)) : k) = 0)
    (hmm : (T.R (vecAdd F u₁ (vecSmul F (-1 : k) v₁)) (vecAdd F u₂ (vecSmul F (-1 : k) v₂))
      (vecAdd F u₁ (vecSmul F (-1 : k) v₁)) (vecAdd F u₂ (vecSmul F (-1 : k) v₂)) : k) = 0) :
    ((T.R u₁ u₂ v₁ v₂ : k) + T.R u₁ v₂ v₁ u₂ = 0) ∧
    ((T.R u₁ u₂ v₁ u₂ : k) + T.R u₁ v₂ v₁ v₂ = 0) := by
  rw [R_quad_t F B] at h11 h1m hm1 hmm
  have hp : (T.R u₁ (vecAdd F u₂ (vecSmul F (1 : k) v₂)) v₁
      (vecAdd F u₂ (vecSmul F (1 : k) v₂)) : k) = 0 := by linarith
  have hm : (T.R u₁ (vecAdd F u₂ (vecSmul F (-1 : k) v₂)) v₁
      (vecAdd F u₂ (vecSmul F (-1 : k) v₂)) : k) = 0 := by linarith
  rw [R_add_right₂ F B, R_smul_right₂ F B, R_add_right₄ F B, R_smul_right₄ F B, R_add_right₄ F B, R_smul_right₄ F B] at hp hm
  constructor <;> linarith

lemma R_eq_zero_of_basis {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) {n : Nat} (T : AlgCurvTensor F n)
    (h : ∀ a b c d : Fin n,
      (T.R (basisVec F B n a) (basisVec F B n b) (basisVec F B n c) (basisVec F B n d) : k) = 0) :
    ∀ x y z w : Fin n → k, (T.R x y z w : k) = 0 := by
  have lin_zero : ∀ (f : (Fin n → k) → k),
      (∀ u v, f (vecAdd F u v) = f u + f v) →
      (∀ c u, f (vecSmul F c u) = c * f u) →
      (∀ i, f (basisVec F B n i) = 0) →
      ∀ x, f x = 0 := by
    intro f hadd hsmul hbasis x
    let trunc : Nat → Fin n → k := fun m i => if i.val < m then x i else 0
    have htrunc : ∀ m, m ≤ n → f (trunc m) = 0 := by
      intro m hm
      induction m with
      | zero =>
        have hz : trunc 0 = vecSmul F (0 : k) (fun _ => 0) := by
          ext i; simp [trunc, vecSmul, B.mul_eq]
        rw [hz, hsmul, zero_mul]
      | succ m ih =>
        have hlt : m < n := hm
        let im : Fin n := ⟨m, hlt⟩
        have hsplit : trunc (m + 1) =
            vecAdd F (trunc m) (vecSmul F (x im) (basisVec F B n im)) := by
          ext i
          simp only [trunc, vecAdd, vecSmul, basisVec, B.add_eq, B.mul_eq]
          by_cases hi : i.val < m
          · have hne : i ≠ im := fun heq => by have hv : i.val = m := congrArg Fin.val heq; omega
            have hi' : i.val < m + 1 := Nat.lt_succ_of_lt hi
            simp [hi, hi', hne]
          · by_cases heq : i.val = m
            · have hi' : i = im := Fin.ext heq
              have hlt' : i.val < m + 1 := by omega
              rw [if_pos hlt', if_neg hi]; simp [hi']
            · have hne : i ≠ im := fun h => heq (congrArg Fin.val h)
              have hlt' : ¬ i.val < m + 1 := by omega
              simp [hi, hlt', hne]
        rw [hsplit, hadd, hsmul, ih (Nat.le_of_lt hlt), hbasis im]
        ring
    have hfull : trunc n = x := by
      ext i; simp [trunc, i.isLt]
    rw [← hfull]
    exact htrunc n (le_refl n)
  have h3 : ∀ (a b c : Fin n) (w : Fin n → k),
      (T.R (basisVec F B n a) (basisVec F B n b) (basisVec F B n c) w : k) = 0 := by
    intro a b c w
    exact lin_zero (fun w' => T.R (basisVec F B n a) (basisVec F B n b) (basisVec F B n c) w')
      (fun u v => R_add_right₄ F B T _ _ _ u v)
      (fun r u => R_smul_right₄ F B T r _ _ _ u)
      (fun d => h a b c d) w
  have h2 : ∀ (a b : Fin n) (z w : Fin n → k),
      (T.R (basisVec F B n a) (basisVec F B n b) z w : k) = 0 := by
    intro a b z w
    exact lin_zero (fun z' => T.R (basisVec F B n a) (basisVec F B n b) z' w)
      (fun u v => R_add_left₃ F B T _ _ u v w)
      (fun r u => R_smul_left₃ F B T r _ _ u w)
      (fun c => h3 a b c w) z
  have h1 : ∀ (a : Fin n) (y z w : Fin n → k),
      (T.R (basisVec F B n a) y z w : k) = 0 := by
    intro a y z w
    exact lin_zero (fun y' => T.R (basisVec F B n a) y' z w)
      (fun u v => R_add_right₂ F B T _ u v z w)
      (fun r u => R_smul_right₂ F B T r _ u z w)
      (fun b => h2 a b z w) y
  intro x y z w
  exact lin_zero (fun x' => T.R x' y z w)
    (fun u v => by simpa [B.add_eq] using T.add_left u v y z w)
    (fun r u => by simpa [B.mul_eq] using T.smul_left r u y z w)
    (fun a => h1 a y z w) x

/-! ### Constant curvature, shift, and negation tensors -/

lemma const_val {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat) (c : k)
    (x y z w : Fin (p + q) → k) :
    (constCurvTensor F p q c x y z w : k) =
      c * ((semiInner F p q x z : k) * (semiInner F p q y w : k) -
           (semiInner F p q x w : k) * (semiInner F p q y z : k)) := by
  unfold constCurvTensor
  simp only [B.add_eq, B.neg_eq, B.mul_eq]
  ring

lemma const_add_left {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat) (c : k)
    (x₁ x₂ y z w : Fin (p + q) → k) :
    (constCurvTensor F p q c (vecAdd F x₁ x₂) y z w : k) =
      (constCurvTensor F p q c x₁ y z w : k) +
      (constCurvTensor F p q c x₂ y z w : k) := by
  rw [const_val F B, const_val F B, const_val F B, semiInner_add_left F B, semiInner_add_left F B]
  ring

lemma const_smul_left {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat) (c r : k)
    (x y z w : Fin (p + q) → k) :
    (constCurvTensor F p q c (vecSmul F r x) y z w : k) =
      r * (constCurvTensor F p q c x y z w : k) := by
  rw [const_val F B, const_val F B, semiInner_smul_left F B, semiInner_smul_left F B]
  ring

lemma const_skew_left {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat) (c : k)
    (x y z w : Fin (p + q) → k) :
    (constCurvTensor F p q c x y z w : k) =
      -(constCurvTensor F p q c y x z w : k) := by
  rw [const_val F B, const_val F B]
  ring

lemma const_pair_symm {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat) (c : k)
    (x y z w : Fin (p + q) → k) :
    (constCurvTensor F p q c x y z w : k) =
      (constCurvTensor F p q c z w x y : k) := by
  rw [const_val F B, const_val F B, semiInner_symm F B p q x z, semiInner_symm F B p q y w,
      semiInner_symm F B p q x w, semiInner_symm F B p q y z]
  ring

lemma const_bianchi {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat) (c : k)
    (x y z w : Fin (p + q) → k) :
    (constCurvTensor F p q c x y z w : k) +
      (constCurvTensor F p q c y z x w : k) +
      (constCurvTensor F p q c z x y w : k) = 0 := by
  rw [const_val F B, const_val F B, const_val F B,
      semiInner_symm F B p q y x, semiInner_symm F B p q z x, semiInner_symm F B p q z y]
  ring

def shiftR {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat)
    (T : AlgCurvTensor F (p + q)) (c : k)
    (x y z w : Fin (p + q) → k) : k :=
  (T.R x y z w : k) - (constCurvTensor F p q c x y z w : k)

def shiftTensor {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat)
    (T : AlgCurvTensor F (p + q)) (c : k) : AlgCurvTensor F (p + q) where
  R := shiftR F B p q T c
  add_left x₁ x₂ y z w := by
    rw [B.add_eq]
    dsimp [shiftR]
    rw [T.add_left, B.add_eq, const_add_left F B]
    ring
  smul_left r x y z w := by
    rw [B.mul_eq]
    dsimp [shiftR]
    rw [T.smul_left, B.mul_eq, const_smul_left F B]
    ring
  skew_left x y z w := by
    rw [B.neg_eq]
    dsimp [shiftR]
    rw [T.skew_left, B.neg_eq, const_skew_left F B]
    ring
  pair_symm x y z w := by
    dsimp [shiftR]
    rw [T.pair_symm, const_pair_symm F B]
  bianchi x y z w := by
    rw [B.add_eq, B.add_eq, B.zero_eq]
    dsimp [shiftR]
    have h1 : T.R x y z w + T.R y z x w + T.R z x y w = 0 := by
      have hb := T.bianchi x y z w
      rwa [B.add_eq, B.add_eq, B.zero_eq] at hb
    have h2 := const_bianchi F B p q c x y z w
    linear_combination h1 - h2

def negR {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (n : Nat) (T : AlgCurvTensor F n)
    (x y z w : Fin n → k) : k :=
  -(T.R x y z w : k)

def negTensor {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (n : Nat) (T : AlgCurvTensor F n) :
    AlgCurvTensor F n where
  R := negR F B n T
  add_left x₁ x₂ y z w := by
    rw [B.add_eq]
    dsimp [negR]
    rw [T.add_left, B.add_eq]
    ring
  smul_left r x y z w := by
    rw [B.mul_eq]
    dsimp [negR]
    rw [T.smul_left, B.mul_eq]
    ring
  skew_left x y z w := by
    rw [B.neg_eq]
    dsimp [negR]
    rw [T.skew_left, B.neg_eq]
  pair_symm x y z w := by
    dsimp [negR]
    rw [T.pair_symm]
  bianchi x y z w := by
    rw [B.add_eq, B.add_eq, B.zero_eq]
    dsimp [negR]
    have hb := T.bianchi x y z w
    rw [B.add_eq, B.add_eq, B.zero_eq] at hb
    linarith

lemma gramDet_val {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat)
    (x y : Fin (p + q) → k) :
    (gramDet F p q x y : k) =
      (semiInner F p q x x : k) * (semiInner F p q y y : k) -
      (semiInner F p q x y : k) * (semiInner F p q x y : k) := by
  unfold gramDet
  simp only [B.add_eq, B.neg_eq, B.mul_eq]
  ring

lemma constCurvTensor_gramDet {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat) (c : k)
    (x y : Fin (p + q) → k) :
    (constCurvTensor F p q c x y x y : k) = c * (gramDet F p q x y : k) := by
  rw [const_val F B, gramDet_val F B, semiInner_symm F B p q y x]

lemma secCurv_shift {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat)
    (T : AlgCurvTensor F (p + q)) (C : k) {x y : Fin (p + q) → k}
    (hQ : (gramDet F p q x y : k) ≠ 0) :
    (secCurv F (shiftTensor F B p q T C) x y : k) = (secCurv F T x y : k) - C := by
  unfold secCurv
  simp only [B.mul_eq]
  rw [B.inv_eq _ hQ]
  change shiftR F B p q T C x y x y * (gramDet F p q x y : k)⁻¹ =
    (T.R x y x y : k) * (gramDet F p q x y : k)⁻¹ - C
  dsimp [shiftR]
  rw [constCurvTensor_gramDet F B]
  field_simp [hQ]

lemma secCurv_neg {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat)
    (T : AlgCurvTensor F (p + q)) (x y : Fin (p + q) → k) :
    (secCurv F (negTensor F B (p + q) T) x y : k) = - (secCurv F T x y : k) := by
  unfold secCurv
  simp only [B.mul_eq]
  change negR F B (p + q) T x y x y * (F.inv (gramDet F p q x y) : k) =
    -((T.R x y x y : k) * (F.inv (gramDet F p q x y) : k))
  dsimp [negR]
  ring

lemma hasConstSecCurv_shift {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat)
    (T : AlgCurvTensor F (p + q)) (C c : k)
    (h : HasConstSecCurv F p q (shiftTensor F B p q T C) c) :
    HasConstSecCurv F p q T (C + c) := by
  intro x y z w
  have hx : shiftR F B p q T C x y z w = (constCurvTensor F p q c x y z w : k) := h x y z w
  dsimp [shiftR] at hx
  change (T.R x y z w : k) = (constCurvTensor F p q (C + c) x y z w : k)
  unfold constCurvTensor at hx ⊢
  simp only [B.mul_eq, B.add_eq, B.neg_eq] at hx ⊢
  linear_combination hx

lemma hasConstSecCurv_neg {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat)
    (T : AlgCurvTensor F (p + q)) (c : k)
    (h : HasConstSecCurv F p q (negTensor F B (p + q) T) c) :
    HasConstSecCurv F p q T (-c) := by
  intro x y z w
  have hx : negR F B (p + q) T x y z w = (constCurvTensor F p q c x y z w : k) := h x y z w
  dsimp [negR] at hx
  change (T.R x y z w : k) = (constCurvTensor F p q (-c) x y z w : k)
  unfold constCurvTensor at hx ⊢
  simp only [B.mul_eq, B.add_eq, B.neg_eq] at hx ⊢
  linear_combination -hx

/-! ### Degenerate-plane vanishing (null-crossing argument) -/

lemma quad_nonpos_pos_interval {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (_B : OFBridge F) {a b d δ : k}
    (hδ : 0 < δ) (h : ∀ t : k, 0 < t → t < δ → a + b * t + d * t ^ 2 ≤ 0) :
    a ≤ 0 := by
  by_contra ha
  push Not at ha
  let M : k := 1 + b ^ 2 + d ^ 2
  have hM : 0 < M := by positivity
  let t : k := min (δ / 2) (min (1 : k) (a / (4 * M)))
  have ht_pos : 0 < t := lt_min (by positivity) (lt_min one_pos (by positivity))
  have ht_lt : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have ht_le_one : t ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have ht_le_a : t ≤ a / (4 * M) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hMt : 4 * M * t ≤ a := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * M)).mp ht_le_a
    linarith
  have hbd1 : -(1 + b ^ 2) ≤ b := by nlinarith [sq_nonneg (b + 1)]
  have hbd2 : -(1 + d ^ 2) ≤ d := by nlinarith [sq_nonneg (d + 1)]
  have hbt : -((1 + b ^ 2) * t) ≤ b * t := by nlinarith
  have hdt : -((1 + d ^ 2) * t) ≤ d * t ^ 2 := by
    have ht2 : t ^ 2 ≤ t := by nlinarith
    have h1d : 0 ≤ 1 + d ^ 2 := by positivity
    nlinarith
  have hval : a + b * t + d * t ^ 2 > 0 := by nlinarith
  have hle := h t ht_pos ht_lt
  linarith

lemma quad_sign_change_zero {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) {a b d δ : k}
    (hδ : 0 < δ)
    (h1 : (∀ t, 0 < t → t < δ → 0 ≤ a + b * t + d * t ^ 2) ∧
          (∀ t, -δ < t → t < 0 → a + b * t + d * t ^ 2 ≤ 0) ∨
          (∀ t, 0 < t → t < δ → a + b * t + d * t ^ 2 ≤ 0) ∧
          (∀ t, -δ < t → t < 0 → 0 ≤ a + b * t + d * t ^ 2)) :
    a = 0 := by
  rcases h1 with ⟨hp, hn⟩ | ⟨hp, hn⟩
  · have ha1 : -a ≤ 0 := @quad_nonpos_pos_interval k _ _ _ F B (-a) (-b) (-d) δ hδ (fun t ht1 ht2 => by
      have := hp t ht1 ht2; linarith)
    have ha2 : a ≤ 0 := @quad_nonpos_pos_interval k _ _ _ F B a (-b) d δ hδ (fun t ht1 ht2 => by
      have := hn (-t) (by linarith) (by linarith)
      linarith [show a + (-b) * t + d * t ^ 2 = a + b * (-t) + d * (-t) ^ 2 by ring])
    linarith
  · have ha1 : a ≤ 0 := @quad_nonpos_pos_interval k _ _ _ F B a b d δ hδ hp
    have ha2 : -a ≤ 0 := @quad_nonpos_pos_interval k _ _ _ F B (-a) b (-d) δ hδ (fun t ht1 ht2 => by
      have := hn (-t) (by linarith) (by linarith)
      linarith [show (-a) + b * t + (-d) * t ^ 2 = -(a + b * (-t) + d * (-t) ^ 2) by ring])
    linarith

lemma quad_three_roots {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (_B : OFBridge F) {A B D s₁ s₂ s₃ : k}
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃)
    (e1 : A + B * s₁ + D * s₁ ^ 2 = 0)
    (e2 : A + B * s₂ + D * s₂ ^ 2 = 0)
    (e3 : A + B * s₃ + D * s₃ ^ 2 = 0) : A = 0 := by
  have hprod : A * (s₂ - s₁) * (s₃ - s₁) * (s₃ - s₂) = 0 := by
    linear_combination
      s₂ * s₃ * (s₃ - s₂) * e1 - s₁ * s₃ * (s₃ - s₁) * e2 + s₁ * s₂ * (s₂ - s₁) * e3
  rcases mul_eq_zero.mp hprod with hprod | h32
  · rcases mul_eq_zero.mp hprod with hprod | h31
    · rcases mul_eq_zero.mp hprod with hA | h21
      · exact hA
      · exact False.elim (h12 (sub_eq_zero.mp h21).symm)
    · exact False.elim (h13 (sub_eq_zero.mp h31).symm)
  · exact False.elim (h23 (sub_eq_zero.mp h32).symm)

lemma exists_three_good {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (_B : OFBridge F) (bad : k) :
    ∃ s₁ s₂ s₃ : k,
      s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃ ∧
      s₁ ≠ 0 ∧ s₂ ≠ 0 ∧ s₃ ≠ 0 ∧
      s₁ ≠ bad ∧ s₂ ≠ bad ∧ s₃ ≠ bad := by
  have h01 : (0 : k) < 1 := zero_lt_one
  by_cases h1 : (1 : k) = bad
  · refine ⟨2, 3, 4, by intro h; linarith, by intro h; linarith, by intro h; linarith,
      by intro h; linarith, by intro h; linarith, by intro h; linarith, ?_, ?_, ?_⟩
    · intro h; linarith
    · intro h; linarith
    · intro h; linarith
  · by_cases h2 : (2 : k) = bad
    · refine ⟨1, 3, 4, by intro h; linarith, by intro h; linarith, by intro h; linarith,
        by intro h; linarith, by intro h; linarith, by intro h; linarith, h1, ?_, ?_⟩
      · intro h; linarith
      · intro h; linarith
    · by_cases h3 : (3 : k) = bad
      · refine ⟨1, 2, 4, by intro h; linarith, by intro h; linarith, by intro h; linarith,
          by intro h; linarith, by intro h; linarith, by intro h; linarith, h1, h2, ?_⟩
        intro h; linarith
      · exact ⟨1, 2, 3, by intro h; linarith, by intro h; linarith, by intro h; linarith,
          by intro h; linarith, by intro h; linarith, by intro h; linarith, h1, h2, h3⟩

lemma null_crossing_simple {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) {p q : Nat}
    (T : AlgCurvTensor F (p + q))
    (hpos : ∀ x y, (0 : k) < gramDet F p q x y → (0 : k) ≤ T.R x y x y)
    (hneg : ∀ x y, (gramDet F p q x y : k) < 0 → (T.R x y x y : k) ≤ 0)
    {u v w : Fin (p + q) → k}
    (hvv : (semiInner F p q v v : k) ≠ 0)
    (huv : (semiInner F p q u v : k) = 0)
    (huu : (semiInner F p q u u : k) = 0)
    (hvw : (semiInner F p q v w : k) = 0)
    (huw : (semiInner F p q u w : k) ≠ 0) :
    (T.R u v u v : k) = 0 := by
  let α : k := 2 * semiInner F p q u w
  let β : k := semiInner F p q w w
  let γ : k := semiInner F p q v v
  have hα : α ≠ 0 := mul_ne_zero (by have : (0 : k) < 1 := zero_lt_one; intro h; linarith) huw
  have hQ : ∀ t : k,
      (gramDet F p q (vecAdd F u (vecSmul F t w)) v : k) = t * (α + t * β) * γ := by
    intro t
    unfold gramDet
    simp only [B.add_eq, B.neg_eq, B.mul_eq]
    simp only [semiInner_add_left F B, semiInner_add_right F B,
      semiInner_smul_left F B, semiInner_smul_right F B]
    rw [semiInner_symm F B p q w u, semiInner_symm F B p q w v, huu, huv, hvw]
    dsimp [α, β, γ]
    ring
  have hlin : ∃ δ > 0, ∀ t : k, -δ < t → t < δ →
      (0 < α → 0 < α + t * β) ∧ (α < 0 → α + t * β < 0) := by
    by_cases hαp : 0 < α
    · refine ⟨α / (2 * (1 + β ^ 2)), by positivity, fun t ht1 _ => ⟨fun _ => ?_, fun h => by linarith⟩⟩
      have hb1 : -(1 + β ^ 2) ≤ β := by nlinarith [sq_nonneg (β + 1)]
      have hb2 : β ≤ 1 + β ^ 2 := by nlinarith [sq_nonneg (β - 1)]
      have h1 : t * β ≥ -((1 + β ^ 2) * (α / (2 * (1 + β ^ 2)))) := by
        by_cases htp : 0 ≤ t <;> nlinarith
      have h2 : (1 + β ^ 2) * (α / (2 * (1 + β ^ 2))) = α / 2 := by
        field_simp [show (1 + β ^ 2 : k) ≠ 0 by positivity]
      linarith
    · have hαn : α < 0 := lt_of_le_of_ne (le_of_not_gt hαp) hα
      refine ⟨(-α) / (2 * (1 + β ^ 2)), div_pos (neg_pos.mpr hαn) (by positivity),
        fun t _ ht2 => ⟨fun h => by linarith, fun _ => ?_⟩⟩
      have hb1 : -(1 + β ^ 2) ≤ β := by nlinarith [sq_nonneg (β + 1)]
      have hb2 : β ≤ 1 + β ^ 2 := by nlinarith [sq_nonneg (β - 1)]
      have h1 : t * β ≤ (1 + β ^ 2) * ((-α) / (2 * (1 + β ^ 2))) := by
        by_cases htp : 0 ≤ t <;> nlinarith
      have h2 : (1 + β ^ 2) * ((-α) / (2 * (1 + β ^ 2))) = (-α) / 2 := by
        field_simp [show (1 + β ^ 2 : k) ≠ 0 by positivity]
      linarith
  rcases hlin with ⟨δ, hδ, hsign⟩
  have hf : ∀ t : k,
      (T.R (vecAdd F u (vecSmul F t w)) v (vecAdd F u (vecSmul F t w)) v : k) =
        T.R u v u v + 2 * T.R u v w v * t + T.R w v w v * t ^ 2 := by
    intro t
    rw [R_quad_t F B]
    ring
  rcases lt_or_gt_of_ne hα with hαn | hαp <;> rcases lt_or_gt_of_ne hvv with hγn | hγp
  · refine quad_sign_change_zero F B (b := 2 * T.R u v w v) (d := T.R w v w v) hδ (Or.inl ⟨?_, ?_⟩)
    · intro t ht1 ht2
      have hmid := (hsign t (by linarith) ht2).2 hαn
      have hqt : 0 < (gramDet F p q (vecAdd F u (vecSmul F t w)) v : k) := by
        rw [hQ]; exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ht1 hmid) hγn
      linarith [hf t, hpos _ _ hqt]
    · intro t ht1 ht2
      have hmid := (hsign t ht1 (by linarith)).2 hαn
      have hqt : (gramDet F p q (vecAdd F u (vecSmul F t w)) v : k) < 0 := by
        rw [hQ]; exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg ht2 hmid) hγn
      linarith [hf t, hneg _ _ hqt]
  · refine quad_sign_change_zero F B (b := 2 * T.R u v w v) (d := T.R w v w v) hδ (Or.inr ⟨?_, ?_⟩)
    · intro t ht1 ht2
      have hmid := (hsign t (by linarith) ht2).2 hαn
      have hqt : (gramDet F p q (vecAdd F u (vecSmul F t w)) v : k) < 0 := by
        rw [hQ]; exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht1 hmid) hγp
      linarith [hf t, hneg _ _ hqt]
    · intro t ht1 ht2
      have hmid := (hsign t ht1 (by linarith)).2 hαn
      have hqt : 0 < (gramDet F p q (vecAdd F u (vecSmul F t w)) v : k) := by
        rw [hQ]; exact mul_pos (mul_pos_of_neg_of_neg ht2 hmid) hγp
      linarith [hf t, hpos _ _ hqt]
  · refine quad_sign_change_zero F B (b := 2 * T.R u v w v) (d := T.R w v w v) hδ (Or.inr ⟨?_, ?_⟩)
    · intro t ht1 ht2
      have hmid := (hsign t (by linarith) ht2).1 hαp
      have hqt : (gramDet F p q (vecAdd F u (vecSmul F t w)) v : k) < 0 := by
        rw [hQ]; exact mul_neg_of_pos_of_neg (mul_pos ht1 hmid) hγn
      linarith [hf t, hneg _ _ hqt]
    · intro t ht1 ht2
      have hmid := (hsign t ht1 (by linarith)).1 hαp
      have hqt : 0 < (gramDet F p q (vecAdd F u (vecSmul F t w)) v : k) := by
        rw [hQ]; exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ht2 hmid) hγn
      linarith [hf t, hpos _ _ hqt]
  · refine quad_sign_change_zero F B (b := 2 * T.R u v w v) (d := T.R w v w v) hδ (Or.inl ⟨?_, ?_⟩)
    · intro t ht1 ht2
      have hmid := (hsign t (by linarith) ht2).1 hαp
      have hqt : 0 < (gramDet F p q (vecAdd F u (vecSmul F t w)) v : k) := by
        rw [hQ]; exact mul_pos (mul_pos ht1 hmid) hγp
      linarith [hf t, hpos _ _ hqt]
    · intro t ht1 ht2
      have hmid := (hsign t ht1 (by linarith)).1 hαp
      have hqt : (gramDet F p q (vecAdd F u (vecSmul F t w)) v : k) < 0 := by
        rw [hQ]; exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht2 hmid) hγp
      linarith [hf t, hneg _ _ hqt]

lemma null_vanish {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) {p q : Nat} (hpq : p + q ≥ 3)
    (T : AlgCurvTensor F (p + q))
    (hpos : ∀ x y, (0 : k) < gramDet F p q x y → (0 : k) ≤ T.R x y x y)
    (hneg : ∀ x y, (gramDet F p q x y : k) < 0 → (T.R x y x y : k) ≤ 0) :
    ∀ x y : Fin (p + q) → k, (gramDet F p q x y : k) = 0 → (T.R x y x y : k) = 0 := by
  have hcase1 : ∀ x y : Fin (p + q) → k,
      (semiInner F p q y y : k) ≠ 0 → (gramDet F p q x y : k) = 0 →
      (T.R x y x y : k) = 0 := by
    intro x y hyy hQ
    let c : k := -((semiInner F p q x y : k) / semiInner F p q y y)
    let u : Fin (p + q) → k := vecAdd F x (vecSmul F c y)
    have huv : (semiInner F p q u y : k) = 0 := by
      dsimp [u, c]
      rw [semiInner_add_left F B, semiInner_smul_left F B]
      field_simp [hyy]
      ring
    have hQu : (gramDet F p q u y : k) = 0 := by
      rw [gramDet_add_smul_left F B, hQ]
    have huu : (semiInner F p q u u : k) = 0 := by
      rw [gramDet_ortho F B p q huv] at hQu
      exact (mul_eq_zero.mp hQu).resolve_right hyy
    have hRu : (T.R u y u y : k) = (T.R x y x y : k) := R_add_smul_left F B T x y c
    rw [← hRu]
    by_cases hu0 : ∀ i : Fin (p + q), u i = 0
    · have huz : u = vecSmul F (0 : k) u := by ext i; simp [vecSmul, hu0 i, B.mul_eq]
      rw [huz, T.smul_left]
      simp [B.mul_eq]
    · push Not at hu0
      rcases hu0 with ⟨i, hi⟩
      let w₀ := basisVec F B (p + q) i
      let w : Fin (p + q) → k :=
        vecAdd F w₀ (vecSmul F (-((semiInner F p q y w₀ : k) / semiInner F p q y y)) y)
      have hvw : (semiInner F p q y w : k) = 0 := by
        dsimp [w]
        rw [semiInner_add_right F B, semiInner_smul_right F B]
        field_simp [hyy]
        ring
      have huw : (semiInner F p q u w : k) ≠ 0 := by
        dsimp [w, w₀]
        rw [semiInner_add_right F B, semiInner_smul_right F B, huv, mul_zero, add_zero,
            semiInner_basis_right F B]
        exact mul_ne_zero (sigSign_ne_zero F B p q i) hi
      exact null_crossing_simple F B T hpos hneg hyy huv huu hvw huw
  intro x y hQ
  by_cases hyy : (semiInner F p q y y : k) ≠ 0
  · exact hcase1 x y hyy hQ
  · push Not at hyy
    by_cases hxx : (semiInner F p q x x : k) ≠ 0
    · have hQ' : (gramDet F p q y x : k) = 0 := by rw [gramDet_symm F B]; exact hQ
      have hR := hcase1 y x hxx hQ'
      rwa [T.skew_left, R_skew_right F B T x y y x, B.neg_eq, neg_neg] at hR
    · push Not at hxx
      have hxy : (semiInner F p q x y : k) = 0 := by
        unfold gramDet at hQ
        simp only [B.add_eq, B.neg_eq, B.mul_eq, hxx, hyy, mul_zero, zero_add, neg_eq_zero] at hQ
        exact mul_self_eq_zero.mp hQ
      by_cases hx0 : ∀ i : Fin (p + q), x i = 0
      · have hxz : x = vecSmul F (0 : k) x := by ext i; simp [vecSmul, hx0 i, B.mul_eq]
        rw [hxz, T.smul_left]; simp [B.mul_eq]
      · have hw : ∃ w : Fin (p + q) → k,
            (semiInner F p q x w : k) = 0 ∧ (semiInner F p q w w : k) ≠ 0 := by
          by_cases hz : ∃ j : Fin (p + q), x j = 0
          · rcases hz with ⟨j, hj⟩
            refine ⟨basisVec F B (p + q) j, ?_, ?_⟩
            · rw [semiInner_basis_right F B, hj, mul_zero]
            · rw [semiInner_basis_basis F B]; simp [sigSign_ne_zero F B]
          · push Not at hz
            let i₀ : Fin (p + q) := ⟨0, by omega⟩
            let i₁ : Fin (p + q) := ⟨1, by omega⟩
            let i₂ : Fin (p + q) := ⟨2, by omega⟩
            have h01 : i₀ ≠ i₁ := fun h => by have hv : (0 : Nat) = 1 := congrArg Fin.val h; omega
            have h02 : i₀ ≠ i₂ := fun h => by have hv : (0 : Nat) = 2 := congrArg Fin.val h; omega
            have h12 : i₁ ≠ i₂ := fun h => by have hv : (1 : Nat) = 2 := congrArg Fin.val h; omega
            have hpair : ∃ a b : Fin (p + q), a ≠ b ∧ sigSign F p q a = sigSign F p q b := by
              rcases sigSign_eq_one_or_neg_one F B p q i₀ with h0 | h0 <;>
              rcases sigSign_eq_one_or_neg_one F B p q i₁ with h1 | h1 <;>
              rcases sigSign_eq_one_or_neg_one F B p q i₂ with h2 | h2
              · exact ⟨i₀, i₁, h01, by rw [h0, h1]⟩
              · exact ⟨i₀, i₁, h01, by rw [h0, h1]⟩
              · exact ⟨i₀, i₂, h02, by rw [h0, h2]⟩
              · exact ⟨i₁, i₂, h12, by rw [h1, h2]⟩
              · exact ⟨i₁, i₂, h12, by rw [h1, h2]⟩
              · exact ⟨i₀, i₂, h02, by rw [h0, h2]⟩
              · exact ⟨i₀, i₁, h01, by rw [h0, h1]⟩
              · exact ⟨i₀, i₁, h01, by rw [h0, h1]⟩
            rcases hpair with ⟨a, b, hab, hsig⟩
            let w : Fin (p + q) → k :=
              vecAdd F (vecSmul F (x b) (basisVec F B (p + q) a))
                       (vecSmul F (-(x a)) (basisVec F B (p + q) b))
            refine ⟨w, ?_, ?_⟩
            · dsimp [w]
              rw [semiInner_add_right F B, semiInner_smul_right F B, semiInner_smul_right F B,
                  semiInner_basis_right F B, semiInner_basis_right F B]
              have hsig' : (sigSign F p q a : k) = sigSign F p q b := hsig
              rw [hsig']
              ring
            · dsimp [w]
              intro heq
              simp only [semiInner_add_left F B, semiInner_add_right F B,
                semiInner_smul_left F B, semiInner_smul_right F B,
                semiInner_basis_basis F B, hab, hab.symm, ↓reduceIte] at heq
              have hsig' : (sigSign F p q a : k) = sigSign F p q b := hsig
              rw [← hsig'] at heq
              have hsq : 0 < (x b) ^ 2 + (x a) ^ 2 := by
                have ha2 : 0 < (x a) ^ 2 := sq_pos_of_ne_zero (hz a)
                have hb2 : 0 ≤ (x b) ^ 2 := sq_nonneg (x b)
                linarith
              have heq' : (sigSign F p q a : k) * ((x b) ^ 2 + (x a) ^ 2) = 0 := by
                linear_combination heq
              exact mul_ne_zero (sigSign_ne_zero F B p q a) (ne_of_gt hsq) heq'
        rcases hw with ⟨w, hxw, hww⟩
        let bad : k := -(2 * semiInner F p q y w) / semiInner F p q w w
        rcases exists_three_good F B bad with ⟨s₁, s₂, s₃, h12, h13, h23, hs1, hs2, hs3, hb1, hb2, hb3⟩
        have hroot : ∀ s : k, s ≠ 0 → s ≠ bad →
            (T.R x y x y : k) + 2 * T.R x y x w * s + T.R x w x w * s ^ 2 = 0 := by
          intro s hs0 hs
          let vs := vecAdd F y (vecSmul F s w)
          have hvs_in : (semiInner F p q x vs : k) = 0 := by
            dsimp [vs]; rw [semiInner_add_right F B, semiInner_smul_right F B, hxy, hxw]; ring
          have hvs_Q : (gramDet F p q x vs : k) = 0 := by
            rw [gramDet_ortho F B p q hvs_in, hxx, zero_mul]
          have hvs_norm : (semiInner F p q vs vs : k) ≠ 0 := by
            dsimp [vs]
            intro hnorm
            simp only [semiInner_add_left F B, semiInner_add_right F B,
              semiInner_smul_left F B, semiInner_smul_right F B,
              semiInner_symm F B p q w y, hyy] at hnorm
            have hlin_s : 2 * (semiInner F p q y w : k) + s * semiInner F p q w w ≠ 0 := by
              intro heq
              apply hs
              dsimp [bad]
              field_simp [hww]
              linarith
            have hprod : s * (2 * (semiInner F p q y w : k) + s * semiInner F p q w w) = 0 := by
              linear_combination hnorm
            exact mul_ne_zero hs0 hlin_s hprod
          have hRvs := hcase1 x vs hvs_norm hvs_Q
          dsimp [vs] at hRvs
          rw [R_quad_s_right F B] at hRvs
          linear_combination hRvs
        exact quad_three_roots F B h12 h13 h23
          (hroot s₁ hs1 hb1) (hroot s₂ hs2 hb2) (hroot s₃ hs3 hb3)

/-! ### Kulkarni's rigidity theorem -/

lemma kulkarni_K_const {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    (F : OrderedField k) (B : OFBridge F) {p q : Nat}
    (hp : p ≥ 1) (hq : q ≥ 1)
    (T : AlgCurvTensor F (p + q))
    (hK : ∀ x y, gramDet F p q x y ≠ F.zero → F.le F.zero (secCurv F T x y))
    (hnull : ∀ x y : Fin (p + q) → k, (gramDet F p q x y : k) = 0 → (T.R x y x y : k) = 0) :
    ∃ c : k, 0 ≤ c ∧ ∀ a b : Fin (p + q), a ≠ b →
      secCurv F T (basisVec F B (p + q) a) (basisVec F B (p + q) b) = c := by
  let e : Fin (p + q) → Fin (p + q) → k := basisVec F B (p + q)
  have hgram_basis : ∀ a b : Fin (p + q), a ≠ b →
      (gramDet F p q (e a) (e b) : k) = sigSign F p q a * sigSign F p q b := by
    intro a b hab
    rw [gramDet_ortho F B p q (by rw [semiInner_basis_basis F B]; simp [hab])]
    rw [semiInner_basis_basis F B, semiInner_basis_basis F B]
    simp
  have hopp : ∀ i j m : Fin (p + q),
      (sigSign F p q i : k) + sigSign F p q j = 0 →
      m ≠ i → m ≠ j →
      (T.R (e i) (e m) (e j) (e m) : k) = 0 ∧
      (T.R (e i) (e m) (e i) (e m) : k) + T.R (e j) (e m) (e j) (e m) = 0 := by
    intro i j m hij hmi hmj
    have hij_ne : i ≠ j := by
      intro heq; subst heq
      exact sigSign_ne_zero F B p q i (by linarith)
    have hQs : ∀ s : k, s = 1 ∨ s = -1 →
        (gramDet F p q (vecAdd F (e i) (vecSmul F s (e j))) (e m) : k) = 0 := by
      intro s hs
      have hortho : (semiInner F p q (vecAdd F (e i) (vecSmul F s (e j))) (e m) : k) = 0 := by
        rw [semiInner_add_left F B, semiInner_smul_left F B, semiInner_basis_basis F B, semiInner_basis_basis F B]
        simp [hmi.symm, hmj.symm]
      rw [gramDet_ortho F B p q hortho]
      have hself : (semiInner F p q (vecAdd F (e i) (vecSmul F s (e j)))
          (vecAdd F (e i) (vecSmul F s (e j))) : k) = 0 := by
        dsimp [e]
        simp only [semiInner_add_left F B, semiInner_add_right F B, semiInner_smul_left F B, semiInner_smul_right F B,
          semiInner_basis_basis F B, hij_ne, hij_ne.symm, ↓reduceIte]
        rcases hs with rfl | rfl <;> linarith
      rw [hself, zero_mul]
    exact R_pm_diff F B T (e i) (e j) (e m)
      (hnull _ _ (hQs 1 (Or.inl rfl)))
      (hnull _ _ (hQs (-1) (Or.inr rfl)))
  let K : Fin (p + q) → Fin (p + q) → k := fun a b => secCurv F T (e a) (e b)
  have hK_symm : ∀ a b : Fin (p + q), K a b = K b a := by
    intro a b
    dsimp [K]
    unfold secCurv
    simp only [B.mul_eq]
    rw [gramDet_symm F B, T.skew_left (e a) (e b), R_skew_right F B T (e b) (e a) (e a) (e b)]
    simp only [B.neg_eq]
    ring
  have hK_opp : ∀ i j m : Fin (p + q),
      (sigSign F p q i : k) + sigSign F p q j = 0 →
      m ≠ i → m ≠ j → K i m = K j m := by
    intro i j m hij hmi hmj
    have hsum := (hopp i j m hij hmi hmj).2
    have hQim : (gramDet F p q (e i) (e m) : k) ≠ 0 := by
      rw [hgram_basis i m hmi.symm]
      exact mul_ne_zero (sigSign_ne_zero F B p q i) (sigSign_ne_zero F B p q m)
    have hQjm : (gramDet F p q (e j) (e m) : k) ≠ 0 := by
      rw [hgram_basis j m hmj.symm]
      exact mul_ne_zero (sigSign_ne_zero F B p q j) (sigSign_ne_zero F B p q m)
    have hRim : (T.R (e i) (e m) (e i) (e m) : k) = K i m * (sigSign F p q i * sigSign F p q m) := by
      dsimp [K]; unfold secCurv; simp only [B.mul_eq]
      rw [B.inv_eq _ hQim, hgram_basis i m hmi.symm]
      field_simp [sigSign_ne_zero F B p q i, sigSign_ne_zero F B p q m]
    have hRjm : (T.R (e j) (e m) (e j) (e m) : k) = K j m * (sigSign F p q j * sigSign F p q m) := by
      dsimp [K]; unfold secCurv; simp only [B.mul_eq]
      rw [B.inv_eq _ hQjm, hgram_basis j m hmj.symm]
      field_simp [sigSign_ne_zero F B p q j, sigSign_ne_zero F B p q m]
    rw [hRim, hRjm] at hsum
    have hj_neg : (sigSign F p q j : k) = - sigSign F p q i := by linarith
    rw [hj_neg] at hsum
    have hdiff : (K i m - K j m) * (sigSign F p q i * sigSign F p q m) = 0 := by
      linear_combination hsum
    have hsm : (sigSign F p q i : k) * sigSign F p q m ≠ 0 :=
      mul_ne_zero (sigSign_ne_zero F B p q i) (sigSign_ne_zero F B p q m)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsm)
  let i₀ : Fin (p + q) := ⟨0, by omega⟩
  let j₀ : Fin (p + q) := ⟨p, by omega⟩
  have hi₀_sig : (sigSign F p q i₀ : k) = 1 := by
    unfold sigSign; dsimp [i₀]; split_ifs <;> [exact B.one_eq; omega]
  have hj₀_sig : (sigSign F p q j₀ : k) = -1 := by unfold sigSign; simp [j₀, B.neg_eq, B.one_eq]
  have hij_sig : (sigSign F p q i₀ : k) + sigSign F p q j₀ = 0 := by linarith
  have hij_ne : i₀ ≠ j₀ := by
    intro h
    have hval : (0 : Nat) = p := congrArg Fin.val h
    omega
  let c : k := K i₀ j₀
  have hc_nonneg : 0 ≤ c := by
    dsimp [c, K]
    rw [← B.le_eq, ← B.zero_eq]
    apply hK
    rw [B.zero_eq, hgram_basis i₀ j₀ hij_ne]
    exact mul_ne_zero (sigSign_ne_zero F B p q i₀) (sigSign_ne_zero F B p q j₀)
  have hKi₀ : ∀ r : Fin (p + q), r ≠ i₀ → K i₀ r = c := by
    intro r hr
    by_cases hrj : r = j₀
    · subst hrj; rfl
    · rcases sigSign_eq_one_or_neg_one F B p q r with hsig | hsig
      · have h1 := hK_opp r j₀ i₀ (by linarith) hr.symm hij_ne
        rwa [hK_symm r i₀, hK_symm j₀ i₀] at h1
      · have h1 := hK_opp i₀ r j₀ (by linarith) hij_ne.symm (Ne.symm hrj)
        have h2 := hK_opp i₀ j₀ r hij_sig hr hrj
        rw [hK_symm r j₀] at h1
        exact h2.trans h1.symm
  have hKj₀ : ∀ r : Fin (p + q), r ≠ j₀ → K j₀ r = c := by
    intro r hr
    by_cases hri : r = i₀
    · subst hri; exact hK_symm j₀ i₀
    · have h1 := hK_opp i₀ j₀ r hij_sig hri hr
      exact h1.symm.trans (hKi₀ r hri)
  have hK_all : ∀ a b : Fin (p + q), a ≠ b → K a b = c := by
    intro a b hab
    rcases sigSign_eq_one_or_neg_one F B p q a with ha | ha
    · by_cases hbj : b = j₀
      · subst hbj; exact (hK_symm a j₀).trans (hKj₀ a hab)
      · exact (hK_opp a j₀ b (by linarith) hab.symm hbj).trans (hKj₀ b hbj)
    · by_cases hbi : b = i₀
      · subst hbi; exact (hK_symm a i₀).trans (hKi₀ a hab)
      · exact (hK_opp i₀ a b (by linarith) hbi hab.symm).symm.trans (hKi₀ b hbi)
  exact ⟨c, hc_nonneg, hK_all⟩

lemma kulkarni_T0_3_same_opp_first {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    (F : OrderedField k) (B : OFBridge F) {p q : Nat} (T₀ : AlgCurvTensor F (p + q))
    (hT₀_null : ∀ x y : Fin (p + q) → k,
      (gramDet F p q x y : k) = 0 → (T₀.R x y x y : k) = 0)
    (hT₀_2 : ∀ a b : Fin (p + q),
      (T₀.R (basisVec F B (p + q) a) (basisVec F B (p + q) b)
        (basisVec F B (p + q) a) (basisVec F B (p + q) b) : k) = 0) :
    ∀ a b c' : Fin (p + q),
      a ≠ b → b ≠ c' → a ≠ c' →
      (sigSign F p q a : k) = sigSign F p q c' →
      (sigSign F p q a : k) ≠ sigSign F p q b →
      (T₀.R (basisVec F B (p + q) a) (basisVec F B (p + q) c')
        (basisVec F B (p + q) a) (basisVec F B (p + q) b) : k) = 0 := by
  let e : Fin (p + q) → Fin (p + q) → k := basisVec F B (p + q)
  refine fun a b c' hab hbc hac hsig_ac hsig_ab => by
    have hsig_neg : (sigSign F p q b : k) = - sigSign F p q a := by
      have := sigSign_add_eq_zero_of_ne F B p q hsig_ab
      linarith
    let u0 := vecSmul F (5 : k) (e a)
    let v0 := vecSmul F (4 : k) (e b)
    let y0 := vecAdd F (vecSmul F (5 : k) (e c')) (vecSmul F (3 : k) (e b))
    have hQs : ∀ s : k, s = 1 ∨ s = -1 →
        (gramDet F p q (vecAdd F u0 (vecSmul F s v0)) y0 : k) = 0 := by
      intro s hs
      unfold gramDet
      simp only [B.add_eq, B.neg_eq, B.mul_eq]
      dsimp [u0, v0, y0, e]
      simp only [semiInner_add_left F B, semiInner_add_right F B, semiInner_smul_left F B, semiInner_smul_right F B,
        semiInner_basis_basis F B, hab, hab.symm, hac, hbc, hbc.symm, ↓reduceIte]
      rw [hsig_neg, ← hsig_ac]
      have hsq : (sigSign F p q a : k) * sigSign F p q a = 1 := sigSign_sq F B p q a
      rcases hs with rfl | rfl <;> linear_combination (25 * 9 - 25 * 9 : k) * hsq
    have hdiff := R_pm_diff F B T₀ u0 v0 y0
      (hT₀_null _ _ (hQs 1 (Or.inl rfl)))
      (hT₀_null _ _ (hQs (-1) (Or.inr rfl)))
    have hsum := hdiff.2
    dsimp [u0, v0, y0, e] at hsum
    rw [T₀.smul_left, R_smul_left₃ F B, T₀.smul_left, R_smul_left₃ F B] at hsum
    simp only [B.mul_eq] at hsum
    rw [R_add_right₂ F B, R_smul_right₂ F B, R_smul_right₂ F B,
        R_add_right₄ F B, R_smul_right₄ F B, R_smul_right₄ F B,
        R_add_right₄ F B, R_smul_right₄ F B, R_smul_right₄ F B] at hsum
    rw [R_add_right₂ F B, R_smul_right₂ F B, R_smul_right₂ F B,
        R_add_right₄ F B, R_smul_right₄ F B, R_smul_right₄ F B,
        R_add_right₄ F B, R_smul_right₄ F B, R_smul_right₄ F B] at hsum
    simp only [hT₀_2 a c', hT₀_2 a b, hT₀_2 b c', R_self_left F B, R_self_right F B] at hsum
    rw [T₀.pair_symm (basisVec F B (p + q) a) (basisVec F B (p + q) b)
        (basisVec F B (p + q) a) (basisVec F B (p + q) c')] at hsum
    have : (750 : k) * T₀.R (basisVec F B (p + q) a) (basisVec F B (p + q) c')
        (basisVec F B (p + q) a) (basisVec F B (p + q) b) = 0 := by linear_combination hsum
    linarith

lemma kulkarni_T0_3 {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    (F : OrderedField k) (B : OFBridge F) {p q : Nat}
    (hp : p ≥ 1) (hq : q ≥ 1) (T₀ : AlgCurvTensor F (p + q))
    (hT₀_null : ∀ x y : Fin (p + q) → k,
      (gramDet F p q x y : k) = 0 → (T₀.R x y x y : k) = 0)
    (hT₀_2 : ∀ a b : Fin (p + q),
      (T₀.R (basisVec F B (p + q) a) (basisVec F B (p + q) b)
        (basisVec F B (p + q) a) (basisVec F B (p + q) b) : k) = 0) :
    ∀ a b c' : Fin (p + q), a ≠ b → b ≠ c' → a ≠ c' →
      (T₀.R (basisVec F B (p + q) a) (basisVec F B (p + q) b)
        (basisVec F B (p + q) c') (basisVec F B (p + q) b) : k) = 0 := by
  let e : Fin (p + q) → Fin (p + q) → k := basisVec F B (p + q)
  let i₀ : Fin (p + q) := ⟨0, by omega⟩
  let j₀ : Fin (p + q) := ⟨p, by omega⟩
  have hi₀_sig : (sigSign F p q i₀ : k) = 1 := by
    unfold sigSign; dsimp [i₀]; split_ifs <;> [exact B.one_eq; omega]
  have hj₀_sig : (sigSign F p q j₀ : k) = -1 := by unfold sigSign; simp [j₀, B.neg_eq, B.one_eq]
  have hT₀_3_opp : ∀ a b c' : Fin (p + q),
      (sigSign F p q a : k) ≠ sigSign F p q c' →
      a ≠ b → b ≠ c' → a ≠ c' →
      (T₀.R (e a) (e b) (e c') (e b) : k) = 0 := by
    intro a b c' hsig hab hbc hac
    have hsum : (sigSign F p q a : k) + sigSign F p q c' = 0 :=
      sigSign_add_eq_zero_of_ne F B p q hsig
    have hQs : ∀ s : k, s = 1 ∨ s = -1 →
        (gramDet F p q (vecAdd F (e a) (vecSmul F s (e c'))) (e b) : k) = 0 := by
      intro s hs
      have hortho : (semiInner F p q (vecAdd F (e a) (vecSmul F s (e c'))) (e b) : k) = 0 := by
        rw [semiInner_add_left F B, semiInner_smul_left F B, semiInner_basis_basis F B, semiInner_basis_basis F B]
        simp [hab, hbc.symm]
      rw [gramDet_ortho F B p q hortho]
      have hself : (semiInner F p q (vecAdd F (e a) (vecSmul F s (e c')))
          (vecAdd F (e a) (vecSmul F s (e c'))) : k) = 0 := by
        dsimp [e]
        simp only [semiInner_add_left F B, semiInner_add_right F B, semiInner_smul_left F B, semiInner_smul_right F B,
          semiInner_basis_basis F B, hac, hac.symm, ↓reduceIte]
        rcases hs with rfl | rfl <;> linarith
      rw [hself, zero_mul]
    exact (R_pm_diff F B T₀ (e a) (e c') (e b)
      (hT₀_null _ _ (hQs 1 (Or.inl rfl)))
      (hT₀_null _ _ (hQs (-1) (Or.inr rfl)))).1
  have hT₀_3_same_opp_first := kulkarni_T0_3_same_opp_first F B T₀ hT₀_null hT₀_2
  have hT₀_3_same_opp : ∀ a b c' : Fin (p + q),
      a ≠ b → b ≠ c' → a ≠ c' →
      (sigSign F p q a : k) = sigSign F p q c' →
      (sigSign F p q a : k) ≠ sigSign F p q b →
      (T₀.R (e a) (e b) (e c') (e b) : k) = 0 := by
    intro a b c' hab hbc hac hsig_ac hsig_ab
    have hsig_neg : (sigSign F p q b : k) = - sigSign F p q a := by
      have := sigSign_add_eq_zero_of_ne F B p q hsig_ab
      linarith
    let u0 := vecSmul F (5 : k) (e a)
    let v0 := vecSmul F (4 : k) (e b)
    let y0 := vecAdd F (vecSmul F (5 : k) (e c')) (vecSmul F (3 : k) (e b))
    have hQs : ∀ s : k, s = 1 ∨ s = -1 →
        (gramDet F p q (vecAdd F u0 (vecSmul F s v0)) y0 : k) = 0 := by
      intro s hs
      unfold gramDet
      simp only [B.add_eq, B.neg_eq, B.mul_eq]
      dsimp [u0, v0, y0, e]
      simp only [semiInner_add_left F B, semiInner_add_right F B, semiInner_smul_left F B, semiInner_smul_right F B,
        semiInner_basis_basis F B, hab, hab.symm, hac, hbc, hbc.symm, ↓reduceIte]
      rw [hsig_neg, ← hsig_ac]
      have hsq : (sigSign F p q a : k) * sigSign F p q a = 1 := sigSign_sq F B p q a
      rcases hs with rfl | rfl <;> linear_combination (25 * 9 - 25 * 9 : k) * hsq
    have hdiff := (R_pm_diff F B T₀ u0 v0 y0
      (hT₀_null _ _ (hQs 1 (Or.inl rfl)))
      (hT₀_null _ _ (hQs (-1) (Or.inr rfl)))).1
    dsimp [u0, v0, y0] at hdiff
    rw [T₀.smul_left, R_smul_left₃ F B] at hdiff
    simp only [B.mul_eq] at hdiff
    rw [R_add_right₂ F B, R_smul_right₂ F B, R_smul_right₂ F B,
        R_add_right₄ F B, R_smul_right₄ F B, R_smul_right₄ F B,
        R_add_right₄ F B, R_smul_right₄ F B, R_smul_right₄ F B] at hdiff
    have h1 : (T₀.R (e c') (e a) (e c') (e b) : k) = 0 :=
      hT₀_3_same_opp_first c' b a hbc.symm hab.symm hac.symm hsig_ac.symm (by rw [← hsig_ac]; exact hsig_ab)
    have h1' : (T₀.R (e a) (e c') (e b) (e c') : k) = 0 := by
      rw [T₀.skew_left, R_skew_right F B T₀ (e c') (e a) (e b) (e c'), B.neg_eq]
      simp [h1]
    have h2 : (T₀.R (e a) (e b) (e b) (e c') : k) = - T₀.R (e a) (e b) (e c') (e b) :=
      R_skew_right F B T₀ (e a) (e b) (e b) (e c')
    simp only [h1', h2, R_self_right F B] at hdiff
    have : (-300 : k) * T₀.R (e a) (e b) (e c') (e b) = 0 := by linear_combination hdiff
    linarith
  have hT₀_3 : ∀ a b c' : Fin (p + q), a ≠ b → b ≠ c' → a ≠ c' →
      (T₀.R (e a) (e b) (e c') (e b) : k) = 0 := by
    intro a b c' hab hbc hac
    by_cases hsig_ac : (sigSign F p q a : k) = sigSign F p q c'
    · by_cases hsig_ab : (sigSign F p q a : k) = sigSign F p q b
      · let d : Fin (p + q) := if (sigSign F p q a : k) = 1 then j₀ else i₀
        have hda : (sigSign F p q d : k) ≠ sigSign F p q a := by
          dsimp [d]; split_ifs with h
          · rw [hj₀_sig, h]; have : (0 : k) < 1 := zero_lt_one; intro heq; linarith
          · rw [hi₀_sig]; exact Ne.symm h
        have had : a ≠ d := fun h => hda (by rw [h])
        have hcd : c' ≠ d := fun h => hda (by rw [← h, hsig_ac])
        have hbd : b ≠ d := fun h => hda (by rw [← h, hsig_ab])
        have hsig_bd : (sigSign F p q b : k) + sigSign F p q d = 0 :=
          sigSign_add_eq_zero_of_ne F B p q (by rw [← hsig_ab]; exact hda.symm)
        have hQs : ∀ s₁ s₂ : k, (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
            (gramDet F p q (vecAdd F (e a) (vecSmul F s₁ (e c')))
                           (vecAdd F (e b) (vecSmul F s₂ (e d))) : k) = 0 := by
          intro s₁ s₂ _ hs₂
          have hortho : (semiInner F p q (vecAdd F (e a) (vecSmul F s₁ (e c')))
              (vecAdd F (e b) (vecSmul F s₂ (e d))) : k) = 0 := by
            dsimp [e]
            simp only [semiInner_add_left F B, semiInner_add_right F B, semiInner_smul_left F B, semiInner_smul_right F B,
              semiInner_basis_basis F B, hab, had, hbc.symm, hcd, ↓reduceIte]
            ring
          rw [gramDet_ortho F B p q hortho]
          have hself : (semiInner F p q (vecAdd F (e b) (vecSmul F s₂ (e d)))
              (vecAdd F (e b) (vecSmul F s₂ (e d))) : k) = 0 := by
            dsimp [e]
            simp only [semiInner_add_left F B, semiInner_add_right F B, semiInner_smul_left F B, semiInner_smul_right F B,
              semiInner_basis_basis F B, hbd, hbd.symm, ↓reduceIte]
            rcases hs₂ with rfl | rfl <;> linarith
          rw [hself, mul_zero]
        have hcross := (R_quad_cross F B T₀ (e a) (e c') (e b) (e d)
          (hT₀_null _ _ (hQs 1 1 (Or.inl rfl) (Or.inl rfl)))
          (hT₀_null _ _ (hQs 1 (-1) (Or.inl rfl) (Or.inr rfl)))
          (hT₀_null _ _ (hQs (-1) 1 (Or.inr rfl) (Or.inl rfl)))
          (hT₀_null _ _ (hQs (-1) (-1) (Or.inr rfl) (Or.inr rfl)))).2
        have h3d := hT₀_3_same_opp a d c' had hcd.symm hac hsig_ac hda.symm
        linarith
      · exact hT₀_3_same_opp a b c' hab hbc hac hsig_ac hsig_ab
    · exact hT₀_3_opp a b c' hsig_ac hab hbc hac
  exact hT₀_3

lemma kulkarni_T0_4_opp {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    (F : OrderedField k) (B : OFBridge F) {p q : Nat} (T₀ : AlgCurvTensor F (p + q))
    (hT₀_null : ∀ x y : Fin (p + q) → k,
      (gramDet F p q x y : k) = 0 → (T₀.R x y x y : k) = 0) :
    ∀ u v w z : Fin (p + q),
      u ≠ v → u ≠ w → u ≠ z → v ≠ w → v ≠ z → w ≠ z →
      (sigSign F p q u : k) + sigSign F p q v = 0 →
      (T₀.R (basisVec F B (p + q) u) (basisVec F B (p + q) w)
        (basisVec F B (p + q) v) (basisVec F B (p + q) z) : k) +
      T₀.R (basisVec F B (p + q) u) (basisVec F B (p + q) z)
        (basisVec F B (p + q) v) (basisVec F B (p + q) w) = 0 := by
  let e : Fin (p + q) → Fin (p + q) → k := basisVec F B (p + q)
  refine fun u v w z huv huw huz hvw hvz hwz huv_sig => by
    have hQs : ∀ s₁ s₂ : k, (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
        (gramDet F p q (vecAdd F (e u) (vecSmul F s₁ (e v)))
                       (vecAdd F (e w) (vecSmul F s₂ (e z))) : k) = 0 := by
      intro s₁ s₂ hs₁ _
      have hortho : (semiInner F p q (vecAdd F (e u) (vecSmul F s₁ (e v)))
          (vecAdd F (e w) (vecSmul F s₂ (e z))) : k) = 0 := by
        dsimp [e]
        simp only [semiInner_add_left F B, semiInner_add_right F B, semiInner_smul_left F B, semiInner_smul_right F B,
          semiInner_basis_basis F B, huw, huz, hvw, hvz, ↓reduceIte]
        ring
      rw [gramDet_ortho F B p q hortho]
      have hself : (semiInner F p q (vecAdd F (e u) (vecSmul F s₁ (e v)))
          (vecAdd F (e u) (vecSmul F s₁ (e v))) : k) = 0 := by
        dsimp [e]
        simp only [semiInner_add_left F B, semiInner_add_right F B, semiInner_smul_left F B, semiInner_smul_right F B,
          semiInner_basis_basis F B, huv, huv.symm, ↓reduceIte]
        rcases hs₁ with rfl | rfl <;> linarith
      rw [hself, zero_mul]
    exact (R_quad_cross F B T₀ (e u) (e v) (e w) (e z)
      (hT₀_null _ _ (hQs 1 1 (Or.inl rfl) (Or.inl rfl)))
      (hT₀_null _ _ (hQs 1 (-1) (Or.inl rfl) (Or.inr rfl)))
      (hT₀_null _ _ (hQs (-1) 1 (Or.inr rfl) (Or.inl rfl)))
      (hT₀_null _ _ (hQs (-1) (-1) (Or.inr rfl) (Or.inr rfl)))).1

lemma kulkarni_T0_4_not_all_eq {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    (F : OrderedField k) (B : OFBridge F) {p q : Nat} (T₀ : AlgCurvTensor F (p + q))
    (hT₀_null : ∀ x y : Fin (p + q) → k,
      (gramDet F p q x y : k) = 0 → (T₀.R x y x y : k) = 0) :
    ∀ a b c' d : Fin (p + q),
      a ≠ b → a ≠ c' → a ≠ d → b ≠ c' → b ≠ d → c' ≠ d →
      ¬ ((sigSign F p q a : k) = sigSign F p q b ∧
         (sigSign F p q a : k) = sigSign F p q c' ∧
         (sigSign F p q a : k) = sigSign F p q d) →
      (T₀.R (basisVec F B (p + q) a) (basisVec F B (p + q) b)
        (basisVec F B (p + q) c') (basisVec F B (p + q) d) : k) = 0 := by
  let e : Fin (p + q) → Fin (p + q) → k := basisVec F B (p + q)
  have hT₀_4_opp := kulkarni_T0_4_opp F B T₀ hT₀_null
  have hT₀_4_31 : ∀ a b c' d : Fin (p + q),
      a ≠ b → a ≠ c' → a ≠ d → b ≠ c' → b ≠ d → c' ≠ d →
      (sigSign F p q a : k) = sigSign F p q b →
      (sigSign F p q a : k) = sigSign F p q c' →
      (sigSign F p q a : k) ≠ sigSign F p q d →
      (T₀.R (e a) (e b) (e c') (e d) : k) = 0 := by
    intro a b c' d hab hac had hbc hbd hcd hsab hsac hsad
    have h1 := hT₀_4_opp a d b c' had hab hac hbd.symm hcd.symm hbc (sigSign_add_eq_zero_of_ne F B p q hsad)
    have h2 := hT₀_4_opp b d a c' hbd hab.symm hbc had.symm hcd.symm hac
      (sigSign_add_eq_zero_of_ne F B p q (by rw [← hsab]; exact hsad))
    have hbi : (T₀.R (e a) (e b) (e c') (e d) : k) +
        T₀.R (e b) (e c') (e a) (e d) + T₀.R (e c') (e a) (e b) (e d) = 0 := by
      have := T₀.bianchi (e a) (e b) (e c') (e d)
      simpa [B.add_eq, B.zero_eq] using this
    have hs1 : (T₀.R (e a) (e b) (e d) (e c') : k) = - T₀.R (e a) (e b) (e c') (e d) :=
      R_skew_right F B T₀ _ _ _ _
    have hs2 : (T₀.R (e a) (e c') (e d) (e b) : k) = T₀.R (e c') (e a) (e b) (e d) := by
      rw [T₀.skew_left (e a) (e c'), R_skew_right F B T₀ (e c') (e a) (e d) (e b)]
      simp only [B.neg_eq]; ring
    have hs3 : (T₀.R (e b) (e a) (e d) (e c') : k) = T₀.R (e a) (e b) (e c') (e d) := by
      rw [T₀.skew_left (e b) (e a), R_skew_right F B T₀ (e a) (e b) (e d) (e c')]
      simp only [B.neg_eq]; ring
    have hs4 : (T₀.R (e b) (e c') (e d) (e a) : k) = - T₀.R (e b) (e c') (e a) (e d) :=
      R_skew_right F B T₀ _ _ _ _
    linarith
  have hT₀_4_22_aabb : ∀ a b c' d : Fin (p + q),
      a ≠ b → a ≠ c' → a ≠ d → b ≠ c' → b ≠ d → c' ≠ d →
      (sigSign F p q a : k) = sigSign F p q b →
      (sigSign F p q a : k) ≠ sigSign F p q c' →
      (sigSign F p q a : k) ≠ sigSign F p q d →
      (T₀.R (e a) (e b) (e c') (e d) : k) = 0 := by
    intro a b c' d hab hac had hbc hbd hcd hsab hsac hsad
    have h1 := hT₀_4_opp a c' b d hac hab had hbc.symm hcd hbd (sigSign_add_eq_zero_of_ne F B p q hsac)
    have h2 := hT₀_4_opp a d b c' had hab hac hbd.symm hcd.symm hbc (sigSign_add_eq_zero_of_ne F B p q hsad)
    have hbi : (T₀.R (e a) (e b) (e c') (e d) : k) +
        T₀.R (e b) (e c') (e a) (e d) + T₀.R (e c') (e a) (e b) (e d) = 0 := by
      have := T₀.bianchi (e a) (e b) (e c') (e d)
      simpa [B.add_eq, B.zero_eq] using this
    have hs1 : (T₀.R (e a) (e d) (e c') (e b) : k) = - T₀.R (e b) (e c') (e a) (e d) := by
      rw [T₀.pair_symm (e a) (e d), T₀.skew_left (e c') (e b), B.neg_eq]
    have hs2 : (T₀.R (e a) (e b) (e d) (e c') : k) = - T₀.R (e a) (e b) (e c') (e d) :=
      R_skew_right F B T₀ _ _ _ _
    have hs3 : (T₀.R (e a) (e c') (e d) (e b) : k) = T₀.R (e c') (e a) (e b) (e d) := by
      rw [T₀.skew_left (e a) (e c'), R_skew_right F B T₀ (e c') (e a) (e d) (e b)]
      simp only [B.neg_eq]; ring
    linarith
  have hT₀_4_22_abab : ∀ a b c' d : Fin (p + q),
      a ≠ b → a ≠ c' → a ≠ d → b ≠ c' → b ≠ d → c' ≠ d →
      (sigSign F p q a : k) ≠ sigSign F p q b →
      (sigSign F p q a : k) = sigSign F p q c' →
      (sigSign F p q a : k) ≠ sigSign F p q d →
      (T₀.R (e a) (e b) (e c') (e d) : k) = 0 := by
    intro a b c' d hab hac had hbc hbd hcd hsab hsac hsad
    have h1 := hT₀_4_opp a b c' d hab hac had hbc hbd hcd (sigSign_add_eq_zero_of_ne F B p q hsab)
    have h2 := hT₀_4_opp a d c' b had hac hab hcd.symm hbd.symm hbc.symm (sigSign_add_eq_zero_of_ne F B p q hsad)
    have hbi : (T₀.R (e a) (e b) (e c') (e d) : k) +
        T₀.R (e b) (e c') (e a) (e d) + T₀.R (e c') (e a) (e b) (e d) = 0 := by
      have := T₀.bianchi (e a) (e b) (e c') (e d)
      simpa [B.add_eq, B.zero_eq] using this
    have hs1 : (T₀.R (e a) (e c') (e b) (e d) : k) = - T₀.R (e c') (e a) (e b) (e d) := by
      rw [T₀.skew_left (e a) (e c'), B.neg_eq]
    have hs2 : (T₀.R (e a) (e d) (e b) (e c') : k) = T₀.R (e b) (e c') (e a) (e d) :=
      T₀.pair_symm (e a) (e d) (e b) (e c')
    have hs3 : (T₀.R (e a) (e c') (e d) (e b) : k) = T₀.R (e c') (e a) (e b) (e d) := by
      rw [T₀.skew_left (e a) (e c'), R_skew_right F B T₀ (e c') (e a) (e d) (e b)]
      simp only [B.neg_eq]; ring
    have hs4 : (T₀.R (e a) (e b) (e d) (e c') : k) = - T₀.R (e a) (e b) (e c') (e d) :=
      R_skew_right F B T₀ _ _ _ _
    linarith
  intro a b c' d hab hac had hbc hbd hcd hnot
  by_cases hsab : (sigSign F p q a : k) = sigSign F p q b <;>
  by_cases hsac : (sigSign F p q a : k) = sigSign F p q c' <;>
  by_cases hsad : (sigSign F p q a : k) = sigSign F p q d
  · exact False.elim (hnot ⟨hsab, hsac, hsad⟩)
  · exact hT₀_4_31 a b c' d hab hac had hbc hbd hcd hsab hsac hsad
  · rw [R_skew_right F B T₀ (e a) (e b) (e c') (e d)]
    rw [hT₀_4_31 a b d c' hab had hac hbd hbc hcd.symm hsab hsad hsac, neg_zero]
  · exact hT₀_4_22_aabb a b c' d hab hac had hbc hbd hcd hsab hsac hsad
  · rw [T₀.pair_symm]
    exact hT₀_4_31 c' d a b hcd hac.symm hbc.symm had.symm hbd.symm hab
      (by rw [← hsac, ← hsad]) (by rw [← hsac]) (by rw [← hsac]; exact hsab)
  · exact hT₀_4_22_abab a b c' d hab hac had hbc hbd hcd hsab hsac hsad
  · rw [R_skew_right F B T₀ (e a) (e b) (e c') (e d)]
    rw [hT₀_4_22_abab a b d c' hab had hac hbd hbc hcd.symm hsab hsad hsac, neg_zero]
  · rw [T₀.pair_symm, R_skew_right F B T₀ (e c') (e d) (e a) (e b)]
    have hbc_sig : (sigSign F p q c' : k) = sigSign F p q d := by
      have h1 := sigSign_add_eq_zero_of_ne F B p q hsac
      have h2 := sigSign_add_eq_zero_of_ne F B p q hsad
      linarith
    have hcb_sig : (sigSign F p q c' : k) = sigSign F p q b := by
      have h1 := sigSign_add_eq_zero_of_ne F B p q hsac
      have h2 := sigSign_add_eq_zero_of_ne F B p q hsab
      linarith
    have hca_sig : (sigSign F p q c' : k) ≠ sigSign F p q a := fun h => hsac h.symm
    rw [hT₀_4_31 c' d b a hcd hbc.symm hac.symm hbd.symm had.symm hab.symm hbc_sig hcb_sig hca_sig,
        neg_zero]

lemma kulkarni_T0_4 {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    (F : OrderedField k) (B : OFBridge F) {p q : Nat}
    (hp : p ≥ 1) (hq : q ≥ 1) (T₀ : AlgCurvTensor F (p + q))
    (hT₀_null : ∀ x y : Fin (p + q) → k,
      (gramDet F p q x y : k) = 0 → (T₀.R x y x y : k) = 0) :
    ∀ a b c' d : Fin (p + q),
      a ≠ b → a ≠ c' → a ≠ d → b ≠ c' → b ≠ d → c' ≠ d →
      (T₀.R (basisVec F B (p + q) a) (basisVec F B (p + q) b)
        (basisVec F B (p + q) c') (basisVec F B (p + q) d) : k) = 0 := by
  let e : Fin (p + q) → Fin (p + q) → k := basisVec F B (p + q)
  let i₀ : Fin (p + q) := ⟨0, by omega⟩
  let j₀ : Fin (p + q) := ⟨p, by omega⟩
  have hi₀_sig : (sigSign F p q i₀ : k) = 1 := by
    unfold sigSign; dsimp [i₀]; split_ifs <;> [exact B.one_eq; omega]
  have hj₀_sig : (sigSign F p q j₀ : k) = -1 := by unfold sigSign; simp [j₀, B.neg_eq, B.one_eq]
  have hT₀_4_not_all_eq := kulkarni_T0_4_not_all_eq F B T₀ hT₀_null
  refine fun a b c' d hab hac had hbc hbd hcd => by
    by_cases hnot : ¬ ((sigSign F p q a : k) = sigSign F p q b ∧
        (sigSign F p q a : k) = sigSign F p q c' ∧
        (sigSign F p q a : k) = sigSign F p q d)
    · exact hT₀_4_not_all_eq a b c' d hab hac had hbc hbd hcd hnot
    · push Not at hnot
      rcases hnot with ⟨hsab, hsac, hsad⟩
      have hpair : ∀ u v w z : Fin (p + q),
          u ≠ v → u ≠ w → u ≠ z → v ≠ w → v ≠ z → w ≠ z →
          (sigSign F p q u : k) = sigSign F p q v →
          (sigSign F p q u : k) = sigSign F p q w →
          (sigSign F p q u : k) = sigSign F p q z →
          (T₀.R (e u) (e w) (e v) (e z) : k) + T₀.R (e u) (e z) (e v) (e w) = 0 := by
        intro u v w z huv huw huz hvw hvz hwz hsuv hsuw hsuz
        let ju : Fin (p + q) := if (sigSign F p q u : k) = 1 then j₀ else i₀
        have hjua : (sigSign F p q ju : k) ≠ sigSign F p q u := by
          dsimp [ju]; split_ifs with h
          · rw [hj₀_sig, h]; have : (0 : k) < 1 := zero_lt_one; intro heq; linarith
          · rw [hi₀_sig]; exact Ne.symm h
        have hju_neg : (sigSign F p q ju : k) = - sigSign F p q u := by
          have := sigSign_add_eq_zero_of_ne F B p q hjua; linarith
        have huj : u ≠ ju := fun h => hjua (by rw [h])
        have hvj : v ≠ ju := fun h => hjua (by rw [← h, hsuv])
        have hwj : w ≠ ju := fun h => hjua (by rw [← h, hsuw])
        have hzj : z ≠ ju := fun h => hjua (by rw [← h, hsuz])
        let u₁ := vecAdd F (vecSmul F (3 : k) (e u)) (vecSmul F (5 : k) (e ju))
        let v₁ := vecSmul F (4 : k) (e v)
        have hQs : ∀ s₁ s₂ : k, (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
            (gramDet F p q (vecAdd F u₁ (vecSmul F s₁ v₁))
                           (vecAdd F (e w) (vecSmul F s₂ (e z))) : k) = 0 := by
          intro s₁ s₂ hs₁ _
          have hortho : (semiInner F p q (vecAdd F u₁ (vecSmul F s₁ v₁))
              (vecAdd F (e w) (vecSmul F s₂ (e z))) : k) = 0 := by
            dsimp [u₁, v₁, e]
            simp only [semiInner_add_left F B, semiInner_add_right F B, semiInner_smul_left F B, semiInner_smul_right F B,
              semiInner_basis_basis F B, huw, huz, hwj.symm, hzj.symm, hvw, hvz, ↓reduceIte]
            ring
          rw [gramDet_ortho F B p q hortho]
          have hself : (semiInner F p q (vecAdd F u₁ (vecSmul F s₁ v₁))
              (vecAdd F u₁ (vecSmul F s₁ v₁)) : k) = 0 := by
            dsimp [u₁, v₁, e]
            simp only [semiInner_add_left F B, semiInner_add_right F B, semiInner_smul_left F B, semiInner_smul_right F B,
              semiInner_basis_basis F B, huj, huj.symm, huv, huv.symm, hvj, hvj.symm, ↓reduceIte]
            rw [hju_neg, ← hsuv]
            have hsq : (sigSign F p q u : k) * sigSign F p q u = 1 := sigSign_sq F B p q u
            rcases hs₁ with rfl | rfl <;> linear_combination (25 - 25 : k) * hsq
          rw [hself, zero_mul]
        have hcross := (R_quad_cross F B T₀ u₁ v₁ (e w) (e z)
          (hT₀_null _ _ (hQs 1 1 (Or.inl rfl) (Or.inl rfl)))
          (hT₀_null _ _ (hQs 1 (-1) (Or.inl rfl) (Or.inr rfl)))
          (hT₀_null _ _ (hQs (-1) 1 (Or.inr rfl) (Or.inl rfl)))
          (hT₀_null _ _ (hQs (-1) (-1) (Or.inr rfl) (Or.inr rfl)))).1
        dsimp [u₁, v₁] at hcross
        rw [T₀.add_left, T₀.smul_left, T₀.smul_left] at hcross
        rw [T₀.add_left, T₀.smul_left, T₀.smul_left] at hcross
        simp only [R_smul_left₃ F B, B.add_eq, B.mul_eq] at hcross
        have hj1 : (T₀.R (e ju) (e w) (e v) (e z) : k) = 0 := by
          apply hT₀_4_not_all_eq ju w v z hwj.symm hvj.symm hzj.symm hvw.symm hwz hvz
          intro ⟨h1, _⟩; exact hjua (h1.trans hsuw.symm)
        have hj2 : (T₀.R (e ju) (e z) (e v) (e w) : k) = 0 := by
          apply hT₀_4_not_all_eq ju z v w hzj.symm hvj.symm hwj.symm hvz.symm hwz.symm hvw
          intro ⟨h1, _⟩; exact hjua (h1.trans hsuz.symm)
        rw [hj1, hj2] at hcross
        have h12 : (12 : k) * (T₀.R (e u) (e w) (e v) (e z) + T₀.R (e u) (e z) (e v) (e w)) = 0 := by
          linear_combination hcross
        linarith
      have h1 := hpair a b c' d hab hac had hbc hbd hcd hsab hsac hsad
      have h2 := hpair a d c' b had hac hab hcd.symm hbd.symm hbc.symm hsad hsac hsab
      have hbi : (T₀.R (e a) (e b) (e c') (e d) : k) +
          T₀.R (e b) (e c') (e a) (e d) + T₀.R (e c') (e a) (e b) (e d) = 0 := by
        have := T₀.bianchi (e a) (e b) (e c') (e d)
        simpa [B.add_eq, B.zero_eq] using this
      have hs1 : (T₀.R (e a) (e c') (e b) (e d) : k) = - T₀.R (e c') (e a) (e b) (e d) := by
        rw [T₀.skew_left (e a) (e c'), B.neg_eq]
      have hs2 : (T₀.R (e a) (e d) (e b) (e c') : k) = T₀.R (e b) (e c') (e a) (e d) :=
        T₀.pair_symm (e a) (e d) (e b) (e c')
      have hs3 : (T₀.R (e a) (e c') (e d) (e b) : k) = T₀.R (e c') (e a) (e b) (e d) := by
        rw [T₀.skew_left (e a) (e c'), R_skew_right F B T₀ (e c') (e a) (e d) (e b)]
        simp only [B.neg_eq]; ring
      have hs4 : (T₀.R (e a) (e b) (e d) (e c') : k) = - T₀.R (e a) (e b) (e c') (e d) :=
        R_skew_right F B T₀ _ _ _ _
      linarith

lemma kulkarni_zero {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    (F : OrderedField k) (B : OFBridge F) {p q : Nat}
    (hp : p ≥ 1) (hq : q ≥ 1) (hpq : p + q ≥ 3)
    (T : AlgCurvTensor F (p + q))
    (hK : ∀ x y, gramDet F p q x y ≠ F.zero → F.le F.zero (secCurv F T x y)) :
    ∃ c : k, 0 ≤ c ∧ HasConstSecCurv F p q T c := by
  have hpos : ∀ x y, (0 : k) < gramDet F p q x y → (0 : k) ≤ T.R x y x y := by
    intro x y hqpos
    have hne : gramDet F p q x y ≠ 0 := ne_of_gt hqpos
    have hle : (0 : k) ≤ secCurv F T x y :=
      (B.le_eq _ _).1 (by rw [← B.zero_eq]; exact hK x y (by rwa [B.zero_eq]))
    unfold secCurv at hle
    simp only [B.mul_eq] at hle
    rw [B.inv_eq _ hne] at hle
    have hmul := mul_nonneg hle (le_of_lt hqpos)
    have hcancel : ((T.R x y x y : k) * (gramDet F p q x y : k)⁻¹) *
        gramDet F p q x y = T.R x y x y := by
      field_simp [ne_of_gt hqpos]
    rwa [hcancel] at hmul
  have hneg : ∀ x y, (gramDet F p q x y : k) < 0 → (T.R x y x y : k) ≤ 0 := by
    intro x y hqneg
    have hne : gramDet F p q x y ≠ 0 := ne_of_lt hqneg
    have hle : (0 : k) ≤ secCurv F T x y :=
      (B.le_eq _ _).1 (by rw [← B.zero_eq]; exact hK x y (by rwa [B.zero_eq]))
    unfold secCurv at hle
    simp only [B.mul_eq] at hle
    rw [B.inv_eq _ hne] at hle
    have hmul := mul_nonpos_of_nonneg_of_nonpos hle (le_of_lt hqneg)
    have hcancel : ((T.R x y x y : k) * (gramDet F p q x y : k)⁻¹) *
        gramDet F p q x y = T.R x y x y := by
      field_simp [ne_of_lt hqneg]
    rwa [hcancel] at hmul
  have hnull := null_vanish F B hpq T hpos hneg
  rcases kulkarni_K_const F B hp hq T hK hnull with ⟨c, hc_nonneg, hK_all⟩
  let e : Fin (p + q) → Fin (p + q) → k := basisVec F B (p + q)
  have hgram_basis : ∀ a b : Fin (p + q), a ≠ b →
      (gramDet F p q (e a) (e b) : k) = sigSign F p q a * sigSign F p q b := by
    intro a b hab
    rw [gramDet_ortho F B p q (by rw [semiInner_basis_basis F B]; simp [hab])]
    rw [semiInner_basis_basis F B, semiInner_basis_basis F B]
    simp
  let T₀ : AlgCurvTensor F (p + q) := shiftTensor F B p q T c
  have hT₀_null : ∀ x y : Fin (p + q) → k,
      (gramDet F p q x y : k) = 0 → (T₀.R x y x y : k) = 0 := by
    intro x y hQ
    change (T.R x y x y : k) - constCurvTensor F p q c x y x y = 0
    rw [constCurvTensor_gramDet F B, hQ, mul_zero, sub_zero]
    exact hnull x y hQ
  have hT₀_2 : ∀ a b : Fin (p + q), (T₀.R (e a) (e b) (e a) (e b) : k) = 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab; exact R_self_left F B T₀ _ _ _
    · change (T.R (e a) (e b) (e a) (e b) : k) - constCurvTensor F p q c (e a) (e b) (e a) (e b) = 0
      rw [constCurvTensor_gramDet F B, hgram_basis a b hab]
      have hQab : (gramDet F p q (e a) (e b) : k) ≠ 0 := by
        rw [hgram_basis a b hab]
        exact mul_ne_zero (sigSign_ne_zero F B p q a) (sigSign_ne_zero F B p q b)
      have hKab := hK_all a b hab
      dsimp [e]
      unfold secCurv at hKab
      simp only [B.mul_eq] at hKab
      have hQab' : (gramDet F p q (basisVec F B (p + q) a) (basisVec F B (p + q) b) : k) ≠ 0 := hQab
      rw [B.inv_eq _ hQab',
          show (gramDet F p q (basisVec F B (p + q) a) (basisVec F B (p + q) b) : k) =
            sigSign F p q a * sigSign F p q b from hgram_basis a b hab] at hKab
      have hRab : (T.R (basisVec F B (p + q) a) (basisVec F B (p + q) b)
          (basisVec F B (p + q) a) (basisVec F B (p + q) b) : k) =
          c * (sigSign F p q a * sigSign F p q b) := by
        rw [← hKab]
        field_simp [sigSign_ne_zero F B p q a, sigSign_ne_zero F B p q b]
      linarith
  have hT₀_3 : ∀ a b c' : Fin (p + q), a ≠ b → b ≠ c' → a ≠ c' →
      (T₀.R (e a) (e b) (e c') (e b) : k) = 0 :=
    kulkarni_T0_3 F B hp hq T₀ hT₀_null hT₀_2
  have hT₀_4 : ∀ a b c' d : Fin (p + q),
      a ≠ b → a ≠ c' → a ≠ d → b ≠ c' → b ≠ d → c' ≠ d →
      (T₀.R (e a) (e b) (e c') (e d) : k) = 0 :=
    kulkarni_T0_4 F B hp hq T₀ hT₀_null
  have hT₀_all : ∀ a b c' d : Fin (p + q), (T₀.R (e a) (e b) (e c') (e d) : k) = 0 := by
    intro a b c' d
    by_cases hab : a = b
    · subst hab; exact R_self_left F B T₀ _ _ _
    · by_cases hcd : c' = d
      · subst hcd; exact R_self_right F B T₀ _ _ _
      · by_cases hac : a = c'
        · subst hac
          by_cases hbd : b = d
          · subst hbd; exact hT₀_2 a b
          · rw [T₀.skew_left (e a) (e b), B.neg_eq, R_skew_right F B T₀ (e b) (e a) (e a) (e d)]
            rw [hT₀_3 b a d (Ne.symm hab) hcd hbd, neg_zero, neg_zero]
        · by_cases had : a = d
          · subst had
            by_cases hbc : b = c'
            · subst hbc
              rw [R_skew_right F B T₀ (e a) (e b) (e b) (e a), hT₀_2 a b, neg_zero]
            · rw [T₀.skew_left (e a) (e b), B.neg_eq, hT₀_3 b a c' (Ne.symm hab) hac hbc, neg_zero]
          · by_cases hbc : b = c'
            · subst hbc
              rw [R_skew_right F B T₀ (e a) (e b) (e b) (e d)]
              rw [hT₀_3 a b d hab hcd had, neg_zero]
            · by_cases hbd : b = d
              · subst hbd; exact hT₀_3 a b c' hab (Ne.symm hcd) hac
              · exact hT₀_4 a b c' d hab hac had hbc hbd hcd
  refine ⟨c, hc_nonneg, fun x y z w => ?_⟩
  have hzero := R_eq_zero_of_basis F B T₀ hT₀_all x y z w
  change shiftR F B p q T c x y z w = 0 at hzero
  dsimp [shiftR] at hzero
  exact sub_eq_zero.mp hzero

/-! ### Explicit curvature tensor for `S^2 × R_1` and `S^2 × R` -/

def planeR {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (_B : OFBridge F) (x y z w : Fin 3 → k) : k :=
  (x ⟨0, by decide⟩ * y ⟨1, by decide⟩ - x ⟨1, by decide⟩ * y ⟨0, by decide⟩) *
  (z ⟨0, by decide⟩ * w ⟨1, by decide⟩ - z ⟨1, by decide⟩ * w ⟨0, by decide⟩)

def planeTensor {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) : AlgCurvTensor F 3 where
  R := planeR F B
  add_left x₁ x₂ y z w := by
    rw [B.add_eq]
    simp only [planeR, vecAdd, B.add_eq]; ring
  smul_left c x y z w := by
    rw [B.mul_eq]
    simp only [planeR, vecSmul, B.mul_eq]; ring
  skew_left x y z w := by
    rw [B.neg_eq]
    simp only [planeR]; ring
  pair_symm x y z w := by
    simp only [planeR]; ring
  bianchi x y z w := by
    rw [B.add_eq, B.add_eq, B.zero_eq]
    simp only [planeR]; ring

lemma gramDet_2_1 {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (x y : Fin (2 + 1) → k) :
    (gramDet F 2 1 x y : k) =
      (x ⟨0, by decide⟩ * x ⟨0, by decide⟩ + x ⟨1, by decide⟩ * x ⟨1, by decide⟩ -
        x ⟨2, by decide⟩ * x ⟨2, by decide⟩) *
      (y ⟨0, by decide⟩ * y ⟨0, by decide⟩ + y ⟨1, by decide⟩ * y ⟨1, by decide⟩ -
        y ⟨2, by decide⟩ * y ⟨2, by decide⟩) -
      (x ⟨0, by decide⟩ * y ⟨0, by decide⟩ + x ⟨1, by decide⟩ * y ⟨1, by decide⟩ -
        x ⟨2, by decide⟩ * y ⟨2, by decide⟩) ^ 2 := by
  unfold gramDet semiInner
  simp only [B.add_eq, B.neg_eq, B.mul_eq]
  rw [finSum_fin3 F B, finSum_fin3 F B, finSum_fin3 F B]
  have hs0 : (sigSign F 2 1 ⟨0, by decide⟩ : k) = 1 := by unfold sigSign; simp [B.one_eq]
  have hs1 : (sigSign F 2 1 ⟨1, by decide⟩ : k) = 1 := by unfold sigSign; simp [B.one_eq]
  have hs2 : (sigSign F 2 1 ⟨2, by decide⟩ : k) = -1 := by unfold sigSign; simp [B.neg_eq, B.one_eq]
  rw [hs0, hs1, hs2]
  ring

lemma gramDet_3_0 {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (x y : Fin (3 + 0) → k) :
    (gramDet F 3 0 x y : k) =
      (x ⟨0, by decide⟩ * y ⟨1, by decide⟩ - x ⟨1, by decide⟩ * y ⟨0, by decide⟩) ^ 2 +
      (x ⟨0, by decide⟩ * y ⟨2, by decide⟩ - x ⟨2, by decide⟩ * y ⟨0, by decide⟩) ^ 2 +
      (x ⟨1, by decide⟩ * y ⟨2, by decide⟩ - x ⟨2, by decide⟩ * y ⟨1, by decide⟩) ^ 2 := by
  unfold gramDet semiInner
  simp only [B.add_eq, B.neg_eq, B.mul_eq]
  rw [finSum_fin3 F B, finSum_fin3 F B, finSum_fin3 F B]
  have hs0 : (sigSign F 3 0 ⟨0, by decide⟩ : k) = 1 := by unfold sigSign; simp [B.one_eq]
  have hs1 : (sigSign F 3 0 ⟨1, by decide⟩ : k) = 1 := by unfold sigSign; simp [B.one_eq]
  have hs2 : (sigSign F 3 0 ⟨2, by decide⟩ : k) = 1 := by unfold sigSign; simp [B.one_eq]
  rw [hs0, hs1, hs2]
  ring

/-! ### Conjuncts of `main` -/

lemma kulkarni_lower {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat)
    (hp : p ≥ 1) (hq : q ≥ 1) (hpq : p + q ≥ 3)
    (T : AlgCurvTensor F (p + q)) (C : k)
    (hK : ∀ x y, gramDet F p q x y ≠ F.zero → F.le C (secCurv F T x y)) :
    ∃ c : k, C ≤ c ∧ HasConstSecCurv F p q T c := by
  let T' := shiftTensor F B p q T C
  have hK' : ∀ x y, gramDet F p q x y ≠ F.zero → F.le F.zero (secCurv F T' x y) := by
    intro x y hQ
    have hQ' : (gramDet F p q x y : k) ≠ 0 := by rwa [← B.zero_eq]
    rw [B.le_eq, B.zero_eq, secCurv_shift F B p q T C hQ']
    have hle : C ≤ secCurv F T x y := (B.le_eq _ _).1 (hK x y hQ)
    linarith
  rcases kulkarni_zero F B hp hq hpq T' hK' with ⟨c', hc', hconst⟩
  exact ⟨C + c', by linarith, hasConstSecCurv_shift F B p q T C c' hconst⟩

lemma kulkarni_upper {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat)
    (hp : p ≥ 1) (hq : q ≥ 1) (hpq : p + q ≥ 3)
    (T : AlgCurvTensor F (p + q)) (C : k)
    (hK : ∀ x y, gramDet F p q x y ≠ F.zero → F.le (secCurv F T x y) C) :
    ∃ c : k, c ≤ C ∧ HasConstSecCurv F p q T c := by
  let T' := negTensor F B (p + q) T
  have hK' : ∀ x y, gramDet F p q x y ≠ F.zero → F.le (-C) (secCurv F T' x y) := by
    intro x y hQ
    rw [B.le_eq, secCurv_neg F B]
    have hle : (secCurv F T x y : k) ≤ C := (B.le_eq _ _).1 (hK x y hQ)
    linarith
  rcases kulkarni_lower F B p q hp hq hpq T' (-C) hK' with ⟨c', hc', hconst⟩
  exact ⟨-c', by linarith, hasConstSecCurv_neg F B p q T c' hconst⟩

lemma kulkarni_pos_nonneg {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) (p q : Nat)
    (hp : p ≥ 1) (hq : q ≥ 1) (hpq : p + q ≥ 3)
    (T : AlgCurvTensor F (p + q)) :
    ((∀ x y, gramDet F p q x y ≠ F.zero → F.le F.zero (secCurv F T x y)) →
      ∃ c : k, 0 ≤ c ∧ HasConstSecCurv F p q T c) ∧
    ((∀ x y, gramDet F p q x y ≠ F.zero → F.lt F.zero (secCurv F T x y)) →
      ∃ c : k, 0 < c ∧ HasConstSecCurv F p q T c) := by
  constructor
  · intro hK
    exact kulkarni_lower F B p q hp hq hpq T 0 (fun x y hQ => by rw [← B.zero_eq]; exact hK x y hQ)
  · intro hK
    have hK' : ∀ x y, gramDet F p q x y ≠ F.zero → F.le F.zero (secCurv F T x y) := by
      intro x y hQ
      rw [B.le_eq]
      exact le_of_lt ((B.lt_eq _ _).1 (hK x y hQ))
    rcases kulkarni_lower F B p q hp hq hpq T 0 (fun x y hQ => by rw [← B.zero_eq]; exact hK' x y hQ) with ⟨c, _, hconst⟩
    refine ⟨c, ?_, hconst⟩
    let i₀ : Fin (p + q) := ⟨0, by omega⟩
    let j₀ : Fin (p + q) := ⟨p, by omega⟩
    have hij : i₀ ≠ j₀ := by
      intro h
      have hval : (0 : Nat) = p := congrArg Fin.val h
      omega
    have hQ : (gramDet F p q (basisVec F B (p + q) i₀) (basisVec F B (p + q) j₀) : k) ≠ 0 := by
      rw [gramDet_ortho F B p q (by rw [semiInner_basis_basis F B]; simp [hij])]
      rw [semiInner_basis_basis F B, semiInner_basis_basis F B]
      simp [sigSign_ne_zero F B]
    have hpos : (0 : k) < secCurv F T (basisVec F B (p + q) i₀) (basisVec F B (p + q) j₀) := by
      rw [← B.zero_eq, ← B.lt_eq]
      exact hK (basisVec F B (p + q) i₀) (basisVec F B (p + q) j₀) (by rwa [B.zero_eq])
    have hsec : (secCurv F T (basisVec F B (p + q) i₀) (basisVec F B (p + q) j₀) : k) = c := by
      unfold secCurv
      simp only [B.mul_eq]
      rw [B.inv_eq _ hQ]
      have hR := hconst (basisVec F B (p + q) i₀) (basisVec F B (p + q) j₀)
        (basisVec F B (p + q) i₀) (basisVec F B (p + q) j₀)
      change (T.R _ _ _ _ : k) = constCurvTensor F p q c _ _ _ _ at hR
      rw [hR, constCurvTensor_gramDet F B]
      field_simp [hQ]
    rwa [hsec] at hpos

lemma lorentz_example {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) :
    ∃ T : AlgCurvTensor F (2 + 1),
      (∀ x y, F.lt F.zero (gramDet F 2 1 x y) → F.le F.zero (secCurv F T x y)) ∧
      (∀ x y, F.lt (gramDet F 2 1 x y) F.zero → F.le (secCurv F T x y) F.zero) ∧
      (∀ c : k, ¬ HasConstSecCurv F 2 1 T c) ∧
      (∀ M : k,
        (∃ x y, gramDet F 2 1 x y ≠ F.zero ∧ F.lt M (secCurv F T x y)) ∧
        (∃ x y, gramDet F 2 1 x y ≠ F.zero ∧ F.lt (secCurv F T x y) M)) := by
  let T : AlgCurvTensor F (2 + 1) := planeTensor F B
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro x y hQ
    rw [B.lt_eq, B.zero_eq] at hQ
    rw [B.le_eq, B.zero_eq]
    unfold secCurv
    simp only [B.mul_eq]
    rw [B.inv_eq _ (ne_of_gt hQ)]
    have hR : (0 : k) ≤ T.R x y x y := by
      change (0 : k) ≤ planeR F B x y x y
      simp only [planeR]
      rw [show (x ⟨0, by decide⟩ * y ⟨1, by decide⟩ - x ⟨1, by decide⟩ * y ⟨0, by decide⟩) *
        (x ⟨0, by decide⟩ * y ⟨1, by decide⟩ - x ⟨1, by decide⟩ * y ⟨0, by decide⟩) =
        (x ⟨0, by decide⟩ * y ⟨1, by decide⟩ - x ⟨1, by decide⟩ * y ⟨0, by decide⟩) ^ 2 by ring]
      exact sq_nonneg _
    exact mul_nonneg hR (inv_nonneg.mpr (le_of_lt hQ))
  · intro x y hQ
    rw [B.lt_eq, B.zero_eq] at hQ
    rw [B.le_eq, B.zero_eq]
    unfold secCurv
    simp only [B.mul_eq]
    rw [B.inv_eq _ (ne_of_lt hQ)]
    have hR : (0 : k) ≤ T.R x y x y := by
      change (0 : k) ≤ planeR F B x y x y
      simp only [planeR]
      rw [show (x ⟨0, by decide⟩ * y ⟨1, by decide⟩ - x ⟨1, by decide⟩ * y ⟨0, by decide⟩) *
        (x ⟨0, by decide⟩ * y ⟨1, by decide⟩ - x ⟨1, by decide⟩ * y ⟨0, by decide⟩) =
        (x ⟨0, by decide⟩ * y ⟨1, by decide⟩ - x ⟨1, by decide⟩ * y ⟨0, by decide⟩) ^ 2 by ring]
      exact sq_nonneg _
    exact mul_nonpos_of_nonneg_of_nonpos hR (inv_nonpos.mpr (le_of_lt hQ))
  · intro c hc
    let e0 := basisVec F B 3 ⟨0, by decide⟩
    let e1 := basisVec F B 3 ⟨1, by decide⟩
    let e2 := basisVec F B 3 ⟨2, by decide⟩
    have h01 := hc e0 e1 e0 e1
    have h02 := hc e0 e2 e0 e2
    change (T.R e0 e1 e0 e1 : k) = constCurvTensor F 2 1 c e0 e1 e0 e1 at h01
    change (T.R e0 e2 e0 e2 : k) = constCurvTensor F 2 1 c e0 e2 e0 e2 at h02
    rw [constCurvTensor_gramDet F B, gramDet_2_1 F B] at h01 h02
    have hL1 : (T.R e0 e1 e0 e1 : k) = 1 := by
      change planeR F B e0 e1 e0 e1 = 1
      simp [planeR, e0, e1, basisVec]
    have hL2 : (T.R e0 e2 e0 e2 : k) = 0 := by
      change planeR F B e0 e2 e0 e2 = 0
      simp [planeR, e0, e2, basisVec]
    have hQ1 : (e0 ⟨0, by decide⟩ * e0 ⟨0, by decide⟩ + e0 ⟨1, by decide⟩ * e0 ⟨1, by decide⟩ -
        e0 ⟨2, by decide⟩ * e0 ⟨2, by decide⟩) *
        (e1 ⟨0, by decide⟩ * e1 ⟨0, by decide⟩ + e1 ⟨1, by decide⟩ * e1 ⟨1, by decide⟩ -
        e1 ⟨2, by decide⟩ * e1 ⟨2, by decide⟩) -
        (e0 ⟨0, by decide⟩ * e1 ⟨0, by decide⟩ + e0 ⟨1, by decide⟩ * e1 ⟨1, by decide⟩ -
        e0 ⟨2, by decide⟩ * e1 ⟨2, by decide⟩) ^ 2 = (1 : k) := by
      simp [e0, e1, basisVec]
    have hQ2 : (e0 ⟨0, by decide⟩ * e0 ⟨0, by decide⟩ + e0 ⟨1, by decide⟩ * e0 ⟨1, by decide⟩ -
        e0 ⟨2, by decide⟩ * e0 ⟨2, by decide⟩) *
        (e2 ⟨0, by decide⟩ * e2 ⟨0, by decide⟩ + e2 ⟨1, by decide⟩ * e2 ⟨1, by decide⟩ -
        e2 ⟨2, by decide⟩ * e2 ⟨2, by decide⟩) -
        (e0 ⟨0, by decide⟩ * e2 ⟨0, by decide⟩ + e0 ⟨1, by decide⟩ * e2 ⟨1, by decide⟩ -
        e0 ⟨2, by decide⟩ * e2 ⟨2, by decide⟩) ^ 2 = (-1 : k) := by
      simp [e0, e2, basisVec]
    rw [hL1, hQ1] at h01
    rw [hL2, hQ2] at h02
    linarith
  · intro M
    let M' : k := M
    constructor
    · let a : k := M' ^ 2 + 4
      have ha : 0 < a := by positivity
      let x : Fin 3 → k := basisVec F B 3 ⟨0, by decide⟩
      let y : Fin 3 → k := fun i => if i.val = 1 then a + 1 else if i.val = 2 then a - 1 else 0
      have hQ : (gramDet F 2 1 x y : k) = 4 * a := by
        rw [gramDet_2_1 F B]
        have hx0 : x ⟨0, by decide⟩ = 1 := by simp [x, basisVec]
        have hx1 : x ⟨1, by decide⟩ = 0 := by simp [x, basisVec]
        have hx2 : x ⟨2, by decide⟩ = 0 := by simp [x, basisVec]
        have hy0 : y ⟨0, by decide⟩ = 0 := by simp [y]
        have hy1 : y ⟨1, by decide⟩ = a + 1 := by simp [y]
        have hy2 : y ⟨2, by decide⟩ = a - 1 := by simp [y]
        rw [hx0, hx1, hx2, hy0, hy1, hy2]
        ring
      have hQ_pos : 0 < (gramDet F 2 1 x y : k) := by rw [hQ]; positivity
      refine ⟨x, y, by rw [B.zero_eq]; exact ne_of_gt hQ_pos, ?_⟩
      rw [B.lt_eq]
      unfold secCurv
      simp only [B.mul_eq]
      rw [B.inv_eq _ (ne_of_gt hQ_pos), hQ]
      have hR : (T.R x y x y : k) = (a + 1) ^ 2 := by
        change planeR F B x y x y = _
        simp only [planeR]
        have hx0 : x ⟨0, by decide⟩ = 1 := by simp [x, basisVec]
        have hx1 : x ⟨1, by decide⟩ = 0 := by simp [x, basisVec]
        have hy0 : y ⟨0, by decide⟩ = 0 := by simp [y]
        have hy1 : y ⟨1, by decide⟩ = a + 1 := by simp [y]
        rw [hx0, hx1, hy0, hy1]
        ring
      rw [hR, lt_mul_inv_iff₀ (by positivity : 0 < 4 * a)]
      have hsq : 0 ≤ (M' - 2) ^ 2 := sq_nonneg (M' - 2)
      have ha4 : a - 4 * M' = (M' - 2) ^ 2 := by dsimp [a]; ring
      nlinarith
    · let a : k := M' ^ 2 + 8
      have ha : 0 < a := by positivity
      let x : Fin 3 → k := basisVec F B 3 ⟨0, by decide⟩
      let y : Fin 3 → k := fun i => if i.val = 1 then a - 1 else if i.val = 2 then a + 1 else 0
      have hQ : (gramDet F 2 1 x y : k) = -(4 * a) := by
        rw [gramDet_2_1 F B]
        have hx0 : x ⟨0, by decide⟩ = 1 := by simp [x, basisVec]
        have hx1 : x ⟨1, by decide⟩ = 0 := by simp [x, basisVec]
        have hx2 : x ⟨2, by decide⟩ = 0 := by simp [x, basisVec]
        have hy0 : y ⟨0, by decide⟩ = 0 := by simp [y]
        have hy1 : y ⟨1, by decide⟩ = a - 1 := by simp [y]
        have hy2 : y ⟨2, by decide⟩ = a + 1 := by simp [y]
        rw [hx0, hx1, hx2, hy0, hy1, hy2]
        ring
      have hQ_neg : (gramDet F 2 1 x y : k) < 0 := by rw [hQ]; linarith
      refine ⟨x, y, by rw [B.zero_eq]; exact ne_of_lt hQ_neg, ?_⟩
      rw [B.lt_eq]
      unfold secCurv
      simp only [B.mul_eq]
      rw [B.inv_eq _ (ne_of_lt hQ_neg), hQ]
      have hR : (T.R x y x y : k) = (a - 1) ^ 2 := by
        change planeR F B x y x y = _
        simp only [planeR]
        have hx0 : x ⟨0, by decide⟩ = 1 := by simp [x, basisVec]
        have hx1 : x ⟨1, by decide⟩ = 0 := by simp [x, basisVec]
        have hy0 : y ⟨0, by decide⟩ = 0 := by simp [y]
        have hy1 : y ⟨1, by decide⟩ = a - 1 := by simp [y]
        rw [hx0, hx1, hy0, hy1]
        ring
      rw [hR]
      have hneg_inv : (-(4 * a))⁻¹ = -((4 * a)⁻¹) := inv_neg
      rw [hneg_inv, mul_neg, neg_lt]
      rw [lt_mul_inv_iff₀ (by positivity : 0 < 4 * a)]
      have hsq : 0 ≤ (M' + 2) ^ 2 := sq_nonneg (M' + 2)
      have hid : (a - 1) ^ 2 + 4 * a * M' = a * ((M' + 2) ^ 2 + 2) + 1 := by
        dsimp [a]; ring
      nlinarith

lemma riemannian_example {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] (F : OrderedField k) (B : OFBridge F) :
    ∃ T : AlgCurvTensor F (3 + 0),
      (∀ x y, gramDet F 3 0 x y ≠ F.zero →
        F.le F.zero (secCurv F T x y) ∧ F.le (secCurv F T x y) F.one) ∧
      (∀ c : k, ¬ HasConstSecCurv F 3 0 T c) := by
  let T : AlgCurvTensor F (3 + 0) := planeTensor F B
  refine ⟨T, ?_, ?_⟩
  · intro x y hQ
    have hQ' : (gramDet F 3 0 x y : k) ≠ 0 := by rwa [← B.zero_eq]
    have hQ_nonneg : (0 : k) ≤ gramDet F 3 0 x y := by
      rw [gramDet_3_0 F B]
      positivity
    have hQ_pos : (0 : k) < gramDet F 3 0 x y := lt_of_le_of_ne hQ_nonneg hQ'.symm
    have hR_nonneg : (0 : k) ≤ T.R x y x y := by
      change (0 : k) ≤ planeR F B x y x y
      simp only [planeR]
      rw [show (x ⟨0, by decide⟩ * y ⟨1, by decide⟩ - x ⟨1, by decide⟩ * y ⟨0, by decide⟩) *
        (x ⟨0, by decide⟩ * y ⟨1, by decide⟩ - x ⟨1, by decide⟩ * y ⟨0, by decide⟩) =
        (x ⟨0, by decide⟩ * y ⟨1, by decide⟩ - x ⟨1, by decide⟩ * y ⟨0, by decide⟩) ^ 2 by ring]
      exact sq_nonneg _
    have hR_le : (T.R x y x y : k) ≤ gramDet F 3 0 x y := by
      rw [gramDet_3_0 F B]
      change planeR F B x y x y ≤ _
      simp only [planeR]
      rw [show (x ⟨0, by decide⟩ * y ⟨1, by decide⟩ - x ⟨1, by decide⟩ * y ⟨0, by decide⟩) *
        (x ⟨0, by decide⟩ * y ⟨1, by decide⟩ - x ⟨1, by decide⟩ * y ⟨0, by decide⟩) =
        (x ⟨0, by decide⟩ * y ⟨1, by decide⟩ - x ⟨1, by decide⟩ * y ⟨0, by decide⟩) ^ 2 by ring]
      have h1 : 0 ≤ (x ⟨0, by decide⟩ * y ⟨2, by decide⟩ - x ⟨2, by decide⟩ * y ⟨0, by decide⟩ : k) ^ 2 :=
        sq_nonneg _
      have h2 : 0 ≤ (x ⟨1, by decide⟩ * y ⟨2, by decide⟩ - x ⟨2, by decide⟩ * y ⟨1, by decide⟩ : k) ^ 2 :=
        sq_nonneg _
      linarith
    rw [B.le_eq, B.le_eq, B.zero_eq, B.one_eq]
    unfold secCurv
    simp only [B.mul_eq]
    rw [B.inv_eq _ hQ']
    constructor
    · exact mul_nonneg hR_nonneg (inv_nonneg.mpr (le_of_lt hQ_pos))
    · rw [mul_inv_le_iff₀ hQ_pos, one_mul]
      exact hR_le
  · intro c hc
    let e0 := basisVec F B 3 ⟨0, by decide⟩
    let e1 := basisVec F B 3 ⟨1, by decide⟩
    let e2 := basisVec F B 3 ⟨2, by decide⟩
    have h01 := hc e0 e1 e0 e1
    have h02 := hc e0 e2 e0 e2
    change (T.R e0 e1 e0 e1 : k) = constCurvTensor F 3 0 c e0 e1 e0 e1 at h01
    change (T.R e0 e2 e0 e2 : k) = constCurvTensor F 3 0 c e0 e2 e0 e2 at h02
    rw [constCurvTensor_gramDet F B, gramDet_3_0 F B] at h01 h02
    have hL1 : (T.R e0 e1 e0 e1 : k) = 1 := by
      change planeR F B e0 e1 e0 e1 = 1
      simp [planeR, e0, e1, basisVec]
    have hL2 : (T.R e0 e2 e0 e2 : k) = 0 := by
      change planeR F B e0 e2 e0 e2 = 0
      simp [planeR, e0, e2, basisVec]
    have hQ1 : (e0 ⟨0, by decide⟩ * e1 ⟨1, by decide⟩ - e0 ⟨1, by decide⟩ * e1 ⟨0, by decide⟩) ^ 2 +
        (e0 ⟨0, by decide⟩ * e1 ⟨2, by decide⟩ - e0 ⟨2, by decide⟩ * e1 ⟨0, by decide⟩) ^ 2 +
        (e0 ⟨1, by decide⟩ * e1 ⟨2, by decide⟩ - e0 ⟨2, by decide⟩ * e1 ⟨1, by decide⟩) ^ 2 = (1 : k) := by
      simp [e0, e1, basisVec]
    have hQ2 : (e0 ⟨0, by decide⟩ * e2 ⟨1, by decide⟩ - e0 ⟨1, by decide⟩ * e2 ⟨0, by decide⟩) ^ 2 +
        (e0 ⟨0, by decide⟩ * e2 ⟨2, by decide⟩ - e0 ⟨2, by decide⟩ * e2 ⟨0, by decide⟩) ^ 2 +
        (e0 ⟨1, by decide⟩ * e2 ⟨2, by decide⟩ - e0 ⟨2, by decide⟩ * e2 ⟨1, by decide⟩) ^ 2 = (1 : k) := by
      simp [e0, e2, basisVec]
    rw [hL1, hQ1] at h01
    rw [hL2, hQ2] at h02
    linarith

def ratOrderedField : OrderedField Rat :=
  ⟨0, 1, (· + ·), (-·), (· * ·), (·⁻¹), (· ≤ ·), (· < ·),
    fun a b c => add_assoc a b c,
    fun a b => add_comm a b,
    fun a => zero_add a,
    fun a => neg_add_cancel a,
    fun a b c => mul_assoc a b c,
    fun a b => mul_comm a b,
    fun a => one_mul a,
    fun a b c => left_distrib a b c,
    zero_ne_one,
    fun _ ha => mul_inv_cancel₀ ha,
    fun a => le_refl a,
    fun _ _ _ hab hbc => le_trans hab hbc,
    fun _ _ hab hba => le_antisymm hab hba,
    fun a b => le_total a b,
    fun _ _ => lt_iff_le_not_ge,
    fun _ _ c h => add_le_add_right h c,
    fun _ _ ha hb => mul_pos ha hb,
    zero_lt_one⟩

end OMA.P_mo_308577

theorem OMA.solution : type_of% @OMA.S_mo_308577.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k F p q hp hq hpq T C hK
    exact OMA.P_mo_308577.with_ordered_field F _ (fun B => by
      rcases OMA.P_mo_308577.kulkarni_lower F B p q hp hq hpq T C hK with ⟨c, hc, hconst⟩
      exact ⟨c, (B.le_eq _ _).2 hc, hconst⟩)
  · intro k F p q hp hq hpq T C hK
    exact OMA.P_mo_308577.with_ordered_field F _ (fun B => by
      rcases OMA.P_mo_308577.kulkarni_upper F B p q hp hq hpq T C hK with ⟨c, hc, hconst⟩
      exact ⟨c, (B.le_eq _ _).2 hc, hconst⟩)
  · intro k F p q hp hq hpq T
    exact OMA.P_mo_308577.with_ordered_field F _ (fun B => by
      have hres := OMA.P_mo_308577.kulkarni_pos_nonneg F B p q hp hq hpq T
      refine ⟨fun hK => ?_, fun hK => ?_⟩
      · rcases hres.1 hK with ⟨c, hc, hconst⟩
        exact ⟨c, (B.le_eq _ _).2 (by rwa [B.zero_eq]), hconst⟩
      · rcases hres.2 hK with ⟨c, hc, hconst⟩
        exact ⟨c, (B.lt_eq _ _).2 (by rwa [B.zero_eq]), hconst⟩)
  · intro k F
    exact OMA.P_mo_308577.with_ordered_field F _ (fun B =>
      OMA.P_mo_308577.lorentz_example F B)
  · refine ⟨?_, ⟨OMA.P_mo_308577.ratOrderedField⟩⟩
    intro k F
    exact OMA.P_mo_308577.with_ordered_field F _ (fun B =>
      OMA.P_mo_308577.riemannian_example F B)
