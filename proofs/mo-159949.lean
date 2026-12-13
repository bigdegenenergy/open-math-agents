import OMAStatements.S_mo_159949
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open OMA.S_mo_159949

namespace OMA.P_mo_159949

/-! ### Complex Arithmetic Helpers -/

@[simp] lemma cAdd_zero (x : Real × Real) : cAdd x cZero = x := by
  apply Prod.ext <;> simp [cAdd, cZero]

@[simp] lemma cZero_add (x : Real × Real) : cAdd cZero x = x := by
  apply Prod.ext <;> simp [cAdd, cZero]

lemma cAdd_comm (x y : Real × Real) : cAdd x y = cAdd y x := by
  apply Prod.ext <;> simp [cAdd] <;> ring

lemma cAdd_assoc (x y z : Real × Real) : cAdd (cAdd x y) z = cAdd x (cAdd y z) := by
  apply Prod.ext <;> simp [cAdd] <;> ring

@[simp] lemma cSub_self (x : Real × Real) : cSub x x = cZero := by
  apply Prod.ext <;> simp [cSub, cZero]

lemma cSub_eq_add_smul (x y : Real × Real) : cSub x y = cAdd x (cSmul (-1) y) := by
  apply Prod.ext <;> simp [cSub, cAdd, cSmul] <;> ring

lemma cAdd_eq_imp_eq_sub {a b c : Real × Real} (h : cAdd a b = c) : a = cSub c b := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  apply Prod.ext <;> simp [cAdd, cSub] at h1 h2 ⊢ <;> linarith

@[simp] lemma cMul_one (x : Real × Real) : cMul x cOne = x := by
  apply Prod.ext <;> simp [cMul, cOne]

@[simp] lemma cOne_mul (x : Real × Real) : cMul cOne x = x := by
  apply Prod.ext <;> simp [cMul, cOne]

@[simp] lemma cMul_zero (x : Real × Real) : cMul x cZero = cZero := by
  apply Prod.ext <;> simp [cMul, cZero]

@[simp] lemma cZero_mul (x : Real × Real) : cMul cZero x = cZero := by
  apply Prod.ext <;> simp [cMul, cZero]

lemma cMul_comm (x y : Real × Real) : cMul x y = cMul y x := by
  apply Prod.ext <;> simp [cMul] <;> ring

lemma cMul_assoc (x y z : Real × Real) : cMul (cMul x y) z = cMul x (cMul y z) := by
  apply Prod.ext <;> simp [cMul] <;> ring

lemma cMul_add (x y z : Real × Real) : cMul x (cAdd y z) = cAdd (cMul x y) (cMul x z) := by
  apply Prod.ext <;> simp [cMul, cAdd] <;> ring

lemma cAdd_mul (x y z : Real × Real) : cMul (cAdd x y) z = cAdd (cMul x z) (cMul y z) := by
  apply Prod.ext <;> simp [cMul, cAdd] <;> ring

lemma cMul_sub (x y z : Real × Real) : cMul x (cSub y z) = cSub (cMul x y) (cMul x z) := by
  apply Prod.ext <;> simp [cMul, cSub] <;> ring

lemma cSub_mul (x y z : Real × Real) : cMul (cSub x y) z = cSub (cMul x z) (cMul y z) := by
  apply Prod.ext <;> simp [cMul, cSub] <;> ring

@[simp] lemma cConj_zero : cConj cZero = cZero := by
  apply Prod.ext <;> simp [cConj, cZero]

@[simp] lemma cConj_one : cConj cOne = cOne := by
  apply Prod.ext <;> simp [cConj, cOne]

@[simp] lemma cConj_conj (x : Real × Real) : cConj (cConj x) = x := by
  apply Prod.ext <;> simp [cConj]

lemma cConj_add (x y : Real × Real) : cConj (cAdd x y) = cAdd (cConj x) (cConj y) := by
  apply Prod.ext <;> simp [cConj, cAdd] <;> ring

lemma cConj_sub (x y : Real × Real) : cConj (cSub x y) = cSub (cConj x) (cConj y) := by
  apply Prod.ext <;> simp [cConj, cSub] <;> ring

lemma cConj_mul (x y : Real × Real) : cConj (cMul x y) = cMul (cConj x) (cConj y) := by
  apply Prod.ext <;> simp [cConj, cMul] <;> ring

lemma cConj_smul (r : Real) (x : Real × Real) : cConj (cSmul r x) = cSmul r (cConj x) := by
  apply Prod.ext <;> simp [cConj, cSmul] <;> ring

@[simp] lemma cConj_ofReal (r : Real) : cConj (cOfReal r) = cOfReal r := by
  apply Prod.ext <;> simp [cConj, cOfReal]

@[simp] lemma cSmul_zero (r : Real) : cSmul r cZero = cZero := by
  apply Prod.ext <;> simp [cSmul, cZero]

@[simp] lemma cZero_smul (x : Real × Real) : cSmul 0 x = cZero := by
  apply Prod.ext <;> simp [cSmul, cZero]

@[simp] lemma cSmul_one (x : Real × Real) : cSmul 1 x = x := by
  apply Prod.ext <;> simp [cSmul]

lemma cSmul_smul (r s : Real) (x : Real × Real) : cSmul r (cSmul s x) = cSmul (r * s) x := by
  apply Prod.ext <;> simp [cSmul] <;> ring

lemma cSmul_add (r : Real) (x y : Real × Real) : cSmul r (cAdd x y) = cAdd (cSmul r x) (cSmul r y) := by
  apply Prod.ext <;> simp [cSmul, cAdd] <;> ring

lemma cSmul_sub (r : Real) (x y : Real × Real) : cSmul r (cSub x y) = cSub (cSmul r x) (cSmul r y) := by
  apply Prod.ext <;> simp [cSmul, cSub] <;> ring

lemma cSmul_mul_left (r : Real) (x y : Real × Real) : cMul (cSmul r x) y = cSmul r (cMul x y) := by
  apply Prod.ext <;> simp [cSmul, cMul] <;> ring

lemma cSmul_mul_right (r : Real) (x y : Real × Real) : cMul x (cSmul r y) = cSmul r (cMul x y) := by
  apply Prod.ext <;> simp [cSmul, cMul] <;> ring

lemma cSmul_eq_mul_ofReal (r : Real) (x : Real × Real) : cSmul r x = cMul (cOfReal r) x := by
  apply Prod.ext <;> simp [cSmul, cMul, cOfReal]

lemma cOfReal_add (r s : Real) : cOfReal (r + s) = cAdd (cOfReal r) (cOfReal s) := by
  apply Prod.ext <;> simp [cOfReal, cAdd]

lemma cOfReal_mul (r s : Real) : cOfReal (r * s) = cMul (cOfReal r) (cOfReal s) := by
  apply Prod.ext <;> simp [cOfReal, cMul]

lemma cMul_conj_self (x : Real × Real) : cMul x (cConj x) = cOfReal (cNormSq x) := by
  apply Prod.ext <;> simp [cMul, cConj, cOfReal, cNormSq] <;> ring

lemma cConj_mul_self (x : Real × Real) : cMul (cConj x) x = cOfReal (cNormSq x) := by
  apply Prod.ext <;> simp [cMul, cConj, cOfReal, cNormSq] <;> ring

lemma cNormSq_nonneg (x : Real × Real) : 0 ≤ cNormSq x := by
  dsimp [cNormSq]
  nlinarith

lemma cNormSq_eq_zero {x : Real × Real} : cNormSq x = 0 ↔ x = cZero := by
  constructor
  · intro h
    dsimp [cNormSq] at h
    have h1 : x.1 = 0 := by nlinarith
    have h2 : x.2 = 0 := by nlinarith
    exact Prod.ext h1 h2
  · intro h
    subst h
    simp [cNormSq, cZero]

lemma cNormSq_mul (x y : Real × Real) : cNormSq (cMul x y) = cNormSq x * cNormSq y := by
  dsimp [cNormSq, cMul]
  ring

lemma cNormSq_smul (r : Real) (x : Real × Real) : cNormSq (cSmul r x) = r * r * cNormSq x := by
  dsimp [cNormSq, cSmul]
  ring

lemma cNormSq_conj (x : Real × Real) : cNormSq (cConj x) = cNormSq x := by
  dsimp [cNormSq, cConj]
  ring

lemma cNormSq_one : cNormSq cOne = 1 := by
  simp [cNormSq, cOne]

lemma cMul_eq_zero {x y : Real × Real} : cMul x y = cZero ↔ x = cZero ∨ y = cZero := by
  constructor
  · intro h
    have hn : cNormSq (cMul x y) = 0 := by rw [h]; simp [cNormSq, cZero]
    rw [cNormSq_mul] at hn
    rcases mul_eq_zero.mp hn with hx | hy
    · exact Or.inl (cNormSq_eq_zero.mp hx)
    · exact Or.inr (cNormSq_eq_zero.mp hy)
  · rintro (rfl | rfl) <;> simp

lemma cSmul_eq_zero {r : Real} {x : Real × Real} : cSmul r x = cZero ↔ r = 0 ∨ x = cZero := by
  rw [cSmul_eq_mul_ofReal, cMul_eq_zero]
  constructor
  · rintro (h | h)
    · left; exact congrArg Prod.fst h
    · exact Or.inr h
  · rintro (rfl | h)
    · left; rfl
    · exact Or.inr h

lemma cPow_one (n : Nat) : cPow cOne n = cOne := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cPow, ih]

lemma cConj_cPow (u : Real × Real) (n : Nat) : cConj (cPow u n) = cPow (cConj u) n := by
  induction n with
  | zero => simp [cPow]
  | succ n ih => simp [cPow, cConj_mul, ih]

lemma cMul_cPow (a b : Real × Real) (n : Nat) :
    cMul (cPow a n) (cPow b n) = cPow (cMul a b) n := by
  induction n with
  | zero => simp [cPow]
  | succ n ih =>
    simp only [cPow]
    calc
      cMul (cMul (cPow a n) a) (cMul (cPow b n) b)
          = cMul (cMul (cPow a n) (cPow b n)) (cMul a b) := by
            apply Prod.ext <;> simp [cMul] <;> ring
      _ = cMul (cPow (cMul a b) n) (cMul a b) := by rw [ih]

lemma cNormSq_cPow (u : Real × Real) (hu : cNormSq u = 1) (n : Nat) :
    cNormSq (cPow u n) = 1 := by
  induction n with
  | zero => simp [cPow, cNormSq_one]
  | succ n ih => simp [cPow, cNormSq_mul, ih, hu]

/-! ### Finite Sum Helpers -/

lemma cSum_const_zero (N : Nat) : cSum N (fun _ => cZero) = cZero := by
  induction N with
  | zero => rfl
  | succ n ih => simp [cSum, ih]

lemma cSum_congr {N : Nat} {f g : Nat → Real × Real} (h : ∀ k, k < N → f k = g k) :
    cSum N f = cSum N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [cSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

lemma cSum_add (N : Nat) (f g : Nat → Real × Real) :
    cSum N (fun k => cAdd (f k) (g k)) = cAdd (cSum N f) (cSum N g) := by
  induction N with
  | zero => simp [cSum]
  | succ n ih =>
    simp only [cSum, ih]
    apply Prod.ext <;> simp [cAdd] <;> ring

lemma cSum_sub (N : Nat) (f g : Nat → Real × Real) :
    cSum N (fun k => cSub (f k) (g k)) = cSub (cSum N f) (cSum N g) := by
  induction N with
  | zero => simp [cSum, cSub, cZero]
  | succ n ih =>
    simp only [cSum, ih]
    apply Prod.ext <;> simp [cSub, cAdd] <;> ring

lemma cSum_mul_left (N : Nat) (c : Real × Real) (f : Nat → Real × Real) :
    cSum N (fun k => cMul c (f k)) = cMul c (cSum N f) := by
  induction N with
  | zero => simp [cSum]
  | succ n ih =>
    simp only [cSum, ih, cMul_add]

lemma cSum_mul_right (N : Nat) (c : Real × Real) (f : Nat → Real × Real) :
    cSum N (fun k => cMul (f k) c) = cMul (cSum N f) c := by
  induction N with
  | zero => simp [cSum]
  | succ n ih =>
    simp only [cSum, ih, cAdd_mul]

lemma cSum_smul (N : Nat) (r : Real) (f : Nat → Real × Real) :
    cSum N (fun k => cSmul r (f k)) = cSmul r (cSum N f) := by
  induction N with
  | zero => simp [cSum]
  | succ n ih =>
    simp only [cSum, ih, cSmul_add]

lemma cConj_cSum (N : Nat) (f : Nat → Real × Real) :
    cConj (cSum N f) = cSum N (fun k => cConj (f k)) := by
  induction N with
  | zero => simp [cSum]
  | succ n ih =>
    simp only [cSum, cConj_add, ih]

lemma cSum_ofReal (N : Nat) (f : Nat → Real) :
    cSum N (fun k => cOfReal (f k)) = cOfReal (rSum N f) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [cSum, rSum, ih, cOfReal_add]

lemma cSum_fst (N : Nat) (f : Nat → Real × Real) :
    (cSum N f).1 = rSum N (fun k => (f k).1) := by
  induction N with
  | zero => rfl
  | succ n ih => simp [cSum, rSum, cAdd, ih]

lemma cSum_comm (N M : Nat) (f : Nat → Nat → Real × Real) :
    cSum N (fun i => cSum M (fun j => f i j)) =
      cSum M (fun j => cSum N (fun i => f i j)) := by
  induction N with
  | zero =>
    simp [cSum, cSum_const_zero]
  | succ n ih =>
    simp only [cSum, ih, ← cSum_add]

lemma cSum_single_ite {N k : Nat} (hk : k < N) (f : Nat → Real × Real) :
    cSum N (fun n => if n = k then f n else cZero) = f k := by
  induction N with
  | zero => omega
  | succ m ih =>
    simp only [cSum]
    by_cases hmk : m = k
    · subst hmk
      have h0 : cSum m (fun n => if n = m then f n else cZero) = cZero := by
        trans cSum m (fun _ => cZero)
        · apply cSum_congr
          intro n hn
          simp [Nat.ne_of_lt hn]
        · exact cSum_const_zero m
      simp [h0]
    · have hlt : k < m := by omega
      simp [hmk, ih hlt]

lemma cSum_single_ite_symm {N k : Nat} (hk : k < N) (f : Nat → Real × Real) :
    cSum N (fun n => if k = n then f n else cZero) = f k := by
  rw [← cSum_single_ite hk f]
  apply cSum_congr
  intro n _
  by_cases h : k = n <;> simp [h, eq_comm]

lemma rSum_congr {N : Nat} {f g : Nat → Real} (h : ∀ k, k < N → f k = g k) :
    rSum N f = rSum N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [rSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

lemma rSum_add (N : Nat) (f g : Nat → Real) :
    rSum N (fun k => f k + g k) = rSum N f + rSum N g := by
  induction N with
  | zero => simp [rSum]
  | succ n ih => simp [rSum, ih]; ring

lemma rSum_sub (N : Nat) (f g : Nat → Real) :
    rSum N (fun k => f k - g k) = rSum N f - rSum N g := by
  induction N with
  | zero => simp [rSum]
  | succ n ih => simp [rSum, ih]; ring

lemma rSum_mul_left (N : Nat) (a : Real) (f : Nat → Real) :
    rSum N (fun k => a * f k) = a * rSum N f := by
  induction N with
  | zero => simp [rSum]
  | succ n ih => simp [rSum, ih]; ring

lemma rSum_mul_right (N : Nat) (a : Real) (f : Nat → Real) :
    rSum N (fun k => f k * a) = rSum N f * a := by
  induction N with
  | zero => simp [rSum]
  | succ n ih => simp [rSum, ih]; ring

lemma rSum_nonneg (N : Nat) (f : Nat → Real) (hf : ∀ k, k < N → 0 ≤ f k) :
    0 ≤ rSum N f := by
  induction N with
  | zero => simp [rSum]
  | succ n ih =>
    simp only [rSum]
    have h1 := ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))
    have h2 := hf n (Nat.lt_succ_self n)
    linarith

lemma rSum_le_rSum (N : Nat) (f g : Nat → Real) (h : ∀ k, k < N → f k ≤ g k) :
    rSum N f ≤ rSum N g := by
  induction N with
  | zero => simp [rSum]
  | succ n ih =>
    simp only [rSum]
    have h1 := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 := h n (Nat.lt_succ_self n)
    linarith

lemma rSum_eq_zero_iff (N : Nat) (f : Nat → Real) (hf : ∀ k, k < N → 0 ≤ f k) :
    rSum N f = 0 ↔ ∀ k, k < N → f k = 0 := by
  induction N with
  | zero =>
    simp [rSum]
  | succ n ih =>
    constructor
    · intro hsum k hk
      simp only [rSum] at hsum
      have h1 : 0 ≤ rSum n f := rSum_nonneg n f (fun j hj => hf j (Nat.lt_succ_of_lt hj))
      have h2 : 0 ≤ f n := hf n (Nat.lt_succ_self n)
      have hz1 : rSum n f = 0 := by linarith
      have hz2 : f n = 0 := by linarith
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact (ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))).mp hz1 k hlt
      · exact hz2
    · intro h
      simp only [rSum]
      rw [(ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))).mpr (fun j hj => h j (Nat.lt_succ_of_lt hj))]
      rw [h n (Nat.lt_succ_self n)]
      ring

lemma rSum_single_ite {N k : Nat} (hk : k < N) (f : Nat → Real) :
    rSum N (fun n => if n = k then f n else 0) = f k := by
  have h := congrArg Prod.fst (cSum_single_ite hk (fun n => cOfReal (f n)))
  have h1 : (cSum N (fun n => if n = k then cOfReal (f n) else cZero)).1 =
      rSum N (fun n => if n = k then f n else 0) := by
    rw [cSum_fst]
    apply rSum_congr
    intro n _
    by_cases hn : n = k <;> simp [hn, cOfReal, cZero]
  rw [← h1]
  exact h

lemma rSum_shift_succ (N : Nat) (g : Nat → Real) (hg0 : g 0 = 0) (hgN : g N = 0) :
    rSum N (fun n => g (n + 1)) = rSum N g := by
  cases N with
  | zero => simp [rSum]
  | succ m =>
    have hshift : ∀ M, rSum M (fun n => g (n + 1)) + g 0 = rSum (M + 1) g := by
      intro M
      induction M with
      | zero => simp [rSum]
      | succ k ih =>
        change rSum k (fun n => g (n + 1)) + g (k + 1) + g 0 = rSum (k + 1) g + g (k + 1)
        linarith
    have h := hshift m
    simp only [rSum] at *
    linarith

/-! ### Inner Product and Linear Operator Helpers -/

lemma innerN_conj (N : Nat) (ξ η : Nat → Real × Real) :
    cConj (innerN N ξ η) = innerN N η ξ := by
  dsimp [innerN]
  rw [cConj_cSum]
  apply cSum_congr
  intro n _
  simp [cConj_mul, cMul_comm]

lemma innerN_self (N : Nat) (ξ : Nat → Real × Real) :
    innerN N ξ ξ = cOfReal (normSqN N ξ) := by
  dsimp [innerN, normSqN]
  rw [← cSum_ofReal]
  apply cSum_congr
  intro n _
  exact cConj_mul_self (ξ n)

lemma innerN_add_right (N : Nat) (ξ η₁ η₂ : Nat → Real × Real) :
    innerN N ξ (fun n => cAdd (η₁ n) (η₂ n)) = cAdd (innerN N ξ η₁) (innerN N ξ η₂) := by
  dsimp [innerN]
  rw [← cSum_add]
  apply cSum_congr
  intro n _
  exact cMul_add _ _ _

lemma innerN_mul_right (N : Nat) (c : Real × Real) (ξ η : Nat → Real × Real) :
    innerN N ξ (fun n => cMul c (η n)) = cMul c (innerN N ξ η) := by
  dsimp [innerN]
  rw [← cSum_mul_left]
  apply cSum_congr
  intro n _
  rw [cMul_comm (cConj (ξ n)) (cMul c (η n)), cMul_assoc, cMul_comm (η n) (cConj (ξ n))]

lemma innerN_mul_left (N : Nat) (c : Real × Real) (ξ η : Nat → Real × Real) :
    innerN N (fun n => cMul c (ξ n)) η = cMul (cConj c) (innerN N ξ η) := by
  dsimp [innerN]
  rw [← cSum_mul_left]
  apply cSum_congr
  intro n _
  rw [cConj_mul, cMul_assoc]

lemma innerN_smul_right (N : Nat) (r : Real) (ξ η : Nat → Real × Real) :
    innerN N ξ (fun n => cSmul r (η n)) = cSmul r (innerN N ξ η) := by
  rw [cSmul_eq_mul_ofReal]
  have h : (fun n => cSmul r (η n)) = (fun n => cMul (cOfReal r) (η n)) := by
    funext n; exact cSmul_eq_mul_ofReal r (η n)
  rw [h, innerN_mul_right]

lemma innerN_basisE_left {N k : Nat} (hk : k < N) (ξ : Nat → Real × Real) :
    innerN N (basisE k) ξ = ξ k := by
  dsimp [innerN, basisE]
  have h : (fun n => cMul (cConj (if n = k then cOne else cZero)) (ξ n)) =
      (fun n => if n = k then ξ n else cZero) := by
    funext n
    by_cases hn : n = k <;> simp [hn]
  rw [h, cSum_single_ite hk]

lemma innerN_basisE_right {N k : Nat} (hk : k < N) (ξ : Nat → Real × Real) :
    innerN N ξ (basisE k) = cConj (ξ k) := by
  rw [← innerN_conj, innerN_basisE_left hk]

lemma HasSupport_mono {N M : Nat} {ξ : Nat → Real × Real} (hNM : N ≤ M) (hξ : HasSupport N ξ) :
    HasSupport M ξ :=
  fun n hn => hξ n (le_trans hNM hn)

lemma innerN_extend_left {N M : Nat} (hNM : N ≤ M) (ξ η : Nat → Real × Real)
    (hξ : HasSupport N ξ) : innerN M ξ η = innerN N ξ η := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
  induction d with
  | zero => simp
  | succ d ih =>
    have hN : N ≤ N + d := Nat.le_add_right N d
    have hξd : ξ (N + d) = cZero := hξ (N + d) hN
    change cAdd (innerN (N + d) ξ η) (cMul (cConj (ξ (N + d))) (η (N + d))) = innerN N ξ η
    rw [hξd, cConj_zero, cZero_mul, cAdd_zero, ih hN]

lemma innerN_extend_right {N M : Nat} (hNM : N ≤ M) (ξ η : Nat → Real × Real)
    (hη : HasSupport N η) : innerN M ξ η = innerN N ξ η := by
  rw [← innerN_conj, innerN_extend_left hNM η ξ hη, innerN_conj]

lemma normSqN_nonneg (N : Nat) (ξ : Nat → Real × Real) : 0 ≤ normSqN N ξ :=
  rSum_nonneg N _ (fun k _ => cNormSq_nonneg (ξ k))

lemma cauchy_schwarz_innerN (N : Nat) (ξ η : Nat → Real × Real) :
    cNormSq (innerN N ξ η) ≤ normSqN N ξ * normSqN N η := by
  set S := normSqN N η
  set R := normSqN N ξ
  set z := innerN N ξ η
  by_cases hS : S = 0
  · have hη : ∀ k, k < N → η k = cZero := by
      intro k hk
      have h0 := (rSum_eq_zero_iff N (fun n => cNormSq (η n))
        (fun n _ => cNormSq_nonneg (η n))).mp hS k hk
      exact cNormSq_eq_zero.mp h0
    have hz : z = cZero := by
      dsimp [z, innerN]
      rw [← cSum_const_zero N]
      apply cSum_congr
      intro k hk
      rw [hη k hk, cMul_zero]
    rw [hz]
    have hR : 0 ≤ R := normSqN_nonneg N ξ
    have hS0 : 0 ≤ S := normSqN_nonneg N η
    simp only [cNormSq, cZero]
    nlinarith
  · have hSpos : 0 < S := lt_of_le_of_ne (normSqN_nonneg N η) (Ne.symm hS)
    set b := cConj z
    have h0 : 0 ≤ rSum N (fun n => cNormSq (cSub (cSmul S (ξ n)) (cMul b (η n)))) :=
      rSum_nonneg N _ (fun _ _ => cNormSq_nonneg _)
    have hterm : ∀ n, cNormSq (cSub (cSmul S (ξ n)) (cMul b (η n))) =
        S * S * cNormSq (ξ n) - 2 * S * (cMul b (cMul (cConj (ξ n)) (η n))).1 +
          cNormSq b * cNormSq (η n) := by
      intro n
      dsimp [cNormSq, cSub, cSmul, cMul, cConj]
      ring
    have hsum : rSum N (fun n => cNormSq (cSub (cSmul S (ξ n)) (cMul b (η n)))) =
        S * S * R - 2 * S * (cMul b z).1 + cNormSq b * S := by
      rw [rSum_congr (fun n _ => hterm n)]
      rw [rSum_add, rSum_sub, rSum_mul_left, rSum_mul_left, rSum_mul_left]
      have hmid : rSum N (fun n => (cMul b (cMul (cConj (ξ n)) (η n))).1) = (cMul b z).1 := by
        rw [← cSum_fst]
        congr 1
        exact cSum_mul_left N b (fun n => cMul (cConj (ξ n)) (η n))
      rw [hmid]
      rfl
    have hbz : (cMul b z).1 = cNormSq z := by
      dsimp [b]
      rw [cConj_mul_self]
      rfl
    have hnb : cNormSq b = cNormSq z := cNormSq_conj z
    rw [hsum, hbz, hnb] at h0
    have hfac : S * (R * S - cNormSq z) = S * S * R - 2 * S * cNormSq z + cNormSq z * S := by
      ring
    rw [← hfac] at h0
    have hdiff : 0 ≤ R * S - cNormSq z := by
      nlinarith
    linarith

lemma basisE_hasSupport (k : Nat) : HasSupport (k + 1) (basisE k) := by
  intro n hn
  dsimp [basisE]
  have hne : n ≠ k := by omega
  simp [hne]

lemma basisE_normSq (k : Nat) : normSqN (k + 1) (basisE k) = 1 := by
  dsimp [normSqN, basisE]
  have h : (fun n => cNormSq (if n = k then cOne else cZero)) =
      (fun n => if n = k then (1 : Real) else 0) := by
    funext n
    by_cases hn : n = k <;> simp [hn, cNormSq, cOne, cZero]
  rw [h, rSum_single_ite (Nat.lt_succ_self k)]

lemma IsLinearOp_id : IsLinearOp opId := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

lemma IsLinearOp_comp {S T : (Nat → Real × Real) → (Nat → Real × Real)}
    (hS : IsLinearOp S) (hT : IsLinearOp T) : IsLinearOp (opComp S T) := by
  constructor
  · intro ξ η n
    have h1 : T (fun k => cAdd (ξ k) (η k)) = fun k => cAdd (T ξ k) (T η k) := by
      funext k; exact hT.1 ξ η k
    dsimp [opComp]
    rw [h1, hS.1]
  · intro c ξ n
    have h1 : T (fun k => cMul c (ξ k)) = fun k => cMul c (T ξ k) := by
      funext k; exact hT.2 c ξ k
    dsimp [opComp]
    rw [h1, hS.2]

lemma IsAdjointPair_symm {T Ts : (Nat → Real × Real) → (Nat → Real × Real)}
    (h : IsAdjointPair T Ts) : IsAdjointPair Ts T := by
  intro N ξ η hξ hη
  obtain ⟨M, hNM, hTη, hTsξ, heq⟩ := h N η ξ hη hξ
  refine ⟨M, hNM, hTsξ, hTη, ?_⟩
  have hconj := congrArg cConj heq
  rw [innerN_conj, innerN_conj] at hconj
  exact hconj.symm

lemma IsAdjointPair_comp {S Ss T Ts : (Nat → Real × Real) → (Nat → Real × Real)}
    (hS : IsAdjointPair S Ss) (hT : IsAdjointPair T Ts) :
    IsAdjointPair (opComp S T) (opComp Ts Ss) := by
  intro N ξ η hξ hη
  obtain ⟨M1, hNM1, hTξ1, _, _⟩ := hT N ξ η hξ hη
  have hη1 : HasSupport M1 η := HasSupport_mono hNM1 hη
  obtain ⟨M2, hM12, hSTξ2, hSsη2, heq1⟩ := hS M1 (T ξ) η hTξ1 hη1
  have hξ2 : HasSupport M2 ξ := HasSupport_mono (le_trans hNM1 hM12) hξ
  obtain ⟨M3, hM23, _, hTsSsη3, heq2⟩ := hT M2 ξ (Ss η) hξ2 hSsη2
  refine ⟨M3, le_trans (le_trans hNM1 hM12) hM23, HasSupport_mono hM23 hSTξ2, hTsSsη3, ?_⟩
  dsimp [opComp]
  rw [innerN_extend_left hM23 (S (T ξ)) η hSTξ2, heq1,
    ← innerN_extend_left hM23 (T ξ) (Ss η) (HasSupport_mono hM12 hTξ1), heq2]

/-! ### Part 1: Quantum SU_q(2) Irreducible *-Representations -/

lemma part1_chars (q : Real) (hq0 : 0 < q) (hq1 : q < 1) (α γ : Real × Real) :
    IsSUq2Char q α γ ↔ γ = cZero ∧ cNormSq α = 1 := by
  constructor
  · rintro ⟨h1, h2, _, _, _⟩
    rw [cConj_mul_self, cConj_mul_self] at h1
    rw [cMul_conj_self, cConj_mul_self] at h2
    have h1r := congrArg Prod.fst h1
    have h2r := congrArg Prod.fst h2
    simp only [cAdd, cOfReal, cSmul, cOne] at h1r h2r
    have hq2 : 1 - q * q > 0 := by nlinarith
    have hng : cNormSq γ = 0 := by nlinarith
    have hg : γ = cZero := cNormSq_eq_zero.mp hng
    have ha : cNormSq α = 1 := by linarith
    exact ⟨hg, ha⟩
  · rintro ⟨rfl, ha⟩
    dsimp [IsSUq2Char]
    rw [cConj_mul_self, cMul_conj_self, ha]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply Prod.ext <;> simp [cAdd, cMul, cConj, cSmul, cOfReal, cOne, cZero]

lemma one_sub_q_pow_pos (q : Real) (hq0 : 0 < q) (hq1 : q < 1) (n : Nat) :
    0 < 1 - q ^ (2 * (n + 1)) := by
  have hlt : q ^ (2 * (n + 1)) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  linarith

lemma suq2Alpha_linear (q : Real) : IsLinearOp (suq2Alpha q) := by
  constructor
  · intro ξ η n; dsimp [suq2Alpha]; rw [cSmul_add]
  · intro c ξ n; dsimp [suq2Alpha]; rw [cSmul_mul_right]

lemma suq2AlphaStar_linear (q : Real) : IsLinearOp (suq2AlphaStar q) := by
  constructor
  · intro ξ η n
    cases n with
    | zero => simp [suq2AlphaStar, cAdd, cZero]
    | succ n => simp [suq2AlphaStar, cSmul_add]
  · intro c ξ n
    cases n with
    | zero => simp [suq2AlphaStar, cMul, cZero]
    | succ n => simp [suq2AlphaStar, cSmul_mul_right]

lemma suq2Gamma_linear (q : Real) (u : Real × Real) : IsLinearOp (suq2Gamma q u) := by
  constructor
  · intro ξ η n; dsimp [suq2Gamma]; rw [cSmul_add, cMul_add]
  · intro c ξ n; dsimp [suq2Gamma]; apply Prod.ext <;> simp [cMul, cSmul] <;> ring

lemma suq2GammaStar_linear (q : Real) (u : Real × Real) : IsLinearOp (suq2GammaStar q u) := by
  constructor
  · intro ξ η n; dsimp [suq2GammaStar]; rw [cSmul_add, cMul_add]
  · intro c ξ n; dsimp [suq2GammaStar]; apply Prod.ext <;> simp [cMul, cSmul] <;> ring

lemma innerN_suq2AlphaStar (q : Real) (M : Nat) (ξ η : Nat → Real × Real) :
    innerN (M + 1) ξ (suq2AlphaStar q η) =
      cSum M (fun n => cMul (cConj (ξ (n + 1))) (cSmul (Real.sqrt (1 - q ^ (2 * (n + 1)))) (η n))) := by
  induction M with
  | zero =>
    simp [innerN, cSum, suq2AlphaStar]
  | succ m ih =>
    change cAdd (innerN (m + 1) ξ (suq2AlphaStar q η))
        (cMul (cConj (ξ (m + 1))) (suq2AlphaStar q η (m + 1))) = _
    rw [ih]
    rfl

lemma suq2Alpha_adjoint (q : Real) : IsAdjointPair (suq2Alpha q) (suq2AlphaStar q) := by
  intro N ξ η hξ hη
  have hsupA : HasSupport N (suq2Alpha q ξ) := by
    intro n hn
    dsimp [suq2Alpha]
    rw [hξ (n + 1) (by omega), cSmul_zero]
  have hsupAs : HasSupport (N + 1) (suq2AlphaStar q η) := by
    intro n hn
    cases n with
    | zero => omega
    | succ m =>
      dsimp [suq2AlphaStar]
      rw [hη m (by omega), cSmul_zero]
  refine ⟨N + 1, Nat.le_add_right N 1, HasSupport_mono (Nat.le_add_right N 1) hsupA, hsupAs, ?_⟩
  rw [innerN_extend_left (Nat.le_add_right N 1) (suq2Alpha q ξ) η hsupA]
  rw [innerN_suq2AlphaStar]
  dsimp [innerN, suq2Alpha]
  apply cSum_congr
  intro n _
  rw [cConj_smul, cSmul_mul_left, cSmul_mul_right]

lemma suq2Gamma_adjoint (q : Real) (u : Real × Real) :
    IsAdjointPair (suq2Gamma q u) (suq2GammaStar q u) := by
  intro N ξ η hξ hη
  refine ⟨N, le_refl N, ?_, ?_, ?_⟩
  · intro n hn; dsimp [suq2Gamma]; rw [hξ n hn, cSmul_zero, cMul_zero]
  · intro n hn; dsimp [suq2GammaStar]; rw [hη n hn, cSmul_zero, cMul_zero]
  · dsimp [innerN, suq2Gamma, suq2GammaStar]
    apply cSum_congr
    intro n _
    apply Prod.ext <;> simp [cConj, cMul, cSmul] <;> ring

lemma part1_rep (q : Real) (hq0 : 0 < q) (hq1 : q < 1) (u : Real × Real) (hu : cNormSq u = 1) :
    IsSUq2Rep q (suq2Alpha q) (suq2AlphaStar q) (suq2Gamma q u) (suq2GammaStar q u) := by
  have huc : cMul (cConj u) u = cOne := by rw [cConj_mul_self, hu]; rfl
  have hsq : ∀ m, Real.sqrt (1 - q ^ (2 * (m + 1))) * Real.sqrt (1 - q ^ (2 * (m + 1))) =
      1 - q ^ (2 * (m + 1)) := fun m => Real.mul_self_sqrt (one_sub_q_pow_pos q hq0 hq1 m).le
  refine ⟨suq2Alpha_linear q, suq2AlphaStar_linear q, suq2Gamma_linear q u,
    suq2GammaStar_linear q u, suq2Alpha_adjoint q, suq2Gamma_adjoint q u, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ n
    dsimp [opAdd, opComp]
    cases n with
    | zero =>
      dsimp [suq2AlphaStar, suq2GammaStar, suq2Gamma]
      simp only [cZero_add, cSmul_mul_right, cSmul_smul]
      rw [← cMul_assoc, huc, cOne_mul]
      simp [pow_zero]
    | succ m =>
      dsimp [suq2AlphaStar, suq2Alpha, suq2GammaStar, suq2Gamma]
      simp only [cSmul_mul_right, cSmul_smul]
      rw [hsq m, ← cMul_assoc, huc, cOne_mul]
      have hpow : q ^ (m + 1) * q ^ (m + 1) = q ^ (2 * (m + 1)) := by
        rw [← pow_add, two_mul]
      rw [hpow]
      apply Prod.ext <;> simp [cAdd, cSmul] <;> ring
  · intro ξ n
    dsimp [opAdd, opRSmul, opComp, suq2Alpha, suq2AlphaStar, suq2GammaStar, suq2Gamma]
    simp only [cSmul_mul_right, cSmul_smul]
    rw [hsq n, ← cMul_assoc, huc, cOne_mul]
    have hpow : q * q * (q ^ n * q ^ n) = q ^ (2 * (n + 1)) := by
      rw [← pow_add, show q * q = q ^ 2 by ring, ← pow_add, show 2 + (n + n) = 2 * (n + 1) by ring]
    rw [hpow]
    apply Prod.ext <;> simp [cAdd, cSmul] <;> ring
  · intro ξ n
    dsimp [opComp, suq2GammaStar, suq2Gamma]
    apply Prod.ext <;> simp [cConj, cMul, cSmul] <;> ring
  · intro ξ n
    dsimp [opRSmul, opComp, suq2Alpha, suq2Gamma]
    have hp : q ^ (n + 1) = q * q ^ n := pow_succ' q n
    rw [hp]
    apply Prod.ext <;> simp [cMul, cSmul] <;> ring
  · intro ξ n
    dsimp [opRSmul, opComp, suq2Alpha, suq2GammaStar]
    have hp : q ^ (n + 1) = q * q ^ n := pow_succ' q n
    rw [hp]
    apply Prod.ext <;> simp [cMul, cSmul] <;> ring

lemma suq2Gamma_basisE (q : Real) (u : Real × Real) (k : Nat) :
    suq2Gamma q u (basisE k) = fun m => cMul (cSmul (q ^ k) u) (basisE k m) := by
  funext m
  dsimp [suq2Gamma, basisE]
  by_cases hm : m = k
  · subst hm; simp [cSmul_mul_right, cMul_comm]
  · simp [hm]

lemma suq2AlphaStar_basisE (q : Real) (k : Nat) :
    suq2AlphaStar q (basisE k) =
      fun m => cMul (cOfReal (Real.sqrt (1 - q ^ (2 * (k + 1))))) (basisE (k + 1) m) := by
  funext m
  cases m with
  | zero =>
    dsimp [suq2AlphaStar, basisE]
    simp
  | succ j =>
    dsimp [suq2AlphaStar, basisE]
    by_cases hj : j = k
    · subst hj; simp [cSmul_eq_mul_ofReal]
    · have hj1 : j + 1 ≠ k + 1 := by omega
      simp [hj, hj1]

lemma part1_schur (q : Real) (hq0 : 0 < q) (hq1 : q < 1) (u : Real × Real) (hu : cNormSq u = 1)
    (T : (Nat → Real × Real) → (Nat → Real × Real)) (hT : IsLinearOp T)
    (hTa : ∀ ξ n, opComp T (suq2AlphaStar q) ξ n = opComp (suq2AlphaStar q) T ξ n)
    (hTg : ∀ ξ n, opComp T (suq2Gamma q u) ξ n = opComp (suq2Gamma q u) T ξ n) :
    ∃ lam : Real × Real, ∀ k n, T (basisE k) n = cMul lam (basisE k n) := by
  have hu0 : u ≠ cZero := by
    intro h; rw [h] at hu; simp [cNormSq, cZero] at hu
  have hdiag : ∀ k n, n ≠ k → T (basisE k) n = cZero := by
    intro k n hne
    have hcomm := hTg (basisE k) n
    dsimp [opComp] at hcomm
    rw [suq2Gamma_basisE, hT.2] at hcomm
    dsimp [suq2Gamma] at hcomm
    rw [cSmul_mul_right, ← cSmul_mul_left] at hcomm
    have hsub : cMul (cSmul (q ^ k - q ^ n) u) (T (basisE k) n) = cZero := by
      have h1 : cSub (cMul (cSmul (q ^ k) u) (T (basisE k) n))
          (cMul (cSmul (q ^ n) u) (T (basisE k) n)) = cZero := by
        rw [hcomm, cSub_self]
      have h2 : cSub (cSmul (q ^ k) u) (cSmul (q ^ n) u) = cSmul (q ^ k - q ^ n) u := by
        apply Prod.ext <;> simp [cSub, cSmul] <;> ring
      rw [← cSub_mul, h2] at h1
      exact h1
    rcases cMul_eq_zero.mp hsub with hcoef | hval
    · exfalso
      rcases cSmul_eq_zero.mp hcoef with hqeq | huc
      · have hqkn : q ^ k = q ^ n := sub_eq_zero.mp hqeq
        exact hne ((pow_right_strictAnti₀ hq0 hq1).injective hqkn).symm
      · exact hu0 huc
    · exact hval
  have hstep : ∀ k, T (basisE (k + 1)) (k + 1) = T (basisE k) k := by
    intro k
    have hcomm := hTa (basisE k) (k + 1)
    dsimp [opComp] at hcomm
    rw [suq2AlphaStar_basisE, hT.2] at hcomm
    dsimp [suq2AlphaStar] at hcomm
    rw [cSmul_eq_mul_ofReal] at hcomm
    have hsub : cMul (cOfReal (Real.sqrt (1 - q ^ (2 * (k + 1)))))
        (cSub (T (basisE (k + 1)) (k + 1)) (T (basisE k) k)) = cZero := by
      rw [cMul_sub, hcomm, cSub_self]
    rcases cMul_eq_zero.mp hsub with hs | hd
    · exfalso
      have hs0 : Real.sqrt (1 - q ^ (2 * (k + 1))) = 0 := congrArg Prod.fst hs
      have hspos : 0 < Real.sqrt (1 - q ^ (2 * (k + 1))) :=
        Real.sqrt_pos.mpr (one_sub_q_pow_pos q hq0 hq1 k)
      linarith
    · have h1 := congrArg Prod.fst hd
      have h2 := congrArg Prod.snd hd
      apply Prod.ext <;> simp [cSub, cZero] at h1 h2 ⊢ <;> linarith
  have hconst : ∀ k, T (basisE k) k = T (basisE 0) 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hstep k, ih]
  refine ⟨T (basisE 0) 0, ?_⟩
  intro k n
  by_cases hn : n = k
  · subst hn; simp [basisE, hconst n]
  · simp [basisE, hn, hdiag k n hn]

lemma part1_inequiv (q : Real) (hq0 : 0 < q) (hq1 : q < 1)
    (u v : Real × Real) (hu : cNormSq u = 1) (hv : cNormSq v = 1) (huv : u ≠ v)
    (T : (Nat → Real × Real) → (Nat → Real × Real)) (hT : IsLinearOp T)
    (_hTa : ∀ ξ n, opComp T (suq2AlphaStar q) ξ n = opComp (suq2AlphaStar q) T ξ n)
    (hTg : ∀ ξ n, opComp T (suq2Gamma q u) ξ n = opComp (suq2Gamma q v) T ξ n)
    (k n : Nat) : T (basisE k) n = cZero := by
  have hcomm := hTg (basisE k) n
  dsimp [opComp] at hcomm
  rw [suq2Gamma_basisE, hT.2] at hcomm
  dsimp [suq2Gamma] at hcomm
  rw [cSmul_mul_right, ← cSmul_mul_left] at hcomm
  have hsub : cMul (cSub (cSmul (q ^ k) u) (cSmul (q ^ n) v)) (T (basisE k) n) = cZero := by
    rw [cSub_mul, hcomm, cSub_self]
  rcases cMul_eq_zero.mp hsub with hcoef | hval
  · exfalso
    have heq : cSmul (q ^ k) u = cSmul (q ^ n) v := by
      have h1 := congrArg Prod.fst hcoef
      have h2 := congrArg Prod.snd hcoef
      apply Prod.ext <;> simp [cSub, cZero] at h1 h2 ⊢ <;> linarith
    have hns := congrArg cNormSq heq
    rw [cNormSq_smul, cNormSq_smul, hu, hv] at hns
    have hqk : 0 < q ^ k := pow_pos hq0 k
    have hqn : 0 < q ^ n := pow_pos hq0 n
    have hqeq : q ^ k = q ^ n := by nlinarith
    have hkn : k = n := (pow_right_strictAnti₀ hq0 hq1).injective hqeq
    subst hkn
    have hsubuv : cSmul (q ^ k) (cSub u v) = cZero := by
      rw [cSmul_sub, heq, cSub_self]
    rcases cSmul_eq_zero.mp hsubuv with hqk0 | huv0
    · linarith
    · apply huv
      have h1 := congrArg Prod.fst huv0
      have h2 := congrArg Prod.snd huv0
      apply Prod.ext <;> simp [cSub, cZero] at h1 h2 ⊢ <;> linarith
  · exact hval

/-! ### Part 2: Standard Podleś Sphere S²_q -/

lemma op_cSub_linear (T : (Nat → Real × Real) → (Nat → Real × Real)) (hT : IsLinearOp T)
    (ξ η : Nat → Real × Real) (n : Nat) :
    T (fun k => cSub (ξ k) (η k)) n = cSub (T ξ n) (T η n) := by
  have h : (fun k => cSub (ξ k) (η k)) = (fun k => cAdd (ξ k) (cMul (cOfReal (-1)) (η k))) := by
    funext k
    rw [cSub_eq_add_smul, cSmul_eq_mul_ofReal]
  rw [h, hT.1, hT.2, ← cSmul_eq_mul_ofReal, ← cSub_eq_add_smul]

lemma op_cSmul_linear (T : (Nat → Real × Real) → (Nat → Real × Real)) (hT : IsLinearOp T)
    (r : Real) (ξ : Nat → Real × Real) (n : Nat) :
    T (fun k => cSmul r (ξ k)) n = cSmul r (T ξ n) := by
  have h : (fun k => cSmul r (ξ k)) = (fun k => cMul (cOfReal r) (ξ k)) := by
    funext k; exact cSmul_eq_mul_ofReal r (ξ k)
  rw [h, hT.2, ← cSmul_eq_mul_ofReal]

lemma part2_embed (q : Real) (_hq0 : 0 < q) (_hq1 : q < 1)
    (α αs γ γs : (Nat → Real × Real) → (Nat → Real × Real))
    (hrep : IsSUq2Rep q α αs γ γs) :
    IsPodlesRep q (podlesA γ γs) (podlesB α γs) (podlesBs αs γ) := by
  rcases hrep with ⟨hα, hαs, hγ, hγs, hα_adj, hγ_adj, h1, h2, h3, h4, h5⟩
  have hA_lin : IsLinearOp (podlesA γ γs) := IsLinearOp_comp hγs hγ
  have hB_lin : IsLinearOp (podlesB α γs) := IsLinearOp_comp hα hγs
  have hBs_lin : IsLinearOp (podlesBs αs γ) := IsLinearOp_comp hγ hαs
  have hA_adj : IsAdjointPair (podlesA γ γs) (podlesA γ γs) :=
    IsAdjointPair_comp (IsAdjointPair_symm hγ_adj) hγ_adj
  have hB_adj : IsAdjointPair (podlesB α γs) (podlesBs αs γ) :=
    IsAdjointPair_comp hα_adj (IsAdjointPair_symm hγ_adj)
  refine ⟨hA_lin, hB_lin, hBs_lin, hA_adj, hB_adj, ?_, ?_, ?_⟩
  · intro ξ n
    dsimp [opComp, opRSmul, podlesB, podlesA]
    have h3fun : γs (γ ξ) = γ (γs ξ) := funext (h3 ξ)
    rw [h3fun]
    have hs1 := h5 (γ (γs ξ)) n
    dsimp [opComp, opRSmul] at hs1
    rw [hs1]
    have h4fun : α (γ (γs ξ)) = fun m => cSmul q (γ (α (γs ξ)) m) :=
      funext (fun m => h4 (γs ξ) m)
    rw [h4fun, op_cSmul_linear γs hγs, cSmul_smul]
  · intro ξ n
    dsimp [opComp, podlesBs, podlesB, podlesA]
    have hsub : αs (α (γs ξ)) = fun m => cSub (γs ξ m) (γs (γ (γs ξ)) m) := by
      funext m
      exact cAdd_eq_imp_eq_sub (h1 (γs ξ) m)
    rw [hsub, op_cSub_linear γ hγ]
    have h3a : γ (γs ξ) n = γs (γ ξ) n := (h3 ξ n).symm
    have h3b : γ (γs (γ (γs ξ))) n = γs (γ (γs (γ ξ))) n := by
      have h3fun : γs ξ = fun m => γs ξ m := rfl
      have hc1 : γ (γs (γ (γs ξ))) n = γs (γ (γ (γs ξ))) n := (h3 (γ (γs ξ)) n).symm
      have hc2 : γ (γs ξ) = γs (γ ξ) := funext (fun m => (h3 ξ m).symm)
      rw [hc1, hc2]
    rw [h3a, h3b]
  · intro ξ n
    dsimp [opComp, podlesB, podlesBs, podlesA]
    have hs1 := h5 (γ (αs ξ)) n
    dsimp [opComp, opRSmul] at hs1
    rw [hs1]
    have h4fun : α (γ (αs ξ)) = fun m => cSmul q (γ (α (αs ξ)) m) :=
      funext (fun m => h4 (αs ξ) m)
    rw [h4fun, op_cSmul_linear γs hγs, cSmul_smul]
    have hsub : α (αs ξ) = fun m => cSub (ξ m) (cSmul (q * q) (γs (γ ξ) m)) := by
      funext m
      exact cAdd_eq_imp_eq_sub (h2 ξ m)
    have hsub' : γs (γ (α (αs ξ))) n =
        cSub (γs (γ ξ) n) (cSmul (q * q) (γs (γ (γs (γ ξ))) n)) := by
      have hlin := IsLinearOp_comp hγs hγ
      rw [hsub]
      change opComp γs γ (fun m => cSub (ξ m) (cSmul (q * q) (γs (γ ξ) m))) n = _
      rw [op_cSub_linear _ hlin, op_cSmul_linear _ hlin]
      rfl
    rw [hsub', cSmul_sub, cSmul_smul]
    have hq4 : q * q * (q * q) = q * q * q * q := by ring
    rw [hq4]

lemma part2_chars (q : Real) (hq0 : 0 < q) (hq1 : q < 1) (A B : Real × Real) :
    IsPodlesChar q A B ↔ A = cZero ∧ B = cZero := by
  constructor
  · rintro ⟨_, hBA, hBB1, hBB2⟩
    have hBA' : cMul (cOfReal (1 - q * q)) (cMul B A) = cZero := by
      rw [← cSmul_eq_mul_ofReal]
      have hsub : cSmul (1 - q * q) (cMul B A) = cSub (cMul B A) (cSmul (q * q) (cMul A B)) := by
        rw [cMul_comm A B]
        apply Prod.ext <;> simp [cSmul, cSub] <;> ring
      rw [hsub, hBA, cSub_self]
    have h1q : 1 - q * q ≠ 0 := by nlinarith
    rcases cMul_eq_zero.mp hBA' with h1q0 | hmul0
    · exfalso; exact h1q (congrArg Prod.fst h1q0)
    · rcases cMul_eq_zero.mp hmul0 with hB0 | hA0
      · rw [hB0, cConj_zero, cZero_mul] at hBB1
        rw [hB0, cZero_mul] at hBB2
        have hAA : cMul A A = A := by
          have h1 := congrArg Prod.fst hBB1.symm
          have h2 := congrArg Prod.snd hBB1.symm
          apply Prod.ext <;> simp [cSub, cZero] at h1 h2 ⊢ <;> linarith
        rw [hAA] at hBB2
        have hqA : cSmul (q * q - q * q * q * q) A = cZero := by
          have hsub : cSmul (q * q - q * q * q * q) A =
              cSub (cSmul (q * q) A) (cSmul (q * q * q * q) A) := by
            apply Prod.ext <;> simp [cSmul, cSub] <;> ring
          rw [hsub, ← hBB2]
        rcases cSmul_eq_zero.mp hqA with hqeq | hA0
        · exfalso
          have hq2 : 0 < q * q := mul_pos hq0 hq0
          have h1q2 : 0 < 1 - q * q := by nlinarith
          nlinarith
        · exact ⟨hA0, hB0⟩
      · rw [hA0, cMul_zero, cSub_self, cConj_mul_self] at hBB1
        have hBn : cNormSq B = 0 := by
          have h := congrArg Prod.fst hBB1.symm
          simpa [cOfReal, cZero] using h.symm
        exact ⟨hA0, cNormSq_eq_zero.mp hBn⟩
  · rintro ⟨rfl, rfl⟩
    dsimp [IsPodlesChar]
    refine ⟨cConj_zero, ?_, ?_, ?_⟩ <;> apply Prod.ext <;> simp [cMul, cSmul, cSub, cConj, cZero]

lemma part2_unitary_inner (u : Real × Real) (hu : cNormSq u = 1)
    (N : Nat) (ξ η : Nat → Real × Real) :
    innerN N (diagUnitary u ξ) (diagUnitary u η) = innerN N ξ η := by
  dsimp [innerN, diagUnitary]
  apply cSum_congr
  intro n _
  rw [cConj_mul, cMul_assoc, cMul_comm (cConj (ξ n)) (cMul (cPow u n) (η n)),
    cMul_assoc (cPow u n) (η n) (cConj (ξ n)), ← cMul_assoc (cConj (cPow u n)) (cPow u n),
    cConj_mul_self, cNormSq_cPow u hu n]
  apply Prod.ext <;> simp [cOfReal, cMul, cOne] <;> ring

lemma part2_unitary_inv (u : Real × Real) (hu : cNormSq u = 1)
    (ξ : Nat → Real × Real) (n : Nat) :
    diagUnitary (cConj u) (diagUnitary u ξ) n = ξ n := by
  dsimp [diagUnitary]
  have huc : cMul (cConj u) u = cOne := by
    rw [cConj_mul_self, hu]; rfl
  rw [← cMul_assoc, cMul_cPow, huc, cPow_one, cOne_mul]

lemma part2_unitary_A (q : Real) (u : Real × Real) (hu : cNormSq u = 1)
    (ξ : Nat → Real × Real) (n : Nat) :
    opComp (diagUnitary (cConj u))
        (opComp (podlesA (suq2Gamma q u) (suq2GammaStar q u)) (diagUnitary u)) ξ n =
      podlesPiA q ξ n := by
  have huc : cMul (cConj u) u = cOne := by rw [cConj_mul_self, hu]; rfl
  have hpow : ∀ m, cMul (cPow (cConj u) m) (cPow u m) = cOne := fun m => by
    rw [cMul_cPow, huc, cPow_one]
  dsimp [opComp, diagUnitary, podlesA, podlesPiA, suq2GammaStar, suq2Gamma]
  simp only [cSmul_mul_right, cConj_one, cOne_mul]
  rw [← cMul_assoc (cConj u) u, huc, cOne_mul, ← cMul_assoc (cPow (cConj u) n) (cPow u n),
    hpow n, cOne_mul]

lemma part2_unitary_B (q : Real) (u : Real × Real) (hu : cNormSq u = 1)
    (ξ : Nat → Real × Real) (n : Nat) :
    opComp (diagUnitary (cConj u))
        (opComp (podlesB (suq2Alpha q) (suq2GammaStar q u)) (diagUnitary u)) ξ n =
      podlesPiB q ξ n := by
  have huc : cMul (cConj u) u = cOne := by rw [cConj_mul_self, hu]; rfl
  have hpow : ∀ m, cMul (cPow (cConj u) m) (cPow u m) = cOne := fun m => by
    rw [cMul_cPow, huc, cPow_one]
  dsimp [opComp, diagUnitary, podlesB, podlesPiB, suq2Alpha, suq2GammaStar]
  simp only [cSmul_mul_right, cConj_one, cOne_mul]
  rw [← cMul_assoc (cPow (cConj u) n) (cConj u)]
  have hc : cMul (cPow (cConj u) n) (cConj u) = cPow (cConj u) (n + 1) := rfl
  rw [hc, ← cMul_assoc (cPow (cConj u) (n + 1)) (cPow u (n + 1)), hpow (n + 1), cOne_mul]

lemma part2_unitary_Bs (q : Real) (u : Real × Real) (hu : cNormSq u = 1)
    (ξ : Nat → Real × Real) (n : Nat) :
    opComp (diagUnitary (cConj u))
        (opComp (podlesBs (suq2AlphaStar q) (suq2Gamma q u)) (diagUnitary u)) ξ n =
      podlesPiBs q ξ n := by
  have huc : cMul (cConj u) u = cOne := by rw [cConj_mul_self, hu]; rfl
  have hpow : ∀ m, cMul (cPow (cConj u) m) (cPow u m) = cOne := fun m => by
    rw [cMul_cPow, huc, cPow_one]
  dsimp [opComp, diagUnitary, podlesBs, podlesPiBs, suq2Gamma]
  cases n with
  | zero =>
    simp [suq2AlphaStar]
  | succ m =>
    dsimp [suq2AlphaStar, diagUnitary]
    simp only [cSmul_mul_right, cOne_mul]
    rw [← cMul_assoc u (cPow u m), cMul_comm u (cPow u m)]
    change cSmul (q ^ (m + 1)) (cSmul (Real.sqrt (1 - q ^ (2 * (m + 1))))
        (cMul (cPow (cConj u) (m + 1)) (cMul (cPow u (m + 1)) (ξ m)))) =
      cSmul (q ^ (m + 1)) (cSmul (Real.sqrt (1 - q ^ (2 * (m + 1)))) (ξ m))
    rw [← cMul_assoc, hpow (m + 1), cOne_mul]

lemma podlesPiA_basisE (q : Real) (k : Nat) :
    podlesPiA q (basisE k) = fun m => cMul (cOfReal (q ^ (2 * k))) (basisE k m) := by
  funext m
  dsimp [podlesPiA, podlesA, opComp, suq2GammaStar, suq2Gamma, basisE]
  by_cases hm : m = k
  · subst hm
    rw [cConj_one, cOne_mul, cOne_mul, cSmul_smul, ← pow_add, two_mul, ← cSmul_eq_mul_ofReal]
  · simp [hm]

lemma podlesPiBs_basisE (q : Real) (k : Nat) :
    podlesPiBs q (basisE k) =
      fun m => cMul (cOfReal (q ^ (k + 1) * Real.sqrt (1 - q ^ (2 * (k + 1))))) (basisE (k + 1) m) := by
  funext m
  cases m with
  | zero =>
    dsimp [podlesPiBs, podlesBs, opComp, suq2Gamma, suq2AlphaStar, basisE]
    simp
  | succ j =>
    dsimp [podlesPiBs, podlesBs, opComp, suq2Gamma, suq2AlphaStar, basisE]
    by_cases hj : j = k
    · subst hj
      simp [cMul, cSmul, cOfReal, cOne]
    · have hj1 : j + 1 ≠ k + 1 := by omega
      simp [hj, hj1]

lemma part2_schur (q : Real) (hq0 : 0 < q) (hq1 : q < 1)
    (T : (Nat → Real × Real) → (Nat → Real × Real)) (hT : IsLinearOp T)
    (hTA : ∀ ξ n, opComp T (podlesPiA q) ξ n = opComp (podlesPiA q) T ξ n)
    (hTBs : ∀ ξ n, opComp T (podlesPiBs q) ξ n = opComp (podlesPiBs q) T ξ n) :
    ∃ lam : Real × Real, ∀ k n, T (basisE k) n = cMul lam (basisE k n) := by
  have hq2_0 : 0 < q ^ 2 := pow_pos hq0 2
  have hq2_1 : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hdiag : ∀ k n, n ≠ k → T (basisE k) n = cZero := by
    intro k n hne
    have hcomm := hTA (basisE k) n
    dsimp [opComp] at hcomm
    rw [podlesPiA_basisE, hT.2] at hcomm
    dsimp [podlesPiA, podlesA, opComp, suq2GammaStar, suq2Gamma] at hcomm
    have hsub : cMul (cOfReal (q ^ (2 * k) - q ^ (2 * n))) (T (basisE k) n) = cZero := by
      have h1 : cMul (cOfReal (q ^ (2 * k))) (T (basisE k) n) =
          cMul (cOfReal (q ^ (2 * n))) (T (basisE k) n) := by
        rw [hcomm, cConj_one, cOne_mul, cOne_mul, cSmul_smul, ← pow_add, two_mul, ← cSmul_eq_mul_ofReal]
      have h2 : cOfReal (q ^ (2 * k) - q ^ (2 * n)) =
          cSub (cOfReal (q ^ (2 * k))) (cOfReal (q ^ (2 * n))) := by
        apply Prod.ext <;> simp [cOfReal, cSub]
      rw [h2, cSub_mul, h1, cSub_self]
    rcases cMul_eq_zero.mp hsub with hqeq | hval
    · exfalso
      have hqkn : (q ^ 2) ^ k = (q ^ 2) ^ n := by
        have h0 := congrArg Prod.fst hqeq
        simp [cOfReal, cZero] at h0
        have hpowk : (q ^ 2) ^ k = q ^ (2 * k) := by rw [← pow_mul]
        have hpozn : (q ^ 2) ^ n = q ^ (2 * n) := by rw [← pow_mul]
        linarith
      exact hne ((pow_right_strictAnti₀ hq2_0 hq2_1).injective hqkn).symm
    · exact hval
  have hstep : ∀ k, T (basisE (k + 1)) (k + 1) = T (basisE k) k := by
    intro k
    have hcomm := hTBs (basisE k) (k + 1)
    dsimp [opComp] at hcomm
    rw [podlesPiBs_basisE, hT.2] at hcomm
    dsimp [podlesPiBs, podlesBs, opComp, suq2Gamma, suq2AlphaStar] at hcomm
    have hR : cMul cOne (cSmul (q ^ (k + 1))
        (cSmul (Real.sqrt (1 - q ^ (2 * (k + 1)))) (T (basisE k) k))) =
        cMul (cOfReal (q ^ (k + 1) * Real.sqrt (1 - q ^ (2 * (k + 1))))) (T (basisE k) k) := by
      apply Prod.ext <;> simp [cMul, cOne, cSmul, cOfReal] <;> ring
    rw [hR] at hcomm
    have hsub : cMul (cOfReal (q ^ (k + 1) * Real.sqrt (1 - q ^ (2 * (k + 1)))))
        (cSub (T (basisE (k + 1)) (k + 1)) (T (basisE k) k)) = cZero := by
      rw [cMul_sub, hcomm, cSub_self]
    rcases cMul_eq_zero.mp hsub with hs | hd
    · exfalso
      have hs0 : q ^ (k + 1) * Real.sqrt (1 - q ^ (2 * (k + 1))) = 0 := congrArg Prod.fst hs
      have hp1 : 0 < q ^ (k + 1) := pow_pos hq0 (k + 1)
      have hp2 : 0 < Real.sqrt (1 - q ^ (2 * (k + 1))) :=
        Real.sqrt_pos.mpr (one_sub_q_pow_pos q hq0 hq1 k)
      have hp : 0 < q ^ (k + 1) * Real.sqrt (1 - q ^ (2 * (k + 1))) := mul_pos hp1 hp2
      linarith
    · have h1 := congrArg Prod.fst hd
      have h2 := congrArg Prod.snd hd
      apply Prod.ext <;> simp [cSub, cZero] at h1 h2 ⊢ <;> linarith
  have hconst : ∀ k, T (basisE k) k = T (basisE 0) 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hstep k, ih]
  refine ⟨T (basisE 0) 0, ?_⟩
  intro k n
  by_cases hn : n = k
  · subst hn; simp [basisE, hconst n]
  · simp [basisE, hn, hdiag k n hn]

lemma part2_main (q : Real) (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ α αs γ γs, IsSUq2Rep q α αs γ γs →
      IsPodlesRep q (podlesA γ γs) (podlesB α γs) (podlesBs αs γ)) ∧
    (∀ A B : Real × Real, IsPodlesChar q A B ↔ A = cZero ∧ B = cZero) ∧
    IsPodlesRep q (podlesPiA q) (podlesPiB q) (podlesPiBs q) ∧
    (∀ u : Real × Real, cNormSq u = 1 →
      (∀ N ξ η, innerN N (diagUnitary u ξ) (diagUnitary u η) = innerN N ξ η) ∧
      (∀ ξ n, diagUnitary (cConj u) (diagUnitary u ξ) n = ξ n) ∧
      (∀ ξ n, opComp (diagUnitary (cConj u))
          (opComp (podlesA (suq2Gamma q u) (suq2GammaStar q u)) (diagUnitary u)) ξ n =
        podlesPiA q ξ n) ∧
      (∀ ξ n, opComp (diagUnitary (cConj u))
          (opComp (podlesB (suq2Alpha q) (suq2GammaStar q u)) (diagUnitary u)) ξ n =
        podlesPiB q ξ n) ∧
      (∀ ξ n, opComp (diagUnitary (cConj u))
          (opComp (podlesBs (suq2AlphaStar q) (suq2Gamma q u)) (diagUnitary u)) ξ n =
        podlesPiBs q ξ n)) ∧
    (∀ T : (Nat → Real × Real) → (Nat → Real × Real),
      IsLinearOp T →
      (∀ ξ n, opComp T (podlesPiA q) ξ n = opComp (podlesPiA q) T ξ n) →
      (∀ ξ n, opComp T (podlesPiBs q) ξ n = opComp (podlesPiBs q) T ξ n) →
      ∃ lam : Real × Real, ∀ k n, T (basisE k) n = cMul lam (basisE k n)) :=
  ⟨part2_embed q hq0 hq1,
   part2_chars q hq0 hq1,
   part2_embed q hq0 hq1 _ _ _ _ (part1_rep q hq0 hq1 cOne cNormSq_one),
   fun u hu => ⟨part2_unitary_inner u hu, part2_unitary_inv u hu,
     part2_unitary_A q u hu, part2_unitary_B q u hu, part2_unitary_Bs q u hu⟩,
   part2_schur q hq0 hq1⟩

/-! ### Part 3: Vector States, Moment Bounds & Projective Uniqueness -/

lemma podlesPiA_eval (q : Real) (ξ : Nat → Real × Real) (n : Nat) :
    podlesPiA q ξ n = cSmul (q ^ (2 * n)) (ξ n) := by
  dsimp [podlesPiA, podlesA, opComp, suq2GammaStar, suq2Gamma]
  rw [cConj_one, cOne_mul, cOne_mul, cSmul_smul, ← pow_add, two_mul]

lemma opPow_podlesPiA_eval (q : Real) (k : Nat) (ξ : Nat → Real × Real) (n : Nat) :
    opPow (podlesPiA q) k ξ n = cSmul ((q ^ (2 * n)) ^ k) (ξ n) := by
  induction k generalizing ξ with
  | zero =>
    simp [opPow, opId]
  | succ k ih =>
    dsimp [opPow, opComp]
    rw [ih (podlesPiA q ξ), podlesPiA_eval, cSmul_smul, pow_succ]

lemma part3a_main (q : Real) (hq0 : 0 < q) (hq1 : q < 1)
    (N : Nat) (v : Nat → Real × Real) (hv_sup : HasSupport N v) (hv_norm : normSqN N v = 1) :
    vecState N v opId = cOne ∧
    (∀ k : Nat, vecState N v (opPow (podlesPiA q) k) =
      cOfReal (rSum N (fun n => cNormSq (v n) * (q ^ (2 * n)) ^ k))) ∧
    (0 ≤ (vecState N v (podlesPiA q)).1 ∧ (vecState N v (podlesPiA q)).1 ≤ 1) ∧
    (∀ k : Nat, (vecState N v (opPow (podlesPiA q) (k + 1))).1 ≤
      (vecState N v (opPow (podlesPiA q) k)).1) ∧
    cNormSq (vecState N v (podlesPiB q)) ≤
      (vecState N v (podlesPiA q)).1 -
        (vecState N v (opComp (podlesPiA q) (podlesPiA q))).1 := by
  have hv_id : vecState N v opId = cOne := by
    dsimp [vecState, opId]
    rw [innerN_self, hv_norm]
    rfl
  have hv_pow : ∀ k : Nat, vecState N v (opPow (podlesPiA q) k) =
      cOfReal (rSum N (fun n => cNormSq (v n) * (q ^ (2 * n)) ^ k)) := by
    intro k
    dsimp [vecState, innerN]
    rw [← cSum_ofReal]
    apply cSum_congr
    intro n _
    rw [opPow_podlesPiA_eval, cSmul_mul_right, cConj_mul_self, cSmul_eq_mul_ofReal, ← cOfReal_mul]
    congr 1
    ring
  have hv_A : vecState N v (podlesPiA q) =
      cOfReal (rSum N (fun n => cNormSq (v n) * q ^ (2 * n))) := by
    have hv1 := hv_pow 1
    have hpod : opPow (podlesPiA q) 1 = podlesPiA q := rfl
    rw [hpod] at hv1
    simpa using hv1
  have hA_bounds : 0 ≤ (vecState N v (podlesPiA q)).1 ∧ (vecState N v (podlesPiA q)).1 ≤ 1 := by
    rw [hv_A]
    dsimp [cOfReal]
    constructor
    · apply rSum_nonneg
      intro n _
      exact mul_nonneg (cNormSq_nonneg _) (pow_nonneg hq0.le _)
    · rw [← hv_norm]
      apply rSum_le_rSum
      intro n _
      have hq2n : q ^ (2 * n) ≤ 1 := pow_le_one₀ hq0.le hq1.le
      nlinarith [cNormSq_nonneg (v n)]
  have hmono : ∀ k : Nat, (vecState N v (opPow (podlesPiA q) (k + 1))).1 ≤
      (vecState N v (opPow (podlesPiA q) k)).1 := by
    intro k
    rw [hv_pow (k + 1), hv_pow k]
    dsimp [cOfReal]
    apply rSum_le_rSum
    intro n _
    have hq2n : q ^ (2 * n) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hq2n0 : 0 ≤ q ^ (2 * n) := pow_nonneg hq0.le _
    have hqk0 : 0 ≤ (q ^ (2 * n)) ^ k := pow_nonneg hq2n0 k
    have hv0 : 0 ≤ cNormSq (v n) := cNormSq_nonneg (v n)
    rw [pow_succ, ← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg hv0 hqk0) hq2n
  have hcs : cNormSq (vecState N v (podlesPiB q)) ≤
      (vecState N v (podlesPiA q)).1 -
        (vecState N v (opComp (podlesPiA q) (podlesPiA q))).1 := by
    have hcs1 := cauchy_schwarz_innerN N v (podlesPiB q v)
    rw [hv_norm, one_mul] at hcs1
    have hnormB : normSqN N (podlesPiB q v) =
        rSum N (fun n => (1 - q ^ (2 * (n + 1))) * q ^ (2 * (n + 1)) * cNormSq (v (n + 1))) := by
      dsimp [normSqN, podlesPiB, podlesB, opComp, suq2Alpha, suq2GammaStar]
      apply rSum_congr
      intro n _
      rw [cConj_one, cOne_mul, cSmul_smul, cNormSq_smul]
      have hs : Real.sqrt (1 - q ^ (2 * (n + 1))) * q ^ (n + 1) *
          (Real.sqrt (1 - q ^ (2 * (n + 1))) * q ^ (n + 1)) =
          (1 - q ^ (2 * (n + 1))) * q ^ (2 * (n + 1)) := by
        calc
          Real.sqrt (1 - q ^ (2 * (n + 1))) * q ^ (n + 1) *
              (Real.sqrt (1 - q ^ (2 * (n + 1))) * q ^ (n + 1))
              = (Real.sqrt (1 - q ^ (2 * (n + 1))) * Real.sqrt (1 - q ^ (2 * (n + 1)))) *
                  (q ^ (n + 1) * q ^ (n + 1)) := by ring
          _ = (1 - q ^ (2 * (n + 1))) * q ^ (2 * (n + 1)) := by
            rw [Real.mul_self_sqrt (one_sub_q_pow_pos q hq0 hq1 n).le]
            ring
      rw [hs]
    have hshift := rSum_shift_succ N
      (fun n => (1 - q ^ (2 * n)) * q ^ (2 * n) * cNormSq (v n))
      (by simp)
      (by rw [hv_sup N (le_refl N)]; simp [cNormSq, cZero])
    have hA2 : opComp (podlesPiA q) (podlesPiA q) = opPow (podlesPiA q) 2 := rfl
    rw [hA2, hv_A, hv_pow 2]
    dsimp [cOfReal]
    rw [← rSum_sub]
    have heq_sum : normSqN N (podlesPiB q v) =
        rSum N (fun n => cNormSq (v n) * q ^ (2 * n) - cNormSq (v n) * (q ^ (2 * n)) ^ 2) := by
      rw [hnormB, hshift]
      apply rSum_congr
      intro n _
      ring
    rw [← heq_sum]
    exact hcs1
  exact ⟨hv_id, hv_pow, hA_bounds, hmono, hcs⟩

lemma part3b_main (N : Nat) (v w : Nat → Real × Real)
    (hv_sup : HasSupport N v) (hw_sup : HasSupport N w)
    (hv_norm : normSqN N v = 1) (hw_norm : normSqN N w = 1) :
    (∀ a b, HasSupport N a → HasSupport N b →
      vecState N v (rankOneOp N a b) = vecState N w (rankOneOp N a b)) ↔
    (∃ ζ : Real × Real, cNormSq ζ = 1 ∧ ∀ n, w n = cMul ζ (v n)) := by
  have hrank : ∀ u a b, vecState N u (rankOneOp N a b) = cMul (innerN N b u) (innerN N u a) := by
    intro u a b
    dsimp [vecState, rankOneOp]
    exact innerN_mul_right N (innerN N b u) u a
  constructor
  · intro h
    have hex : ∃ k, k < N ∧ v k ≠ cZero := by
      by_contra hnone
      push_neg at hnone
      have h0 : normSqN N v = 0 := by
        dsimp [normSqN]
        rw [rSum_eq_zero_iff N _ (fun _ _ => cNormSq_nonneg _)]
        intro k hk
        rw [hnone k hk]
        simp [cNormSq, cZero]
      linarith
    rcases hex with ⟨k, hkN, hvk0⟩
    have hvk_norm : 0 < cNormSq (v k) :=
      lt_of_le_of_ne (cNormSq_nonneg _) (fun h0 => hvk0 (cNormSq_eq_zero.mp h0.symm))
    have hbasis : ∀ i j, i < N → j < N →
        cMul (v j) (cConj (v i)) = cMul (w j) (cConj (w i)) := by
      intro i j hi hj
      have hij := h (basisE i) (basisE j)
        (fun n hn => by dsimp [basisE]; simp [show n ≠ i by omega])
        (fun n hn => by dsimp [basisE]; simp [show n ≠ j by omega])
      rw [hrank, hrank, innerN_basisE_left hj, innerN_basisE_right hi,
        innerN_basisE_left hj, innerN_basisE_right hi] at hij
      exact hij
    have hkk := hbasis k k hkN hkN
    rw [cMul_conj_self, cMul_conj_self] at hkk
    have hwk_norm : cNormSq (w k) = cNormSq (v k) := (congrArg Prod.fst hkk).symm
    set ζ := cSmul (1 / cNormSq (v k)) (cMul (w k) (cConj (v k)))
    refine ⟨ζ, ?_, ?_⟩
    · dsimp [ζ]
      rw [cNormSq_smul, cNormSq_mul, cNormSq_conj, hwk_norm]
      field_simp [hvk_norm.ne']
    · intro n
      by_cases hn : n < N
      · have hnk := hbasis k n hkN hn
        have hcalc : cMul ζ (v n) =
            cSmul (1 / cNormSq (v k)) (cMul (w k) (cMul (v n) (cConj (v k)))) := by
          dsimp [ζ]
          rw [cSmul_mul_left, cMul_assoc, cMul_comm (cConj (v k)) (v n)]
        rw [hcalc, hnk, ← cMul_assoc, cMul_comm (w k) (w n), cMul_assoc (w n) (w k) (cConj (w k)),
          cMul_conj_self, hwk_norm]
        apply Prod.ext <;> simp [cSmul, cMul, cOfReal] <;> field_simp [hvk_norm.ne']
      · have hle : N ≤ n := Nat.le_of_not_lt hn
        rw [hv_sup n hle, hw_sup n hle, cMul_zero]
  · rintro ⟨ζ, hζ, hw⟩ a b _ _
    have hwfun : w = fun n => cMul ζ (v n) := funext hw
    rw [hrank, hrank, hwfun, innerN_mul_right, innerN_mul_left,
      cMul_assoc, cMul_comm (innerN N b v) (cMul (cConj ζ) (innerN N v a)),
      cMul_assoc (cConj ζ) (innerN N v a) (innerN N b v), ← cMul_assoc ζ (cConj ζ),
      cMul_conj_self, hζ, cMul_comm (innerN N v a) (innerN N b v)]
    apply Prod.ext <;> simp [cOfReal, cMul, cOne]

/-! ### Part 4: Extremality / Pure State Theorem -/

lemma starAlgState_star {R : Type} (rone : R) (radd rmul : R → R → R)
    (rsmul : Real × Real → R → R) (rstar : R → R)
    (hmul_one_left : ∀ x, rmul rone x = x)
    (hmul_one_right : ∀ x, rmul x rone = x)
    (hldist : ∀ x y z, rmul x (radd y z) = radd (rmul x y) (rmul x z))
    (hrdist : ∀ x y z, rmul (radd x y) z = radd (rmul x z) (rmul y z))
    (hsmul_mul_left : ∀ c x y, rmul (rsmul c x) y = rsmul c (rmul x y))
    (hsmul_mul_right : ∀ c x y, rmul x (rsmul c y) = rsmul c (rmul x y))
    (hstar_add : ∀ x y, rstar (radd x y) = radd (rstar x) (rstar y))
    (hstar_smul : ∀ c x, rstar (rsmul c x) = rsmul (cConj c) (rstar x))
    (hstar_one : rstar rone = rone)
    (φ : R → Real × Real) (hφ : IsStarAlgState radd rmul rsmul rstar rone φ) (w : R) :
    φ (rstar w) = cConj (φ w) := by
  rcases hφ with ⟨hadd, hsmul, hone, hpos⟩
  have hquad : ∀ c : Real × Real,
      φ (rmul (rstar (radd rone (rsmul c w))) (radd rone (rsmul c w))) =
        cAdd (cAdd cOne (cMul c (φ w)))
          (cAdd (cMul (cConj c) (φ (rstar w)))
            (cMul (cConj c) (cMul c (φ (rmul (rstar w) w))))) := by
    intro c
    rw [hstar_add, hstar_one, hstar_smul, hrdist, hmul_one_left, hldist,
      hsmul_mul_left, hmul_one_right, hsmul_mul_left, hsmul_mul_right]
    rw [hadd, hadd, hone, hsmul, hadd, hsmul, hsmul, hsmul]
  have him1 := (hpos (radd rone (rsmul cOne w))).2
  rw [hquad cOne] at him1
  have himw0 := (hpos w).2
  have him1' : (φ w).2 + (φ (rstar w)).2 = 0 := by
    dsimp [cAdd, cMul, cConj, cOne] at him1
    linarith
  have himi := (hpos (radd rone (rsmul (0, 1) w))).2
  rw [hquad (0, 1)] at himi
  have himi' : (φ w).1 - (φ (rstar w)).1 = 0 := by
    dsimp [cAdd, cMul, cConj, cOne] at himi
    linarith
  apply Prod.ext
  · dsimp [cConj]; linarith
  · dsimp [cConj]; linarith

lemma starAlgState_zero_of_sq_zero {R : Type} (rone : R) (radd rmul : R → R → R)
    (rsmul : Real × Real → R → R) (rstar : R → R)
    (hmul_one_left : ∀ x, rmul rone x = x)
    (hmul_one_right : ∀ x, rmul x rone = x)
    (hldist : ∀ x y z, rmul x (radd y z) = radd (rmul x y) (rmul x z))
    (hrdist : ∀ x y z, rmul (radd x y) z = radd (rmul x z) (rmul y z))
    (hsmul_mul_left : ∀ c x y, rmul (rsmul c x) y = rsmul c (rmul x y))
    (hsmul_mul_right : ∀ c x y, rmul x (rsmul c y) = rsmul c (rmul x y))
    (hstar_add : ∀ x y, rstar (radd x y) = radd (rstar x) (rstar y))
    (hstar_smul : ∀ c x, rstar (rsmul c x) = rsmul (cConj c) (rstar x))
    (hstar_one : rstar rone = rone)
    (φ : R → Real × Real) (hφ : IsStarAlgState radd rmul rsmul rstar rone φ)
    (y : R) (hy : φ (rmul (rstar y) y) = cZero) : φ y = cZero := by
  by_contra hne
  have hnorm : 0 < cNormSq (φ y) :=
    lt_of_le_of_ne (cNormSq_nonneg _) (fun h0 => hne (cNormSq_eq_zero.mp h0.symm))
  have hstar := starAlgState_star rone radd rmul rsmul rstar hmul_one_left hmul_one_right
    hldist hrdist hsmul_mul_left hsmul_mul_right hstar_add hstar_smul hstar_one φ hφ y
  rcases hφ with ⟨hadd, hsmul, hone, hpos⟩
  set c := cSmul (-1 / cNormSq (φ y)) (cConj (φ y))
  set z := radd rone (rsmul c y)
  have hre := (hpos z).1
  have hval : φ (rmul (rstar z) z) =
      cAdd (cAdd cOne (cMul c (φ y))) (cAdd (cMul (cConj c) (cConj (φ y))) cZero) := by
    dsimp [z]
    rw [hstar_add, hstar_one, hstar_smul, hrdist, hmul_one_left, hldist,
      hsmul_mul_left, hmul_one_right, hsmul_mul_left, hsmul_mul_right]
    rw [hadd, hadd, hone, hsmul, hadd, hsmul, hsmul, hsmul, hstar, hy, cMul_zero, cMul_zero]
  rw [hval] at hre
  have hcy : cMul c (φ y) = cOfReal (-1) := by
    dsimp [c]
    rw [cSmul_mul_left, cConj_mul_self]
    apply Prod.ext <;> simp [cSmul, cOfReal]
    · field_simp [hnorm.ne']
  have hccy : cMul (cConj c) (cConj (φ y)) = cOfReal (-1) := by
    rw [← cConj_mul, hcy, cConj_ofReal]
  rw [hcy, hccy] at hre
  dsimp [cAdd, cOne, cOfReal, cZero] at hre
  linarith

lemma part4a_main {R : Type} (rone : R) (radd rmul : R → R → R)
    (rsmul : Real × Real → R → R) (rstar : R → R)
    (hmul_one_left : ∀ x, rmul rone x = x)
    (hmul_one_right : ∀ x, rmul x rone = x)
    (hldist : ∀ x y z, rmul x (radd y z) = radd (rmul x y) (rmul x z))
    (hrdist : ∀ x y z, rmul (radd x y) z = radd (rmul x z) (rmul y z))
    (hsmul_mul_left : ∀ c x y, rmul (rsmul c x) y = rsmul c (rmul x y))
    (hsmul_mul_right : ∀ c x y, rmul x (rsmul c y) = rsmul c (rmul x y))
    (hstar_add : ∀ x y, rstar (radd x y) = radd (rstar x) (rstar y))
    (hstar_smul : ∀ c x, rstar (rsmul c x) = rsmul (cConj c) (rstar x))
    (hstar_one : rstar rone = rone)
    (χ φ₁ φ₂ : R → Real × Real) (lam : Real)
    (hχ : IsStarAlgChar radd rmul rsmul rstar rone χ)
    (hφ₁ : IsStarAlgState radd rmul rsmul rstar rone φ₁)
    (hφ₂ : IsStarAlgState radd rmul rsmul rstar rone φ₂)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hconv : ∀ x, χ x = cAdd (cSmul lam (φ₁ x)) (cSmul (1 - lam) (φ₂ x))) :
    (∀ x, φ₁ x = χ x) ∧ (∀ x, φ₂ x = χ x) := by
  have hpoint : ∀ x, φ₁ x = χ x ∧ φ₂ x = χ x := by
    intro x
    set y := radd x (rsmul (cSmul (-1) (χ x)) rone)
    have hχy : χ y = cZero := by
      dsimp [y]
      rw [hχ.1, hχ.2.1, hχ.2.2.1, cMul_one]
      apply Prod.ext <;> simp [cAdd, cSmul, cZero] <;> ring
    have hχyy : χ (rmul (rstar y) y) = cZero := by
      rw [hχ.2.2.2.1, hχ.2.2.2.2, hχy, cMul_zero]
    have hcv := hconv (rmul (rstar y) y)
    rw [hχyy] at hcv
    have h1pos := hφ₁.2.2.2 y
    have h2pos := hφ₂.2.2.2 y
    have hfst := congrArg Prod.fst hcv
    dsimp [cAdd, cSmul, cZero] at hfst
    have h1r : (φ₁ (rmul (rstar y) y)).1 = 0 := by nlinarith
    have h2r : (φ₂ (rmul (rstar y) y)).1 = 0 := by nlinarith
    have hy1 : φ₁ (rmul (rstar y) y) = cZero := Prod.ext h1r h1pos.2
    have hy2 : φ₂ (rmul (rstar y) y) = cZero := Prod.ext h2r h2pos.2
    have hz1 := starAlgState_zero_of_sq_zero rone radd rmul rsmul rstar
      hmul_one_left hmul_one_right hldist hrdist hsmul_mul_left hsmul_mul_right
      hstar_add hstar_smul hstar_one φ₁ hφ₁ y hy1
    have hz2 := starAlgState_zero_of_sq_zero rone radd rmul rsmul rstar
      hmul_one_left hmul_one_right hldist hrdist hsmul_mul_left hsmul_mul_right
      hstar_add hstar_smul hstar_one φ₂ hφ₂ y hy2
    dsimp [y] at hz1 hz2
    rw [hφ₁.1, hφ₁.2.1, hφ₁.2.2.1, cMul_one] at hz1
    rw [hφ₂.1, hφ₂.2.1, hφ₂.2.2.1, cMul_one] at hz2
    constructor
    · have h1 := congrArg Prod.fst hz1
      have h2 := congrArg Prod.snd hz1
      apply Prod.ext <;> simp [cAdd, cSmul, cZero] at h1 h2 ⊢ <;> linarith
    · have h1 := congrArg Prod.fst hz2
      have h2 := congrArg Prod.snd hz2
      apply Prod.ext <;> simp [cAdd, cSmul, cZero] at h1 h2 ⊢ <;> linarith
  exact ⟨fun x => (hpoint x).1, fun x => (hpoint x).2⟩

/-! ### Part 4b: Extremality of Matrix Vector States -/

lemma matMul_add_left (N : Nat) (A B C : Nat → Nat → Real × Real) :
    matMul N (matAdd A B) C = matAdd (matMul N A C) (matMul N B C) := by
  funext i j
  dsimp [matMul, matAdd]
  rw [← cSum_add]
  apply cSum_congr
  intro k _
  exact cAdd_mul _ _ _

lemma matMul_add_right (N : Nat) (A B C : Nat → Nat → Real × Real) :
    matMul N A (matAdd B C) = matAdd (matMul N A B) (matMul N A C) := by
  funext i j
  dsimp [matMul, matAdd]
  rw [← cSum_add]
  apply cSum_congr
  intro k _
  exact cMul_add _ _ _

lemma matMul_smul_left (N : Nat) (c : Real × Real) (A B : Nat → Nat → Real × Real) :
    matMul N (matSmul c A) B = matSmul c (matMul N A B) := by
  funext i j
  dsimp [matMul, matSmul]
  rw [← cSum_mul_left]
  apply cSum_congr
  intro k _
  exact cMul_assoc _ _ _

lemma matMul_smul_right (N : Nat) (c : Real × Real) (A B : Nat → Nat → Real × Real) :
    matMul N A (matSmul c B) = matSmul c (matMul N A B) := by
  funext i j
  dsimp [matMul, matSmul]
  rw [← cSum_mul_left]
  apply cSum_congr
  intro k _
  rw [cMul_comm (A i k) (cMul c (B k j)), cMul_assoc, cMul_comm (B k j) (A i k)]

lemma matStar_add (A B : Nat → Nat → Real × Real) :
    matStar (matAdd A B) = matAdd (matStar A) (matStar B) := by
  funext i j; dsimp [matStar, matAdd]; exact cConj_add _ _

lemma matStar_smul (c : Real × Real) (A : Nat → Nat → Real × Real) :
    matStar (matSmul c A) = matSmul (cConj c) (matStar A) := by
  funext i j; dsimp [matStar, matSmul]; exact cConj_mul _ _

lemma matStar_id : matStar matId = matId := by
  funext i j
  dsimp [matStar, matId]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h
    simp [h, h']

lemma matStar_star (A : Nat → Nat → Real × Real) : matStar (matStar A) = A := by
  funext i j; dsimp [matStar]; exact cConj_conj _

lemma matStar_matMul (N : Nat) (A B : Nat → Nat → Real × Real) :
    matStar (matMul N A B) = matMul N (matStar B) (matStar A) := by
  funext i j
  dsimp [matStar, matMul]
  rw [cConj_cSum]
  apply cSum_congr
  intro k _
  rw [cConj_mul, cMul_comm]

lemma matMul_id_left (N : Nat) (A : Nat → Nat → Real × Real) {i j : Nat} (hi : i < N) :
    matMul N matId A i j = A i j := by
  dsimp [matMul, matId]
  have h : (fun k => cMul (if i = k then cOne else cZero) (A k j)) =
      (fun k => if i = k then A k j else cZero) := by
    funext k
    by_cases hk : i = k <;> simp [hk]
  rw [h, cSum_single_ite_symm hi]

lemma matMul_id_right (N : Nat) (A : Nat → Nat → Real × Real) {i j : Nat} (hj : j < N) :
    matMul N A matId i j = A i j := by
  dsimp [matMul, matId]
  have h : (fun k => cMul (A i k) (if k = j then cOne else cZero)) =
      (fun k => if k = j then A i k else cZero) := by
    funext k
    by_cases hk : k = j <;> simp [hk]
  rw [h, cSum_single_ite hj]

lemma matState_star {N : Nat} (φ : (Nat → Nat → Real × Real) → Real × Real)
    (hφ : IsMatState N φ) (Y : Nat → Nat → Real × Real) :
    φ (matStar Y) = cConj (φ Y) := by
  rcases hφ with ⟨hext, hadd, hsmul, hone, hpos⟩
  have hquad : ∀ c : Real × Real,
      φ (matMul N (matStar (matAdd matId (matSmul c Y))) (matAdd matId (matSmul c Y))) =
        cAdd (cAdd cOne (cMul c (φ Y)))
          (cAdd (cMul (cConj c) (φ (matStar Y)))
            (cMul (cConj c) (cMul c (φ (matMul N (matStar Y) Y))))) := by
    intro c
    rw [matStar_add, matStar_id, matStar_smul, matMul_add_left, matMul_add_right, matMul_add_right]
    rw [matMul_smul_left, matMul_smul_left, matMul_smul_right, matMul_smul_right]
    have hId : φ (matMul N matId matId) = cOne := by
      rw [hext (matMul N matId matId) matId (fun i j hi _ => matMul_id_left N matId hi), hone]
    have hIdY : φ (matMul N matId Y) = φ Y :=
      hext _ _ (fun i j hi _ => matMul_id_left N Y hi)
    have hYsId : φ (matMul N (matStar Y) matId) = φ (matStar Y) :=
      hext _ _ (fun i j _ hj => matMul_id_right N (matStar Y) hj)
    rw [hadd, hadd, hId, hsmul, hIdY, hadd, hsmul, hYsId, hsmul, hsmul]
  have him1 := (hpos (matAdd matId (matSmul cOne Y))).2
  rw [hquad cOne] at him1
  have himY0 := (hpos Y).2
  have him1' : (φ Y).2 + (φ (matStar Y)).2 = 0 := by
    dsimp [cAdd, cMul, cConj, cOne] at him1
    linarith
  have himi := (hpos (matAdd matId (matSmul (0, 1) Y))).2
  rw [hquad (0, 1)] at himi
  have himi' : (φ Y).1 - (φ (matStar Y)).1 = 0 := by
    dsimp [cAdd, cMul, cConj, cOne] at himi
    linarith
  apply Prod.ext
  · dsimp [cConj]; linarith
  · dsimp [cConj]; linarith

lemma matState_mul_zero_left {N : Nat} (φ : (Nat → Nat → Real × Real) → Real × Real)
    (hφ : IsMatState N φ) (A B : Nat → Nat → Real × Real)
    (hA : φ (matMul N (matStar A) A) = cZero) :
    φ (matMul N (matStar A) B) = cZero := by
  by_contra hne
  set z := φ (matMul N (matStar A) B)
  have hznorm : 0 < cNormSq z :=
    lt_of_le_of_ne (cNormSq_nonneg _) (fun h0 => hne (cNormSq_eq_zero.mp h0.symm))
  have hBA : φ (matMul N (matStar B) A) = cConj z := by
    have hst : matMul N (matStar B) A = matStar (matMul N (matStar A) B) := by
      rw [matStar_matMul, matStar_star]
    rw [hst]
    exact matState_star φ hφ (matMul N (matStar A) B)
  rcases hφ with ⟨_, hadd, hsmul, _, hpos⟩
  have hb0 : 0 ≤ (φ (matMul N (matStar B) B)).1 := (hpos B).1
  set r := -((φ (matMul N (matStar B) B)).1 + 1) / cNormSq z
  set c := cSmul r z
  set Z := matAdd (matSmul c A) B
  have hre := (hpos Z).1
  have hZ : φ (matMul N (matStar Z) Z) =
      cAdd (cAdd (cMul (cConj c) (cMul c cZero)) (cMul (cConj c) z))
        (cAdd (cMul c (cConj z)) (φ (matMul N (matStar B) B))) := by
    dsimp [Z]
    rw [matStar_add, matStar_smul, matMul_add_left, matMul_add_right, matMul_add_right]
    rw [matMul_smul_left, matMul_smul_left, matMul_smul_right, matMul_smul_right]
    rw [hadd, hadd, hsmul, hsmul, hA, hsmul, hadd, hsmul, hBA]
  rw [hZ] at hre
  have hcc : cMul (cConj c) z = cOfReal (-((φ (matMul N (matStar B) B)).1 + 1)) := by
    dsimp [c]
    rw [cConj_smul, cSmul_mul_left, cConj_mul_self]
    apply Prod.ext <;> simp [cSmul, cOfReal, r]
    · field_simp [hznorm.ne']
  have hcc' : cMul c (cConj z) = cOfReal (-((φ (matMul N (matStar B) B)).1 + 1)) := by
    have hconj : cMul c (cConj z) = cConj (cMul (cConj c) z) := by
      rw [cConj_mul, cConj_conj]
    rw [hconj, hcc, cConj_ofReal]
  rw [cMul_zero, cMul_zero, cZero_add, hcc, hcc'] at hre
  dsimp [cAdd, cOfReal] at hre
  linarith

lemma matVecState_isMatState (N : Nat) (v : Nat → Real × Real) (hv : normSqN N v = 1) :
    IsMatState N (matVecState N v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y hXY
    dsimp [matVecState]
    apply cSum_congr
    intro i hi
    apply cSum_congr
    intro j hj
    rw [hXY i j hi hj]
  · intro X Y
    dsimp [matVecState, matAdd]
    rw [← cSum_add]
    apply cSum_congr
    intro i _
    rw [← cSum_add]
    apply cSum_congr
    intro j _
    rw [cAdd_mul, cMul_add]
  · intro c X
    dsimp [matVecState, matSmul]
    rw [← cSum_mul_left]
    apply cSum_congr
    intro i _
    rw [← cSum_mul_left]
    apply cSum_congr
    intro j _
    rw [cMul_assoc c (X i j) (v j), cMul_comm (cConj (v i)) (cMul c _),
      cMul_assoc c (cMul (X i j) (v j)) (cConj (v i)),
      cMul_comm (cMul (X i j) (v j)) (cConj (v i))]
  · dsimp [matVecState, matId]
    have hrow : ∀ i, i < N →
        cSum N (fun j => cMul (cConj (v i)) (cMul (if i = j then cOne else cZero) (v j))) =
          cOfReal (cNormSq (v i)) := by
      intro i hi
      have h : (fun j => cMul (cConj (v i)) (cMul (if i = j then cOne else cZero) (v j))) =
          (fun j => if i = j then cMul (cConj (v i)) (v j) else cZero) := by
        funext j
        by_cases hij : i = j <;> simp [hij]
      rw [h, cSum_single_ite_symm hi, cConj_mul_self]
    rw [cSum_congr hrow, cSum_ofReal]
    change cOfReal (normSqN N v) = cOne
    rw [hv]
    rfl
  · intro X
    set w : Nat → Real × Real := fun k => cSum N (fun j => cMul (X k j) (v j))
    have hval : matVecState N v (matMul N (matStar X) X) = cOfReal (rSum N (fun k => cNormSq (w k))) := by
      dsimp [matVecState, matMul, matStar]
      have h1 : (fun i => cSum N (fun j => cMul (cConj (v i))
            (cMul (cSum N (fun k => cMul (cConj (X k i)) (X k j))) (v j)))) =
          (fun i => cSum N (fun k => cSum N (fun j =>
            cMul (cConj (cMul (X k i) (v i))) (cMul (X k j) (v j))))) := by
        funext i
        rw [cSum_comm]
        apply cSum_congr
        intro j _
        rw [← cSum_mul_right, ← cSum_mul_left]
        apply cSum_congr
        intro k _
        apply Prod.ext <;> simp [cConj, cMul] <;> ring
      rw [h1, cSum_comm]
      have h2 : (fun k => cSum N (fun i => cSum N (fun j =>
            cMul (cConj (cMul (X k i) (v i))) (cMul (X k j) (v j))))) =
          (fun k => cOfReal (cNormSq (w k))) := by
        funext k
        have hinner : (fun i => cSum N (fun j =>
            cMul (cConj (cMul (X k i) (v i))) (cMul (X k j) (v j)))) =
            (fun i => cMul (cConj (cMul (X k i) (v i))) (w k)) := by
          funext i
          rw [cSum_mul_left]
        rw [hinner, cSum_mul_right, ← cConj_cSum]
        exact cConj_mul_self (w k)
      rw [cSum_congr (fun k _ => congrFun h2 k), cSum_ofReal]
    rw [hval]
    dsimp [cOfReal]
    exact ⟨rSum_nonneg N _ (fun _ _ => cNormSq_nonneg _), rfl⟩

lemma part4b_main (N : Nat) (v : Nat → Real × Real) (hv : normSqN N v = 1) :
    IsMatState N (matVecState N v) ∧
    (∀ (φ₁ φ₂ : (Nat → Nat → Real × Real) → Real × Real) (lam : Real),
      IsMatState N φ₁ → IsMatState N φ₂ → 0 < lam → lam < 1 →
      (∀ X, matVecState N v X = cAdd (cSmul lam (φ₁ X)) (cSmul (1 - lam) (φ₂ X))) →
      (∀ X, φ₁ X = matVecState N v X) ∧ (∀ X, φ₂ X = matVecState N v X)) := by
  refine ⟨matVecState_isMatState N v hv, ?_⟩
  intro φ₁ φ₂ lam hφ₁ hφ₂ hlam0 hlam1 hconv
  set P : Nat → Nat → Real × Real := fun i j => cMul (v i) (cConj (v j))
  set Q : Nat → Nat → Real × Real := fun i j => cSub (matId i j) (P i j)
  have hP_star : matStar P = P := by
    funext i j
    dsimp [matStar, P]
    rw [cConj_mul, cConj_conj, cMul_comm]
  have hQ_star : matStar Q = Q := by
    funext i j
    dsimp [matStar, Q]
    rw [cConj_sub]
    have hi : cConj (matId j i) = matId i j := congrFun (congrFun matStar_id i) j
    have hp : cConj (P j i) = P i j := congrFun (congrFun hP_star i) j
    rw [hi, hp]
  have hPP : matMul N P P = P := by
    funext i j
    dsimp [matMul, P]
    have h : (fun k => cMul (cMul (v i) (cConj (v k))) (cMul (v k) (cConj (v j)))) =
        (fun k => cMul (cMul (v i) (cConj (v j))) (cOfReal (cNormSq (v k)))) := by
      funext k
      rw [← cConj_mul_self]
      apply Prod.ext <;> simp [cMul] <;> ring
    rw [h, cSum_mul_left, cSum_ofReal]
    change cMul (cMul (v i) (cConj (v j))) (cOfReal (normSqN N v)) = _
    rw [hv]
    simp [cOfReal, cMul]
  have hQP_zero : ∀ i j, i < N → j < N → matMul N Q P i j = cZero := by
    intro i j hi hj
    have h1 : matMul N Q P i j =
        cSub (matMul N matId P i j) (matMul N P P i j) := by
      dsimp [matMul, Q]
      rw [← cSum_sub]
      apply cSum_congr
      intro k _
      exact cSub_mul _ _ _
    rw [h1, matMul_id_left N P hi, hPP, cSub_self]
  have hQQ : ∀ i j, i < N → j < N → matMul N Q Q i j = Q i j := by
    intro i j hi hj
    have h1 : matMul N Q Q i j =
        cSub (matMul N Q matId i j) (matMul N Q P i j) := by
      dsimp [matMul, Q]
      rw [← cSum_sub]
      apply cSum_congr
      intro k _
      exact cMul_sub _ _ _
    rw [h1, matMul_id_right N Q hj, hQP_zero i j hi hj]
    simp [cSub, cZero]
  have hQ_vec : matVecState N v Q = cZero := by
    have hPQ : matVecState N v P = cOne := by
      dsimp [matVecState, P]
      have h1 : (fun i => cSum N (fun j => cMul (cConj (v i)) (cMul (cMul (v i) (cConj (v j))) (v j)))) =
          (fun i => cMul (cOfReal (cNormSq (v i))) (cOfReal (normSqN N v))) := by
        funext i
        have h2 : (fun j => cMul (cConj (v i)) (cMul (cMul (v i) (cConj (v j))) (v j))) =
            (fun j => cMul (cOfReal (cNormSq (v i))) (cOfReal (cNormSq (v j)))) := by
          funext j
          rw [← cConj_mul_self (v i), ← cConj_mul_self (v j)]
          apply Prod.ext <;> simp [cMul] <;> ring
        rw [h2, cSum_mul_left, cSum_ofReal]
        rfl
      rw [cSum_congr (fun i _ => congrFun h1 i), hv, cSum_mul_right, cSum_ofReal]
      change cMul (cOfReal (normSqN N v)) (cOfReal 1) = cOne
      rw [hv]
      simp [cOfReal, cMul, cOne]
    have haddQ : matAdd P Q = matId := by
      funext i j
      dsimp [matAdd, Q]
      apply Prod.ext <;> simp [cAdd, cSub]
    have hm1 := (matVecState_isMatState N v hv).2.1 P Q
    rw [haddQ, (matVecState_isMatState N v hv).2.2.2.1, hPQ] at hm1
    rw [cAdd_comm] at hm1
    exact (cAdd_eq_imp_eq_sub hm1.symm).trans (cSub_self cOne)
  have hQ_state : ∀ φ, IsMatState N φ →
      (∀ X, matVecState N v X = cAdd (cSmul lam (φ₁ X)) (cSmul (1 - lam) (φ₂ X))) →
      φ₁ Q = cZero ∧ φ₂ Q = cZero := by
    intro _ _ _
    have h1Q : φ₁ Q = φ₁ (matMul N (matStar Q) Q) :=
      hφ₁.1 Q (matMul N (matStar Q) Q) (fun i j hi hj => by rw [hQ_star, hQQ i j hi hj])
    have h2Q : φ₂ Q = φ₂ (matMul N (matStar Q) Q) :=
      hφ₂.1 Q (matMul N (matStar Q) Q) (fun i j hi hj => by rw [hQ_star, hQQ i j hi hj])
    have h1pos := hφ₁.2.2.2.2 Q
    have h2pos := hφ₂.2.2.2.2 Q
    rw [← h1Q] at h1pos
    rw [← h2Q] at h2pos
    have hcv := hconv Q
    rw [hQ_vec] at hcv
    have hfst := congrArg Prod.fst hcv
    dsimp [cAdd, cSmul, cZero] at hfst
    have h1r : (φ₁ Q).1 = 0 := by nlinarith
    have h2r : (φ₂ Q).1 = 0 := by nlinarith
    exact ⟨Prod.ext h1r h1pos.2, Prod.ext h2r h2pos.2⟩
  obtain ⟨hφ₁Q, hφ₂Q⟩ := hQ_state φ₁ hφ₁ hconv
  have hsolve : ∀ (φ : (Nat → Nat → Real × Real) → Real × Real), IsMatState N φ → φ Q = cZero →
      ∀ X, φ X = matVecState N v X := by
    intro φ hφ hφQ X
    have hφQQ : φ (matMul N (matStar Q) Q) = cZero := by
      rw [← hφ.1 Q (matMul N (matStar Q) Q) (fun i j hi hj => by rw [hQ_star, hQQ i j hi hj]), hφQ]
    have hQleft : ∀ Y, φ (matMul N Q Y) = cZero := by
      intro Y
      have h := matState_mul_zero_left φ hφ Q Y hφQQ
      rwa [hQ_star] at h
    have hQright : ∀ Y, φ (matMul N Y Q) = cZero := by
      intro Y
      have h := hQleft (matStar Y)
      have hst : φ (matStar (matMul N Q (matStar Y))) = cZero := by
        rw [matState_star φ hφ, h, cConj_zero]
      rwa [matStar_matMul, matStar_star, hQ_star] at hst
    have haddPQ : matAdd P Q = matId := by
      funext i j; dsimp [matAdd, Q]; apply Prod.ext <;> simp [cAdd, cSub]
    have hφP : φ P = cOne := by
      have h := hφ.2.1 P Q
      rw [haddPQ, hφ.2.2.2.1, hφQ, cAdd_zero] at h
      exact h.symm
    have hdecomp1 : φ X = φ (matMul N P X) := by
      have h := hφ.1 X (matAdd (matMul N P X) (matMul N Q X)) (fun i j hi _ => by
        rw [← matMul_add_left, haddPQ, matMul_id_left N X hi])
      rw [h, hφ.2.1, hQleft X, cAdd_zero]
    have hdecomp2 : φ (matMul N P X) = φ (matMul N (matMul N P X) P) := by
      have h := hφ.1 (matMul N P X) (matAdd (matMul N (matMul N P X) P) (matMul N (matMul N P X) Q))
        (fun i j _ hj => by rw [← matMul_add_right, haddPQ, matMul_id_right N (matMul N P X) hj])
      rw [h, hφ.2.1, hQright (matMul N P X), cAdd_zero]
    have hPXP : matMul N (matMul N P X) P = matSmul (matVecState N v X) P := by
      funext i j
      dsimp [matMul, matSmul, P, matVecState]
      have h1 : (fun b => cMul (cSum N (fun a => cMul (cMul (v i) (cConj (v a))) (X a b)))
            (cMul (v b) (cConj (v j)))) =
          (fun b => cMul (cMul (v i) (cConj (v j)))
            (cSum N (fun a => cMul (cConj (v a)) (cMul (X a b) (v b))))) := by
        funext b
        rw [← cSum_mul_right, ← cSum_mul_left]
        apply cSum_congr
        intro a _
        apply Prod.ext <;> simp [cMul] <;> ring
      rw [cSum_congr (fun b _ => congrFun h1 b), cSum_mul_left, cSum_comm]
      exact cMul_comm _ _
    rw [hdecomp1, hdecomp2, hPXP, hφ.2.2.1, hφP, cMul_one]
  exact ⟨hsolve φ₁ hφ₁ hφ₁Q, hsolve φ₂ hφ₂ hφ₂Q⟩

/-! ### Part 5: Haar State Moment Decomposition & Non-Extremality -/

lemma basisE_moment (q : Real) (hq0 : 0 < q) (hq1 : q < 1) (n k : Nat) :
    (vecState (n + 1) (basisE n) (opPow (podlesPiA q) k)).1 = (q ^ (2 * n)) ^ k := by
  have h := (part3a_main q hq0 hq1 (n + 1) (basisE n) (basisE_hasSupport n) (basisE_normSq n)).2.1 k
  rw [h]
  dsimp [cOfReal, basisE]
  have hf : (fun m => cNormSq (if m = n then cOne else cZero) * (q ^ (2 * m)) ^ k) =
      (fun m => if m = n then (q ^ (2 * m)) ^ k else 0) := by
    funext m
    by_cases hm : m = n <;> simp [hm, cNormSq, cOne, cZero]
  rw [hf, rSum_single_ite (Nat.lt_succ_self n)]

lemma part5_main (q : Real) (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ k M : Nat,
      rSum M (fun n => (1 - q ^ 2) * q ^ (2 * n) *
        (vecState (n + 1) (basisE n) (opPow (podlesPiA q) k)).1) =
      haarMoment q k * (1 - q ^ (2 * (k + 1) * M))) ∧
    (∀ k : Nat,
      haarMoment q k =
        (1 - q ^ 2) * (vecState 1 (basisE 0) (opPow (podlesPiA q) k)).1 +
        q ^ 2 * (q ^ (2 * k) * haarMoment q k)) ∧
    (0 < 1 - q ^ 2 ∧ 1 - q ^ 2 < 1) ∧
    (vecState 1 (basisE 0) (podlesPiA q)).1 ≠ q ^ 2 * haarMoment q 1 := by
  have hq2_pos : 0 < q ^ 2 := pow_pos hq0 2
  have hq2_lt : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hden : ∀ k : Nat, 1 - q ^ (2 * (k + 1)) ≠ 0 := by
    intro k
    have hlt : q ^ (2 * (k + 1)) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k M
    have heq : (fun n => (1 - q ^ 2) * q ^ (2 * n) *
        (vecState (n + 1) (basisE n) (opPow (podlesPiA q) k)).1) =
        (fun n => (1 - q ^ 2) * q ^ (2 * (k + 1) * n)) := by
      funext n
      rw [basisE_moment q hq0 hq1 n k, ← pow_mul]
      have hp : q ^ (2 * n) * q ^ (2 * n * k) = q ^ (2 * (k + 1) * n) := by
        rw [← pow_add]
        congr 1
        ring
      rw [mul_assoc, hp]
    rw [heq]
    induction M with
    | zero =>
      simp [rSum]
    | succ m ih =>
      simp only [rSum]
      rw [ih]
      dsimp [haarMoment]
      have hpow : q ^ (2 * (k + 1) * (m + 1)) = q ^ (2 * (k + 1) * m) * q ^ (2 * (k + 1)) := by
        rw [← pow_add, show 2 * (k + 1) * (m + 1) = 2 * (k + 1) * m + 2 * (k + 1) by ring]
      rw [hpow]
      have hd := hden k
      field_simp [hd]
      ring
  · intro k
    have hm0 := basisE_moment q hq0 hq1 0 k
    simp only [mul_zero, pow_zero, one_pow] at hm0
    rw [hm0]
    dsimp [haarMoment]
    have hp : q ^ (2 * (k + 1)) = q ^ 2 * q ^ (2 * k) := by
      rw [← pow_add]
      congr 1
      ring
    have hd := hden k
    field_simp [hd]
    rw [hp]
    ring
  · constructor <;> linarith
  · have h1 : (vecState 1 (basisE 0) (podlesPiA q)).1 = 1 := by
      have hm := basisE_moment q hq0 hq1 0 1
      have hpod : opPow (podlesPiA q) 1 = podlesPiA q := rfl
      rw [hpod] at hm
      simpa using hm
    rw [h1]
    dsimp [haarMoment]
    intro heq
    have hd := hden 1
    have hmul : 1 - q ^ (2 * (1 + 1)) = q ^ 2 * (1 - q ^ 2) := by
      have h := congrArg (fun x => x * (1 - q ^ (2 * (1 + 1)))) heq
      field_simp [hd] at h
      linarith
    have hpow4 : q ^ (2 * (1 + 1)) = q ^ 2 * q ^ 2 := by ring
    rw [hpow4] at hmul
    nlinarith

end OMA.P_mo_159949

theorem OMA.solution : type_of% @OMA.S_mo_159949.main :=
  ⟨fun q hq0 hq1 =>
    ⟨OMA.P_mo_159949.part1_chars q hq0 hq1,
     OMA.P_mo_159949.part1_rep q hq0 hq1,
     OMA.P_mo_159949.part1_schur q hq0 hq1,
     OMA.P_mo_159949.part1_inequiv q hq0 hq1⟩,
   OMA.P_mo_159949.part2_main,
   OMA.P_mo_159949.part3a_main,
   OMA.P_mo_159949.part3b_main,
   @OMA.P_mo_159949.part4a_main,
   OMA.P_mo_159949.part4b_main,
   OMA.P_mo_159949.part5_main⟩
