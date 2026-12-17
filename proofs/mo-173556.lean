import OMAStatements.S_mo_173556
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic

open OMA.S_mo_173556

namespace OMA.P_mo_173556

variable {E F : Type} [Field E] [Field F]

lemma conj_zero (σ : FieldInvolution E) : σ.conj 0 = 0 := by
  have hadd := σ.map_add 0 0
  rw [add_zero] at hadd
  exact add_left_cancel (hadd.symm.trans (add_zero _).symm)

lemma conj_neg (σ : FieldInvolution E) (x : E) : σ.conj (-x) = -σ.conj x := by
  have h := σ.map_add x (-x)
  rw [add_neg_cancel, conj_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

open Classical in
noncomputable def X (χ : MultChar E F) (x : E) : F := if h : x = 0 then 0 else χ.toFun ⟨x, h⟩

lemma toFun_eq (χ : MultChar E F) (u : { z : E // z ≠ 0 }) : χ.toFun u = X χ u.1 := by
  simp [X, u.2]

lemma X_mul (χ : MultChar E F) (x y : E) : X χ (x * y) = X χ x * X χ y := by
  by_cases hx : x = 0
  · simp [X, hx]
  by_cases hy : y = 0
  · simp [X, hy]
  simp only [X, hx, hy, mul_eq_zero, or_self, dite_false]
  exact χ.map_mul ⟨x, hx⟩ ⟨y, hy⟩

lemma X_one (χ : MultChar E F) : X χ 1 = 1 := by
  simp only [X, one_ne_zero, dite_false]
  exact χ.map_one

lemma X_ne (χ : MultChar E F) (x : E) (hx : x ≠ 0) : X χ x ≠ 0 := by
  simp only [X, hx, dite_false]
  exact χ.ne_zero _

lemma X_negmul (χ : MultChar E F) (a b : E) :
    X χ (-(a * b)) = X χ (-1) * X χ a * X χ b := by
  rw [show -(a * b) = (-1) * a * b by ring, X_mul, X_mul]

def toG (u : ℤ × ℤ) : GaussianInt := ⟨u.1, u.2⟩

lemma toG_mul (u v : ℤ × ℤ) : toG (gaussMul u v) = toG u * toG v := by
  ext <;> simp [toG, gaussMul, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

lemma toG_pow (u : ℤ × ℤ) (n : ℕ) : toG (gaussPow u n) = toG u ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gaussPow, toG_mul, ih, pow_succ, mul_comm]

lemma toG_inj (u v : ℤ × ℤ) (h : toG u = toG v) : u = v := by
  have h1 := congrArg Zsqrtd.re h
  have h2 := congrArg Zsqrtd.im h
  simp [toG] at h1 h2
  exact Prod.ext h1 h2

lemma A_pow (k : ℕ) : ((⟨3, 4⟩ : GaussianInt) ^ (k + 1)).re % 5 = 3 ∧
    ((⟨3, 4⟩ : GaussianInt) ^ (k + 1)).im % 5 = 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]
    obtain ⟨h1, h2⟩ := ih
    simp only
    omega

lemma B_pow (k : ℕ) : ((⟨3, -4⟩ : GaussianInt) ^ (k + 1)).re % 5 = 3 ∧
    ((⟨3, -4⟩ : GaussianInt) ^ (k + 1)).im % 5 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]
    obtain ⟨h1, h2⟩ := ih
    simp only
    omega

lemma key (p q : ℕ) (hlt : q < p)
    (h : (⟨3, 4⟩ : GaussianInt) ^ p * (⟨3, -4⟩ : GaussianInt) ^ q =
      (⟨3, 4⟩ : GaussianInt) ^ q * (⟨3, -4⟩ : GaussianInt) ^ p) : False := by
  obtain ⟨k, rfl⟩ : ∃ k, p = q + (k + 1) := ⟨p - q - 1, by omega⟩
  have hA : (⟨3, 4⟩ : GaussianInt) ≠ 0 := by
    intro h0; have := congrArg Zsqrtd.re h0; simp at this
  have hB : (⟨3, -4⟩ : GaussianInt) ≠ 0 := by
    intro h0; have := congrArg Zsqrtd.re h0; simp at this
  have hne : (⟨3, 4⟩ : GaussianInt) ^ q * (⟨3, -4⟩ : GaussianInt) ^ q ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hB)
  have h' : ((⟨3, 4⟩ : GaussianInt) ^ q * (⟨3, -4⟩ : GaussianInt) ^ q) *
      (⟨3, 4⟩ : GaussianInt) ^ (k + 1) =
      ((⟨3, 4⟩ : GaussianInt) ^ q * (⟨3, -4⟩ : GaussianInt) ^ q) *
      (⟨3, -4⟩ : GaussianInt) ^ (k + 1) := by
    rw [pow_add, pow_add] at h
    linear_combination h
  have h2 := mul_left_cancel₀ hne h'
  have h3 := congrArg Zsqrtd.im h2
  have := (A_pow k).2
  have := (B_pow k).2
  omega

end OMA.P_mo_173556

open OMA.P_mo_173556 in
theorem OMA.solution : type_of% @OMA.S_mo_173556.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E F _ _ σ χ
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_ | _, z1⟩ ⟨_ | _, z2⟩ ⟨_ | _, z3⟩ <;>
        simp only [weilMul, Prod.mk.injEq, Subtype.mk.injEq, true_and] <;>
        (try simp only [σ.map_mul, conj_neg, σ.invol]) <;> ring
    · simp only [indWeilParam, conjUnit, toFun_eq, σ.map_one, X_one]
    · rintro ⟨_ | _, z1⟩ ⟨_ | _, z2⟩ <;>
        simp only [weilMul, indWeilParam, mat2Mul, conjUnit, toFun_eq, σ.map_mul, conj_neg,
          σ.invol, X_mul, X_negmul, Mat2.mk.injEq] <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro E F _ _ σ χ
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz⟩ ⟨a, b⟩ hv hall
      have h1 := hall (false, z)
      have h2 := hall (true, ⟨1, one_ne_zero⟩)
      simp only [indWeilParam, mat2Apply, conjUnit, toFun_eq, σ.map_one, X_one] at h1 h2 hz
      have hm1 : X χ (-1) ≠ 0 := X_ne _ _ (neg_ne_zero.mpr one_ne_zero)
      have hd : X χ (σ.conj z.1) - X χ z.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
      have e1 : a * b * (X χ (σ.conj z.1) - X χ z.1) = 0 := by linear_combination h1
      have e2 : a * a = X χ (-1) * (b * b) := by linear_combination h2
      rcases mul_eq_zero.1 e1 with h | h
      · rcases mul_eq_zero.1 h with ha | hb
        · subst ha
          have : b * b = 0 := by
            have e3 : X χ (-1) * (b * b) = 0 := by rw [← e2]; ring
            rcases mul_eq_zero.1 e3 with h0 | h0
            · exact absurd h0 hm1
            · exact h0
          have hb : b = 0 := mul_self_eq_zero.1 this
          exact hv (by rw [hb])
        · subst hb
          have : a * a = 0 := by rw [e2]; ring
          have ha : a = 0 := mul_self_eq_zero.1 this
          exact hv (by rw [ha])
      · exact hd h
    · rintro hχ ⟨s, hs⟩ hirr
      apply hirr (s, 1) (by simp)
      rintro ⟨_ | _, z⟩
      · simp only [indWeilParam, mat2Apply, ← hχ z]
        ring
      · simp only [indWeilParam, mat2Apply, ← hχ z]
        linear_combination (χ.toFun z) * hs
  · intro E F _ _ σ χ
    refine ⟨?_, ?_, ?_⟩
    · intro z
      simp [indWeilParam, mat2Apply]
    · intro z
      simp only [indWeilParam, mat2Mul, conjUnit, toFun_eq, σ.map_one, σ.invol, X_one,
        Mat2.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    · rintro ⟨_ | _, z⟩ <;>
        simp only [indWeilParam, mat2Mul, mat2Scale, weilSgn, Mat2.mk.injEq, Bool.false_eq_true,
          if_false, if_true, ite_true, ite_false] <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro p q
    constructor
    · intro h
      have h0 := h (3, 4) (by simp)
      have h1 := congrArg toG h0
      simp only [toG_mul, toG_pow] at h1
      have e1 : toG (3, 4) = (⟨3, 4⟩ : GaussianInt) := rfl
      have e2 : toG (gaussConj (3, 4)) = (⟨3, -4⟩ : GaussianInt) := rfl
      rw [e1, e2] at h1
      rcases lt_trichotomy p q with hpq | hpq | hpq
      · exact (key q p hpq h1.symm).elim
      · exact hpq
      · exact (key p q hpq h1).elim
    · rintro rfl z _
      rfl
