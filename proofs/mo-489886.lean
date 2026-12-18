import OMAStatements.S_mo_489886
import Mathlib.Algebra.BigOperators.Finsupp.Basic

open OMA.S_mo_489886
open Polynomial

namespace OMA.P_mo_489886

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

lemma projected_skew (D : Derivation K R R) (B : LambdaBracket K R)
    (hr : localRules D B) (L : R →ₗ[K] K) (hL : ∀ z, L (D z) = 0)
    (x y : R) : L (B x y 0) = -L (B y x 0) := by
  classical
  rw [hr.2.2.2 x y, map_neg, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have hs (z : R) : (-1 : R) ^ (i + 1) * z = ((-1 : K) ^ (i + 1)) • z := by
      simp [Algebra.smul_def]
    rw [Function.iterate_succ_apply', hs, map_smul, hL, smul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h]
    simp

lemma current_bracket (D : Derivation K R R) (B : LambdaBracket K R)
    (hr : localRules D B) (x : R) {n : ℕ} (f g : Fin n → R) (j : ℕ) :
    B x (current D f g) j =
      ∑ i, (B x (g i) j * D (f i) + g i * B x (D (f i)) j) := by
  simp only [current, map_sum, Finsupp.finsetSum_apply, hr.1]

lemma derivative_eq_neg (p : K[X]) (hp : derivative p = -p) : p = 0 := by
  have h := congrArg (fun q : K[X] => q.coeff p.natDegree) hp
  change (derivative p).coeff p.natDegree = (-p).coeff p.natDegree at h
  rw [coeff_derivative, coeff_natDegree_succ_eq_zero, zero_mul, coeff_neg,
    coeff_natDegree] at h
  exact leadingCoeff_eq_zero.mp (neg_eq_zero.mp h.symm)

end OMA.P_mo_489886

open OMA.P_mo_489886

theorem OMA.solution : type_of% @OMA.S_mo_489886.main := by
  intro K _
  constructor
  · intro R _ _ D ε t hε ht htt B hr n m l f g h k a b κ h0 h1
    have εright (x : R) {p : ℕ} (v w : Fin p → R) :
        ε (B x (current D v w) 0) = 0 := by
      rw [current_bracket D B hr, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      simp [map_add, map_mul, hr.2.1, hε]
    have εleft (y : R) : ε (B (current D f g) y 0) = 0 := by
      change ε.toLinearMap (B (current D f g) y 0) = 0
      rw [projected_skew D B hr ε.toLinearMap hε]
      change -ε (B y (current D f g) 0) = 0
      rw [εright, neg_zero]
    have εone : ε (B (current D f g) (current D h k) 1) = 0 := by
      rw [current_bracket D B hr, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      simp [map_add, map_mul, hr.2.2.1, hε, εleft]
    let u : R →ₗ[K] K := t.comp D.toLinearMap
    have hu (x : R) : u (D x) = 0 := htt x
    have hmul (x y : R) : u (x * y) = ε x * u y + ε y * u x := by
      change t (D (x * y)) = ε x * t (D y) + ε y * t (D x)
      simp [D.leibniz, smul_eq_mul, ht, hε]
    have uright (x : R) {p : ℕ} (v w : Fin p → R) :
        u (B x (current D v w) 0) = 0 := by
      rw [current_bracket D B hr, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      simp [map_add, hmul, hr.2.1, hu, hε]
    have uleft (y : R) : u (B (current D f g) y 0) = 0 := by
      rw [projected_skew D B hr u hu, uright, neg_zero]
    have tzero : t (B (current D f g) (current D h k) 0) = 0 := by
      rw [current_bracket D B hr, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      change t (B (current D f g) (k i) 0 * D (h i) +
        k i * B (current D f g) (D (h i)) 0) = 0
      simp only [map_add, ht, hr.2.1, hε, εleft, zero_mul, add_zero, zero_add]
      change ε (k i) * u (B (current D f g) (h i) 0) = 0
      rw [uleft, mul_zero]
    rw [h1, AlgHom.commutes] at εone
    rw [h0] at tzero
    refine ⟨εone, ?_⟩
    simpa [current, map_sum, ht, hε] using tzero
  · rintro ⟨f, g, h, k, hf, hg, he⟩
    rw [derivative_eq_neg f hf, derivative_eq_neg g hg, zero_mul, zero_mul, sub_zero] at he
    exact zero_ne_one he
