import OMAStatements.S_mo_147243
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

open OMA.S_mo_147243 Polynomial

namespace OMA.P_mo_147243

def asMatrix (A : Mat3Z) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![A.a11, A.a12, A.a13; A.a21, A.a22, A.a23; A.a31, A.a32, A.a33]

lemma matrix_one : asMatrix Mat3Z.one = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [asMatrix, Mat3Z.one, Matrix.one_apply]

lemma matrix_mul (A B : Mat3Z) : asMatrix (A.mul B) = asMatrix A * asMatrix B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [asMatrix, Mat3Z.mul, Matrix.mul_apply, Fin.sum_univ_three]

lemma matrix_pow (A : Mat3Z) (n : ℕ) : asMatrix (A.pow n) = asMatrix A ^ n := by
  induction n with
  | zero => simpa [Mat3Z.pow] using matrix_one
  | succ n ih => rw [Mat3Z.pow, matrix_mul, ih, pow_succ]

lemma obstruction (A : Mat3Z) (h : A.pow 5 = Mat3Z.one) : A = Mat3Z.one := by
  let M := asMatrix A
  have hp : M ^ 5 = 1 := by rw [← matrix_pow, h, matrix_one]
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hc : IsCoprime (cyclotomic 5 ℚ) M.charpoly := by
    apply (cyclotomic.irreducible_rat (by decide : 0 < 5)).coprime_iff_not_dvd.mpr
    intro hd
    have hb := natDegree_le_of_dvd hd M.charpoly_monic.ne_zero
    rw [natDegree_cyclotomic, Nat.totient_prime (by decide : Nat.Prime 5),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hb
    omega
  obtain ⟨u, v, huv⟩ := hc
  have hl : aeval M u * aeval M (cyclotomic 5 ℚ) = 1 := by
    simpa only [map_add, map_mul, map_one, Matrix.aeval_self_charpoly, mul_zero, add_zero]
      using congrArg (aeval M) huv
  have hz : aeval M (cyclotomic 5 ℚ) * (M - 1) = 0 := by
    simpa only [map_mul, map_sub, aeval_X, aeval_X_pow, map_one, hp, sub_self]
      using congrArg (aeval M) (cyclotomic_prime_mul_X_sub_one ℚ 5)
  have hm : M = 1 := sub_eq_zero.mp (by
    calc
      M - 1 = (aeval M u * aeval M (cyclotomic 5 ℚ)) * (M - 1) := by rw [hl, one_mul]
      _ = 0 := by rw [mul_assoc, hz, mul_zero])
  have he : asMatrix A = asMatrix Mat3Z.one := hm.trans matrix_one.symm
  cases A
  simp only [Mat3Z.one, Mat3Z.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply Int.cast_injective (α := ℚ) <;> first
    | exact (congrFun (congrFun he 0) 0)
    | exact (congrFun (congrFun he 0) 1)
    | exact (congrFun (congrFun he 0) 2)
    | exact (congrFun (congrFun he 1) 0)
    | exact (congrFun (congrFun he 1) 1)
    | exact (congrFun (congrFun he 1) 2)
    | exact (congrFun (congrFun he 2) 0)
    | exact (congrFun (congrFun he 2) 1)
    | exact (congrFun (congrFun he 2) 2)

lemma series (ds : List ℕ) (pos : ∀ d ∈ ds, 1 ≤ d) :
    ∃ p : ℤ[X], (∀ k, p.coeff k = poincarePoly ds k) ∧
      p.eval 1 = (2 : ℤ) ^ ds.length ∧ (ds ≠ [] → p.eval (-1) = 0) := by
  induction ds with
  | nil => exact ⟨1, by simp [poincarePoly, coeff_one, eq_comm], by simp, by simp⟩
  | cons d ds ih =>
    obtain ⟨p, hc, h1, _⟩ := ih (fun a ha => pos a (List.mem_cons_of_mem _ ha))
    have hd := pos d List.mem_cons_self
    have ho : Odd (2 * d - 1) := ⟨d - 1, by omega⟩
    refine ⟨p * (1 + X ^ (2 * d - 1)), ?_, ?_, ?_⟩
    · intro k
      simp [poincarePoly, mulOnePlusMonomial, mul_add, coeff_mul_X_pow', hc]
    · simp [h1, pow_succ]
    · simp [ho.neg_one_pow]

lemma eval_sum (p : ℕ → ℤ) (n : ℕ) (x : ℤ) :
    polyEval p n x = ∑ i ∈ Finset.range (n + 1), p i * x ^ i := by
  induction n with
  | zero => simp [polyEval]
  | succ n ih => rw [Finset.sum_range_succ, ← ih, polyEval]

lemma bounds (ds : List ℕ) (pos : ∀ d ∈ ds, 1 ≤ d) :
    poincareDim ds = ds.length + 2 * reflectionCount ds ∧
    poincarePoly ds 0 = 1 ∧
    (∀ k, poincareDim ds < k → poincarePoly ds k = 0) ∧
    (∀ k, k ≤ poincareDim ds → poincarePoly ds k = poincarePoly ds (poincareDim ds - k)) := by
  induction ds with
  | nil =>
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro k hk
      exact if_neg (Nat.ne_of_gt hk)
    · intro k hk
      have hz : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      rfl
  | cons d ds ih =>
    obtain ⟨hd, hzero, hs, hr⟩ := ih (fun a ha => pos a (List.mem_cons_of_mem _ ha))
    have hpos : 1 ≤ d := pos d (List.mem_cons_self)
    generalize hm : 2 * d - 1 = m
    have hmpos : 0 < m := by omega
    simp only [poincareDim, poincarePoly, List.length_cons, reflectionCount, hm,
      mulOnePlusMonomial]
    refine ⟨by omega, by simp [hzero, show ¬m ≤ 0 by omega], ?_, ?_⟩
    · intro k hk
      rw [if_pos (by omega), hs k (by omega), hs (k - m) (by omega), add_zero]
    · intro k hk
      have h₁ : poincarePoly ds k =
          (if m ≤ m + poincareDim ds - k then poincarePoly ds (m + poincareDim ds - k - m) else 0) := by
        by_cases h : k ≤ poincareDim ds
        · rw [if_pos (by omega), hr k h, show m + poincareDim ds - k - m = poincareDim ds - k by omega]
        · rw [if_neg (by omega), hs k (by omega)]
      have h₂ : (if m ≤ k then poincarePoly ds (k - m) else 0) =
          poincarePoly ds (m + poincareDim ds - k) := by
        by_cases h : m ≤ k
        · rw [if_pos h, hr (k - m) (by omega),
            show poincareDim ds - (k - m) = m + poincareDim ds - k by omega]
        · rw [if_neg h, hs (m + poincareDim ds - k) (by omega)]
      rw [h₁, h₂, add_comm]

lemma series_eval (ds : List ℕ) (p : ℤ[X]) (hc : ∀ k, p.coeff k = poincarePoly ds k)
    (hs : ∀ k, poincareDim ds < k → poincarePoly ds k = 0) (x : ℤ) :
    polyEval (poincarePoly ds) (poincareDim ds) x = p.eval x := by
  have hd : p.natDegree ≤ poincareDim ds :=
    natDegree_le_iff_coeff_eq_zero.mpr (by simpa only [hc] using hs)
  rw [eval_sum, eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  simp only [hc]

end OMA.P_mo_147243

open OMA.P_mo_147243

theorem OMA.solution : type_of% @OMA.S_mo_147243.main := by
  refine ⟨obstruction, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · intro G e mul ρ he hmul hinj g hg
    apply hinj
    rw [he]
    apply obstruction
    simpa only [Mat3Z.pow, hmul, Mat3Z.mul, Mat3Z.one, one_mul, zero_mul, zero_add, add_zero]
      using (congrArg ρ hg).trans he
  · refine ⟨⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩,
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩, rfl, ?_, rfl⟩
    intro h
    have hh := congrArg (fun M : Mat3Phi => M.a11.re) h
    change (0 : ℤ) = 1 at hh
    omega
  · intro ds pos
    obtain ⟨hd, hzero, hs, hr⟩ := bounds ds pos
    obtain ⟨p, hc, h1, hn⟩ := series ds pos
    refine ⟨hd, hzero, ?_, hs, hr, (series_eval ds p hc hs 1).trans h1,
      fun h => (series_eval ds p hc hs (-1)).trans (hn h)⟩
    simpa using (hr 0 (Nat.zero_le _)).symm.trans hzero
  · intro k
    by_cases hk : k ≤ 33
    · interval_cases k <;> norm_num [poincarePoly, mulOnePlusMonomial]
    · rw [(bounds [2, 6, 10] (by simp)).2.2.1 k (by change 33 < k; omega)]
      exact (if_neg (by omega)).symm
