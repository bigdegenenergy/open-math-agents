import OMAStatements.S_mo_265689
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_265689
open scoped BigOperators

namespace OMA.P_mo_265689

lemma sumFin_eq_sum (n : Nat) (f : Fin n → Int) :
    sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc]

lemma scale_iff {n : Nat} (m : Int) (F : Fin n → Fin n → Int) :
    (∃ A, matScale m A = F) ↔ ∀ i j, m ∣ F i j := by
  classical
  constructor
  · rintro ⟨A, rfl⟩ i j
    exact ⟨A i j, rfl⟩
  · intro h
    choose A hA using h
    exact ⟨A, funext fun i => funext fun j => (hA i j).symm⟩

lemma matVec_iff {n : Nat} (m : Int) (F : Fin n → Fin n → Int) :
    (∀ v i, m ∣ matVec F v i) ↔ ∀ i j, m ∣ F i j := by
  constructor
  · intro h i j
    have hh := h (fun k => if k = j then 1 else 0) i
    simpa [matVec, sumFin_eq_sum, mul_ite] using hh
  · intro h v i
    rw [matVec, sumFin_eq_sum]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (h i j) _

lemma mat2_eq {A B : Mat2} (h11 : A.a11 = B.a11) (h12 : A.a12 = B.a12)
    (h21 : A.a21 = B.a21) (h22 : A.a22 = B.a22) : A = B := by
  cases A
  cases B
  simp_all only [Mat2.mk.injEq]

lemma frobenius (P : Mat2) (t q : Int)
    (hP : Mat2.add (Mat2.sub (Mat2.mul P P) (Mat2.smul t P))
        (Mat2.smul q Mat2.one) = Mat2.zero) :
    let V := Mat2.sub (Mat2.smul t Mat2.one) P
    Mat2.mul P V = Mat2.smul q Mat2.one ∧
    Mat2.mul V P = Mat2.smul q Mat2.one ∧
    (∀ (a m t' q' : Int) (A : Mat2), m ≥ 1 →
      t - 2 * a = m * t' → a * a - t * a + q = m * m * q' →
      Mat2.smul m A = Mat2.sub P (Mat2.smul a Mat2.one) →
      Mat2.add (Mat2.sub (Mat2.mul A A) (Mat2.smul t' A))
        (Mat2.smul q' Mat2.one) = Mat2.zero) := by
  have h11 := congrArg Mat2.a11 hP
  have h12 := congrArg Mat2.a12 hP
  have h21 := congrArg Mat2.a21 hP
  have h22 := congrArg Mat2.a22 hP
  dsimp [Mat2.add, Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.zero] at h11 h12 h21 h22
  refine ⟨?_, ?_, ?_⟩
  · apply mat2_eq <;> dsimp [Mat2.mul, Mat2.sub, Mat2.smul, Mat2.one]
    · linear_combination -h11
    · linear_combination -h12
    · linear_combination -h21
    · linear_combination -h22
  · apply mat2_eq <;> dsimp [Mat2.mul, Mat2.sub, Mat2.smul, Mat2.one]
    · linear_combination -h11
    · linear_combination -h12
    · linear_combination -h21
    · linear_combination -h22
  · intro a m t' q' A hm ht hq hA
    have hs11 := congrArg Mat2.a11 hA
    have hs12 := congrArg Mat2.a12 hA
    have hs21 := congrArg Mat2.a21 hA
    have hs22 := congrArg Mat2.a22 hA
    simp only [Mat2.smul, Mat2.sub, Mat2.one, mul_one, mul_zero, sub_zero] at hs11 hs12 hs21 hs22
    have he11 : P.a11 = m * A.a11 + a := by linear_combination -hs11
    have he22 : P.a22 = m * A.a22 + a := by linear_combination -hs22
    have ht' : t = m * t' + 2 * a := by linear_combination ht
    have hq' : q = m * m * q' - a * a + (m * t' + 2 * a) * a := by
      linear_combination hq + a * ht
    simp only [he11, ← hs12, ← hs21, he22, ht', hq'] at h11 h12 h21 h22
    have hm0 : m ≠ 0 := by omega
    have hmm : m * m ≠ 0 := mul_ne_zero hm0 hm0
    apply mat2_eq <;>
      dsimp [Mat2.add, Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.zero] <;>
      refine (mul_eq_zero.mp ?_).resolve_left hmm
    · linear_combination h11
    · linear_combination h12
    · linear_combination h21
    · linear_combination h22

end OMA.P_mo_265689

open OMA.P_mo_265689

theorem OMA.solution : type_of% @OMA.S_mo_265689.main := by
  refine ⟨?_, ?_, frobenius, ?_⟩
  · intro n m F _
    exact ⟨(scale_iff _ _).trans (matVec_iff _ _).symm, scale_iff _ _⟩
  · intro n m1 m2 F _ _ h
    simp only [scale_iff, Int.natCast_mul]
    constructor
    · intro hF
      exact ⟨fun i j => dvd_trans (dvd_mul_right _ _) (hF i j),
        fun i j => dvd_trans (dvd_mul_left _ _) (hF i j)⟩
    · rintro ⟨h1, h2⟩ i j
      exact (Nat.Coprime.isCoprime h).mul_dvd (h1 i j) (h2 i j)
  · refine ⟨rfl, rfl, ⟨⟨0, -1, 1, 0⟩, rfl, rfl⟩, ?_⟩
    rintro ⟨A, hA⟩
    have h := congrArg Mat2.a11 hA
    change 2 * A.a11 = -1 at h
    omega
