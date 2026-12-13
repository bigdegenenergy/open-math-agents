import OMAStatements.S_mo_261893
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Rat.Cast.Lemmas

open OMA.S_mo_261893
open Matrix

namespace OMA.P_mo_261893

variable {K : Type*} [Field K] {n : ℕ}

theorem power_entry (A : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, j ≤ i → A i j = 0) (k : ℕ) (i j : Fin n)
    (hij : j.val < i.val + k) : (A ^ k) i j = 0 := by
  induction k generalizing i j with
  | zero =>
    have hne : i ≠ j := by
      intro he
      subst j
      simp at hij
    simp [Matrix.one_apply, hne]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hlj : j ≤ l
    · rw [h l j hlj, mul_zero]
    · have hlt : l.val < j.val := Fin.lt_def.mp (lt_of_not_ge hlj)
      rw [ih i l (by omega), zero_mul]

theorem power_dim (A : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, j ≤ i → A i j = 0) : A ^ n = 0 := by
  ext i j
  exact power_entry A h n i j (by have := j.isLt; omega)

theorem exp_entry (A : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, j ≤ i → A i j = 0) (i j : Fin n) (hij : j ≤ i) :
    expN n A i j = (1 : Matrix (Fin n) (Fin n) K) i j := by
  have hpos : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hval : j.val ≤ i.val := Fin.le_def.mp hij
  have hr := congrArg Finset.range (Nat.sub_one_add_one_eq_of_pos hpos).symm
  rw [expN, Matrix.sum_apply, hr, Finset.sum_range_succ']
  have hz : (∑ k ∈ Finset.range (n - 1),
      (((k + 1).factorial : K)⁻¹ • A ^ (k + 1)) i j) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [Matrix.smul_apply, power_entry A h (k + 1) i j (by omega), smul_zero]
  rw [hz]
  simp

theorem exp_eq [CharZero K] (A : Matrix (Fin n) (Fin n) K) (h : A ^ n = 0) :
    expN n A = IsNilpotent.exp A := by
  rw [IsNilpotent.exp_eq_sum h, expN]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Rat.cast_smul_eq_qsmul K, Rat.cast_inv_nat]

end OMA.P_mo_261893

open OMA.P_mo_261893

theorem OMA.solution : type_of% @OMA.S_mo_261893.main := by
  intro K _ _ n A B hA
  have hAn := power_dim A hA
  have hu : ∀ i j : Fin n, j < i → expN n A i j = 0 := by
    intro i j h
    rw [exp_entry A hA i j h.le]
    simp [Matrix.one_apply, ne_of_gt h]
  have hd : ∀ i : Fin n, expN n A i i = 1 := by
    intro i
    rw [exp_entry A hA i i le_rfl]
    simp
  refine ⟨hAn, hu, hd, ?_, ?_⟩
  · have ht : (expN n A).IsUpperTriangular := fun {i j} h => hu i j h
    rw [Matrix.det_of_isUpperTriangular ht]
    simp [hd]
  · intro hB hc
    have hBn := power_dim B hB
    have hsum := power_dim (A + B) (fun i j h => by simp [hA i j h, hB i j h])
    rw [exp_eq (A + B) hsum, exp_eq A hAn, exp_eq B hBn]
    exact IsNilpotent.exp_add_of_commute hc ⟨n, hAn⟩ ⟨n, hBn⟩
