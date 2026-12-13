import OMAStatements.S_mo_44152
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_44152

theorem OMA.solution : type_of% @OMA.S_mo_44152.main := by
  intro K _ _ q q' hq
  refine ⟨?_, ?_, ?_⟩
  · simp [derivCoeff]
  · intro n hn
    cases n with
    | zero => cases hn
    | succ k =>
      simp only [derivCoeff, Nat.factorial_succ k, Nat.cast_mul, ← inv_pow]
      rw [pow_succ (-1 : K) k, pow_succ q⁻¹ (k + 1)]
      ring
  · have hbase : 1 - q' * q⁻¹ = (-1 : K) * (q⁻¹ * (q' - q)) := by
      rw [mul_sub, mul_comm q⁻¹ q, mul_inv_cancel₀ hq]
      ring
    intro N
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := (Finset.mem_Icc.mp hi).1
    cases i with
    | zero => cases hi'
    | succ k =>
      have hk : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      simp only [derivCoeff, Nat.factorial_succ k, Nat.cast_mul, ← inv_pow, hbase, mul_pow]
      rw [pow_succ (-1 : K) k]
      field_simp [hk, hf]
      <;> ring
