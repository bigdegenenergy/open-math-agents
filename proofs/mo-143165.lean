import OMAStatements.S_mo_143165
import Mathlib.Tactic.Ring

open OMA.S_mo_143165
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_143165.main := by
  constructor
  · intro R _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f g
      apply PowerSeries.ext
      intro n
      simp only [thetaOp, coeff_mk, map_add, mul_add]
    · intro r f
      apply PowerSeries.ext
      intro n
      simp only [thetaOp, coeff_mk, coeff_smul, smul_eq_mul]
      ring
    · intro f g
      apply PowerSeries.ext
      intro n
      simp only [thetaOp, map_add, coeff_mk, coeff_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      have hn := congrArg (fun k : ℕ => (k : R)) (Finset.mem_antidiagonal.mp hp)
      rw [Nat.cast_add] at hn
      rw [← hn]
      ring
    · intro n
      apply PowerSeries.ext
      intro m
      simp only [thetaOp, coeff_mk, coeff_smul, smul_eq_mul, coeff_X_pow]
      by_cases h : m = n
      · subst m
        rfl
      · simp [h]
  · intro R _ _ _ f
    constructor
    · intro h
      refine ⟨coeff 0 f, PowerSeries.ext ?_⟩
      intro n
      by_cases hn : n = 0
      · subst n
        rw [coeff_zero_C]
      · have hz := congrArg (fun g : PowerSeries R => coeff n g) h
        simp only [thetaOp, coeff_mk, map_zero] at hz
        rw [coeff_C_of_ne_zero hn]
        exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hn)
    · rintro ⟨c, rfl⟩
      apply PowerSeries.ext
      intro n
      simp only [thetaOp, coeff_mk, map_zero, coeff_C]
      split <;> simp_all
