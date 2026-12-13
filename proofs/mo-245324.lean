import OMAStatements.S_mo_245324
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

open OMA.S_mo_245324

theorem OMA.solution : type_of% @OMA.S_mo_245324.main := by
  intro A _ _ _ _ F hstar hFF
  let c : ℂ := 1 / 2
  let Q : A := 1 + F
  let R : A := 1 - F
  let P : A := c • Q
  let M : A := c • R
  change P * P = P ∧ M * M = M ∧ star P = P ∧ star M = M ∧
    P + M = 1 ∧ P * M = 0 ∧ M * P = 0 ∧ P - M = F ∧
    ∀ a : A, F * a - a * F = (2 : ℂ) • (P * a * M - M * a * P)
  have hc : c * (2 : ℂ) = 1 := by norm_num [c]
  have hconj : star c = c := by simp [c, star_div₀]
  have half_double (x : A) : c • ((2 : ℂ) • x) = x := by
    rw [smul_smul, hc, one_smul]
  have hQQ : Q * Q = (2 : ℂ) • Q := by
    dsimp [Q]
    rw [two_smul, add_mul, mul_add, mul_add, hFF]
    noncomm_ring
  have hRR : R * R = (2 : ℂ) • R := by
    dsimp [R]
    rw [two_smul, sub_mul, mul_sub, mul_sub, hFF]
    noncomm_ring
  have hQR : Q * R = 0 := by
    dsimp [Q, R]
    rw [add_mul, mul_sub, mul_sub, hFF]
    noncomm_ring
  have hRQ : R * Q = 0 := by
    dsimp [Q, R]
    rw [sub_mul, mul_add, mul_add, hFF]
    noncomm_ring
  have hsum : P + M = 1 := by
    change c • Q + c • R = 1
    rw [← smul_add, show Q + R = (2 : ℂ) • (1 : A) by
      dsimp [Q, R]
      rw [two_smul]
      noncomm_ring, half_double]
  have hdiff : P - M = F := by
    change c • Q - c • R = F
    rw [← smul_sub, show Q - R = (2 : ℂ) • F by
      dsimp [Q, R]
      rw [two_smul]
      noncomm_ring, half_double]
  refine ⟨?_, ?_, ?_, ?_, hsum, ?_, ?_, hdiff, ?_⟩
  · change (c • Q) * (c • Q) = c • Q
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hQQ, half_double]
  · change (c • R) * (c • R) = c • R
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hRR, half_double]
  · simp [P, Q, star_smul, hconj, hstar]
  · simp [M, R, star_smul, hconj, hstar]
  · change (c • Q) * (c • R) = 0
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hQR, smul_zero, smul_zero]
  · change (c • R) * (c • Q) = 0
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hRQ, smul_zero, smul_zero]
  · intro a
    calc
      F * a - a * F =
          (P - M) * a * (P + M) - (P + M) * a * (P - M) := by
        rw [hsum, hdiff, mul_one, one_mul]
      _ = (2 : ℂ) • (P * a * M - M * a * P) := by
        rw [two_smul]
        noncomm_ring
