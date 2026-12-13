import OMAStatements.S_mo_313094
import Mathlib.Tactic

open OMA.S_mo_313094

theorem OMA.solution : type_of% @OMA.S_mo_313094.main := by
  have hsum (b₁ p m : ℕ) :
      eulerChar b₁ p m + signature p m = 2 * (1 - (b₁ : ℤ) + p) := by
    unfold eulerChar signature
    ring
  have hdim (N : ℕ) (Q : ℤ) (b₁ p m : ℕ) :
      ahsVirtualDim N Q b₁ p m =
        4 * (N : ℤ) * Q - ((N : ℤ) ^ 2 - 1) * (1 - (b₁ : ℤ) + p) := by
    rw [ahsVirtualDim, hsum, Int.mul_ediv_cancel_left _ (by decide)]
  have hcoeff (N : ℕ) (hN : 2 ≤ N) : 1 ≤ (N : ℤ) ^ 2 - 1 := by
    have hNz : (2 : ℤ) ≤ N := by exact_mod_cast hN
    nlinarith [sq_nonneg ((N : ℤ) - 2)]
  refine ⟨?_, hdim, ?_, ?_, ?_⟩
  · intro b₁ p m
    exact ⟨hsum b₁ p m, ⟨1 - (b₁ : ℤ) + p, hsum b₁ p m⟩⟩
  · intro N hN
    refine ⟨(N : ℤ) ^ 2 - 1, 4 * N - 1, ?_, ?_⟩
    · exact lt_of_lt_of_le (by decide) (hcoeff N hN)
    · have hp : (4 * N - 1 : ℕ) + 1 = 4 * N := by omega
      have hcast : ((4 * N - 1 : ℕ) : ℤ) + 1 = 4 * (N : ℤ) := by
        exact_mod_cast hp
      rw [hdim]
      simp only [Nat.cast_zero, sub_zero]
      rw [add_comm (1 : ℤ), hcast]
      ring
  · intro N Q b₁ p m
    rw [hdim, sub_neg]
  · intro N Q M hN
    let p := (4 * (N : ℤ) * Q - M).toNat
    refine ⟨p, ?_⟩
    have hp : 4 * (N : ℤ) * Q - M ≤ (p : ℤ) := Int.self_le_toNat _
    have hnp : 0 ≤ 1 + (p : ℤ) := by omega
    have hbound : 1 + (p : ℤ) ≤ ((N : ℤ) ^ 2 - 1) * (1 + (p : ℤ)) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hcoeff N hN) hnp
    rw [hdim]
    simp only [Nat.cast_zero, sub_zero]
    omega
