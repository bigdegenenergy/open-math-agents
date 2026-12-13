import OMAStatements.S_mo_187527
import Mathlib.Tactic

open OMA.S_mo_187527

theorem OMA.solution : type_of% @OMA.S_mo_187527.main := by
  intro E _ _ φ hone hzero
  have powPos (n : ℕ) : 0 < (2 : ℝ) ^ n := by positivity
  have powMono {m n : ℕ} (h : m ≤ n) : (2 : ℝ) ^ m ≤ 2 ^ n :=
    pow_le_pow_right₀ (by norm_num) h
  have scaledNorm (n : ℕ) (ξ : E) :
      ‖((2 : ℝ) ^ (-(n : ℤ))) • ξ‖ = ‖ξ‖ / (2 : ℝ) ^ n := by
    rw [zpow_neg, zpow_natCast, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (powPos n)), div_eq_inv_mul]
  have piece (j : ℕ) (ξ : E) :
      dyadicPiece φ (j + 1) ξ =
        φ (((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) • ξ) -
          φ (((2 : ℝ) ^ (-(j : ℤ))) • ξ) := by
    rw [dyadicPiece, Int.natCast_succ]
  have annulus (j : ℕ) (ξ : E)
      (h : ‖ξ‖ ≤ (2 : ℝ) ^ j ∨ (2 : ℝ) ^ (j + 2) ≤ ‖ξ‖) :
      dyadicPiece φ (j + 1) ξ = 0 := by
    rw [piece]
    rcases h with h | h
    · have small (n : ℕ) (hn : j ≤ n) :
          ‖((2 : ℝ) ^ (-(n : ℤ))) • ξ‖ ≤ 1 := by
        rw [scaledNorm, div_le_iff₀ (powPos n), one_mul]
        exact h.trans (powMono hn)
      rw [hone _ (small (j + 1) (Nat.le_succ j)), hone _ (small j le_rfl), sub_self]
    · have large (n : ℕ) (hn : n + 1 ≤ j + 2) :
          2 ≤ ‖((2 : ℝ) ^ (-(n : ℤ))) • ξ‖ := by
        rw [scaledNorm, le_div_iff₀ (powPos n), mul_comm 2, ← pow_succ]
        exact (powMono hn).trans h
      rw [hzero _ (large (j + 1) le_rfl), hzero _ (large j (Nat.le_succ _)), sub_self]
  have telescope (N : ℕ) (ξ : E) :
      ∑ k ∈ Finset.range (N + 1), dyadicPiece φ k ξ =
        φ (((2 : ℝ) ^ (-(N : ℤ))) • ξ) := by
    induction N with
    | zero => simp [dyadicPiece]
    | succ N ih =>
        rw [Finset.sum_range_succ, ih, piece]
        abel
  refine ⟨annulus, telescope, ?_⟩
  intro ξ
  obtain ⟨N, hN⟩ := exists_nat_gt ‖ξ‖
  have castBound : (N : ℝ) < 2 ^ N := by exact_mod_cast N.lt_two_pow_self
  have normBound := hN.le.trans castBound.le
  have finiteSum : HasSum (fun k => dyadicPiece φ k ξ)
      (∑ k ∈ Finset.range (N + 1), dyadicPiece φ k ξ) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    have hk' : N + 1 ≤ k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    cases k with
    | zero => omega
    | succ j =>
        exact annulus j ξ (Or.inl (normBound.trans (powMono (by omega : N ≤ j))))
  have cutoff : φ (((2 : ℝ) ^ (-(N : ℤ))) • ξ) = 1 := by
    apply hone
    rw [scaledNorm, div_le_iff₀ (powPos N), one_mul]
    exact normBound
  rw [telescope N ξ, cutoff] at finiteSum
  exact ⟨finiteSum, finiteSum.tsum_eq⟩
