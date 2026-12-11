import OMAStatements.S_arxiv_1912_03534

open OMA.S_arxiv_1912_03534
open scoped ENNReal

namespace OMA.P_arxiv_1912_03534

lemma square_step (a b : ℂ) :
    magnitude (a + b) ^ 2 ≤
      magnitude a ^ 2 + magnitude b ^ 2 + 2 * (magnitude b * magnitude a) := by
  have h : magnitude (a + b) ≤ magnitude a + magnitude b := by
    unfold magnitude
    rw [← ENNReal.coe_add, ENNReal.coe_le_coe]
    exact nnnorm_add_le a b
  calc
    _ ≤ (magnitude a + magnitude b) ^ 2 := pow_le_pow_left' h 2
    _ = _ := by ring

lemma block_bound (g : ℕ → ℝ≥0∞) :
    (∑' j, g j) ≤ ∑' k : ℕ, ∑ p : Fin (2 * k + 1), g (k ^ 2 + p) := by
  let block : ℕ → (Σ k : ℕ, Fin (2 * k + 1)) := fun j =>
    ⟨j.sqrt, ⟨j - j.sqrt ^ 2, by
      have h := Nat.lt_succ_sqrt' j
      rw [show j.sqrt.succ ^ 2 = j.sqrt ^ 2 + (2 * j.sqrt + 1) by
        rw [Nat.succ_eq_add_one]
        ring] at h
      omega⟩⟩
  let index : (Σ k : ℕ, Fin (2 * k + 1)) → ℕ := fun p => p.1 ^ 2 + p.2
  have hindex (j : ℕ) : index (block j) = j := by
    exact Nat.add_sub_of_le (Nat.le_sqrt'.mp le_rfl)
  calc
    (∑' j, g j) = ∑' j, g (index (block j)) := by simp only [hindex]
    _ ≤ ∑' p, g (index p) :=
      ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h => by
        simpa only [hindex] using congrArg index h) _
    _ = _ := by
      rw [ENNReal.tsum_sigma']
      simp only [index, tsum_fintype]

end OMA.P_arxiv_1912_03534

open OMA.P_arxiv_1912_03534

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_03534.main := by
  intro F hF
  let a := fun j => magnitude (firstDifference F j) ^ 2
  let b := fun j => magnitude (firstDifference F j) * magnitude (F j)
  have hprefix (n : ℕ) :
      magnitude (F n) ^ 2 ≤
        (∑ j ∈ Finset.range n, a j) + 2 * (∑ j ∈ Finset.range n, b j) := by
    induction n with
    | zero => simp [hF, magnitude]
    | succ n ih =>
      have heq : F (n + 1) = F n + firstDifference F n := by
        simp [firstDifference, add_sub_cancel]
      calc
        magnitude (F (n + 1)) ^ 2 ≤ magnitude (F n) ^ 2 + a n + 2 * b n := by
          rw [heq]
          exact square_step _ _
        _ ≤ ((∑ j ∈ Finset.range n, a j) + 2 * (∑ j ∈ Finset.range n, b j)) +
            a n + 2 * b n := add_le_add_left (add_le_add_left ih _) _
        _ = _ := by rw [Finset.sum_range_succ, Finset.sum_range_succ]; ring
  apply iSup_le
  intro q
  exact (hprefix q).trans (add_le_add (ENNReal.sum_le_tsum _)
    (mul_le_mul_of_nonneg_left ((ENNReal.sum_le_tsum _).trans (block_bound b)) zero_le))
