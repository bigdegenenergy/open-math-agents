import OMAReductions.R_Erdos101_erdos_101_R13_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
Markov averaging. Split the sum by `c = (α / 2) * M ≤ w i`. The rich part is at most
`#rich * M`, the poor part at most `#I * c ≤ M ^ 2 * c = (α / 2) * M ^ 3`. So
`α * M ^ 3 ≤ #rich * M + (α / 2) * M ^ 3`, and dividing by `M > 0` gives the claim.
-/

namespace OMA.E101MarkovProof

lemma key {ι : Type*} (α : ℝ) (M : ℕ) (I : Finset ι) (w : ι → ℕ) (hα : 0 < α) (hM : 0 < M)
    (hI : (I.card : ℝ) ≤ (M : ℝ) ^ 2) (hw : ∀ i ∈ I, w i ≤ M)
    (hsum : α * (M : ℝ) ^ 3 ≤ ∑ i ∈ I, (w i : ℝ)) :
    (α / 2) * (M : ℝ) ^ 2 ≤ ((I.filter (fun i => (α / 2) * (M : ℝ) ≤ (w i : ℝ))).card : ℝ) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hc0 : 0 ≤ (α / 2) * (M : ℝ) := by positivity
  set c := (α / 2) * (M : ℝ) with hcdef
  have hsplit := Finset.sum_filter_add_sum_filter_not I (fun i => c ≤ (w i : ℝ))
    (fun i => (w i : ℝ))
  have h1 : ∑ i ∈ I.filter (fun i => c ≤ (w i : ℝ)), (w i : ℝ) ≤
      ((I.filter (fun i => c ≤ (w i : ℝ))).card : ℝ) * M := by
    have := Finset.sum_le_card_nsmul (I.filter (fun i => c ≤ (w i : ℝ))) (fun i => (w i : ℝ))
      (M : ℝ) (fun i hi => by exact_mod_cast hw i (Finset.mem_filter.mp hi).1)
    simpa [nsmul_eq_mul] using this
  have h2 : ∑ i ∈ I.filter (fun i => ¬ c ≤ (w i : ℝ)), (w i : ℝ) ≤ (I.card : ℝ) * c := by
    calc ∑ i ∈ I.filter (fun i => ¬ c ≤ (w i : ℝ)), (w i : ℝ)
        ≤ ((I.filter (fun i => ¬ c ≤ (w i : ℝ))).card : ℝ) * c := by
          have := Finset.sum_le_card_nsmul (I.filter (fun i => ¬ c ≤ (w i : ℝ)))
            (fun i => (w i : ℝ)) c
            (fun i hi => le_of_lt (not_le.mp (Finset.mem_filter.mp hi).2))
          simpa [nsmul_eq_mul] using this
      _ ≤ (I.card : ℝ) * c := by
          apply mul_le_mul_of_nonneg_right _ hc0
          exact_mod_cast Finset.card_filter_le I _
  have hc : (I.card : ℝ) * c ≤ (α / 2) * (M : ℝ) ^ 3 := by
    calc (I.card : ℝ) * c ≤ (M : ℝ) ^ 2 * c := mul_le_mul_of_nonneg_right hI hc0
      _ = (α / 2) * (M : ℝ) ^ 3 := by rw [hcdef]; ring
  have key2 : (α / 2) * (M : ℝ) ^ 3 ≤
      ((I.filter (fun i => c ≤ (w i : ℝ))).card : ℝ) * M := by
    linarith
  have h3 : (α / 2) * (M : ℝ) ^ 2 * M ≤ ((I.filter (fun i => c ≤ (w i : ℝ))).card : ℝ) * M := by
    calc (α / 2) * (M : ℝ) ^ 2 * M = (α / 2) * (M : ℝ) ^ 3 := by ring
      _ ≤ _ := key2
  exact le_of_mul_le_mul_right h3 hMpos

end OMA.E101MarkovProof

open OMA.E101MarkovProof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R13_H2_R1_H3_R1_H2_R1.H1 := by
  intro α M I w hα hM hI hw hsum
  convert key α M I w hα hM hI hw hsum
