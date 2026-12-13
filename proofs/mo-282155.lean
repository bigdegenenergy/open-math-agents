import OMAStatements.S_mo_282155
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open OMA.S_mo_282155

theorem OMA.solution : type_of% @OMA.S_mo_282155.main := by
  constructor
  · intro n df α β Hf s t q p v₁ v₂ hsym hdiff
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [fiberFlow]
    · simp only [fiberFlow, Prod.mk.injEq, true_and, add_smul]
      abel
    · simp only [fiberFlow, Prod.mk.injEq, true_and, one_smul, ← hdiff q]
      abel
    · have hbil :
          (∑ i : Fin n, v₁.1 i * (t * ∑ j : Fin n, Hf i j * v₂.1 j)) =
            ∑ i : Fin n, (t * ∑ j : Fin n, Hf i j * v₁.1 j) * v₂.1 i := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hsym j i]
        ring
      change
        (∑ i : Fin n, (v₁.1 i * (v₂.2 i + t * ∑ j : Fin n, Hf i j * v₂.1 j) -
          (v₁.2 i + t * ∑ j : Fin n, Hf i j * v₁.1 j) * v₂.1 i)) = sympForm v₁ v₂
      calc
        _ = ∑ i : Fin n, ((v₁.1 i * v₂.2 i - v₁.2 i * v₂.1 i) +
            v₁.1 i * (t * ∑ j : Fin n, Hf i j * v₂.1 j) -
            (t * ∑ j : Fin n, Hf i j * v₁.1 j) * v₂.1 i) := by
              apply Finset.sum_congr rfl
              intro i _
              ring
        _ = sympForm v₁ v₂ := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hbil, add_sub_cancel_right]
          rfl
    · simp [sympForm, Finset.sum_neg_distrib]
  · intro action action' F F' haction hcont hperiod hF hFcont hloop
    have hzero (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : action' t = 0 := by
      rw [hperiod t ht,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (hF t ht) (hFcont t ht).intervalIntegrable,
        hloop t ht, sub_self]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt haction hcont.intervalIntegrable
    have hIntegral : (∫ t in (0 : ℝ)..1, action' t) = 0 := by
      calc
        _ = ∫ _t in (0 : ℝ)..1, (0 : ℝ) :=
          intervalIntegral.integral_congr hzero
        _ = 0 := by simp
    exact sub_eq_zero.mp (h.symm.trans hIntegral)
