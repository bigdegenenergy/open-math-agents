import OMAStatements.S_mo_187807
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open OMA.S_mo_187807

theorem OMA.solution : type_of% @OMA.S_mo_187807.main := by
  have term_le (α : Fin 3 → Bool) (k : Fin 3 → ℤ) (i : Fin 3) :
      shiftedMom α k i ^ 2 ≤ diracEigSq α k := by
    unfold diracEigSq
    exact Finset.single_le_sum (fun j _ => sq_nonneg (shiftedMom α k j))
      (Finset.mem_univ i)
  have gap (α : Fin 3 → Bool) (k : Fin 3 → ℤ)
      (h : ∃ i, α i = false) : (1 / 4 : ℝ) ≤ diracEigSq α k := by
    obtain ⟨i, hi⟩ := h
    refine le_trans ?_ (term_le α k i)
    simp only [shiftedMom, hi, Bool.false_eq_true, if_false]
    have hki : k i ≤ -1 ∨ 0 ≤ k i := by omega
    rcases hki with hneg | hnonneg
    · have hr : (k i : ℝ) ≤ -1 := by exact_mod_cast hneg
      nlinarith [sq_nonneg ((k i : ℝ) + 1)]
    · have hr : (0 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hnonneg
      nlinarith [sq_nonneg (k i : ℝ)]
  have trivial_mode (k : Fin 3 → ℤ) :
      diracEigSq (fun _ => true) k = 0 ↔ k = 0 := by
    constructor
    · intro h
      funext i
      have hle := term_le (fun _ => true) k i
      rw [h] at hle
      have hs := le_antisymm hle (sq_nonneg (shiftedMom (fun _ => true) k i))
      have hr : (k i : ℝ) = 0 := by
        simpa [shiftedMom] using (sq_eq_zero_iff.mp hs)
      change k i = 0
      exact_mod_cast hr
    · rintro rfl
      simp [diracEigSq, shiftedMom]
  refine ⟨gap, trivial_mode, fun α => ?_⟩
  constructor
  · rintro ⟨k, hk⟩ i
    cases hi : α i with
    | false =>
      have h := gap α k ⟨i, hi⟩
      rw [hk] at h
      norm_num at h
    | true => rfl
  · intro h
    have hα : α = fun _ => true := funext h
    rw [hα]
    exact ⟨0, (trivial_mode 0).2 rfl⟩
