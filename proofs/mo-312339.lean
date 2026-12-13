import OMAStatements.S_mo_312339
import Mathlib.Tactic.NoncommRing

open OMA.S_mo_312339

theorem OMA.solution : type_of% @OMA.S_mo_312339.main := by
  intro B _ σ d c hInv hOdd hLeib hc hClosed hSquare
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    simp only [hSquare]
    noncomm_ring
  · intro b
    simp only [map_sub, hLeib, hc, hClosed, zero_mul, mul_zero, zero_add, add_zero]
  · intro α hα
    have hEven : σ (d α) = d α := by
      rw [hOdd, hα, map_neg, neg_neg]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x
      simp only [map_sub, map_add, map_mul, hOdd, hα, hInv]
      noncomm_ring
    · intro a b
      simp only [hLeib, map_mul]
      noncomm_ring
    · simp only [map_add, map_mul, hc, hEven, hα, neg_mul_neg]
    · simp only [map_add, map_mul, hLeib, hc, hEven, hα, neg_mul_neg,
        hClosed, hSquare]
      noncomm_ring
    · intro b
      simp only [map_sub, map_add, map_mul, hLeib, hOdd, hα, hInv, hSquare]
      noncomm_ring
