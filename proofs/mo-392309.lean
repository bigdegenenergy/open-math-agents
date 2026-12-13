import OMAStatements.S_mo_392309
import Mathlib.Algebra.Ring.GeomSum

open OMA.S_mo_392309
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_392309.main := by
  intro R _ α n hn
  let s := ∑ i ∈ Finset.range n, α ^ i
  have hLeft : (1 - α) * s = 1 := by
    simpa only [s, hn, sub_zero] using mul_neg_geom_sum α n
  have hRight : s * (1 - α) = 1 := by
    simpa only [s, hn, sub_zero] using geom_sum_mul_neg α n
  refine ⟨⟨⟨1 - α, s, hLeft, hRight⟩, rfl⟩, hLeft, hRight, ?_⟩
  intro M _ _ m
  rw [hn, zero_smul]
