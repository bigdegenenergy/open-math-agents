import OMAStatements.S_mo_59321
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_mo_59321
open scoped BigOperators

namespace OMA.P_mo_59321

lemma twiceRowContent (i n : ℕ) :
    2 * (∑ j ∈ Finset.range n, ((j : ℤ) - i)) =
      (n : ℤ) * ((n : ℤ) - 2 * i - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

lemma sumByRow (ν : YoungDiagram) :
    (∑ b ∈ ν.cells, ((b.2 : ℤ) - b.1)) =
      ∑ i ∈ Finset.range (ν.colLen 0), ∑ j ∈ Finset.range (ν.rowLen i),
        ((j : ℤ) - i) := by
  refine Finset.sum_finset_product' ν.cells (Finset.range (ν.colLen 0))
    (fun i => Finset.range (ν.rowLen i)) ?_ (f := fun i j => (j : ℤ) - i)
  rintro ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, Finset.mem_range]
  exact ⟨fun h => ⟨YoungDiagram.mem_iff_lt_colLen.mp (ν.up_left_mem le_rfl (Nat.zero_le j) h),
    YoungDiagram.mem_iff_lt_rowLen.mp h⟩, fun h => YoungDiagram.mem_iff_lt_rowLen.mpr h.2⟩

lemma eigenvalueContent (ν : YoungDiagram) :
    cutAndJoinEigenvalue ν = 2 * ∑ b ∈ ν.cells, ((b.2 : ℤ) - b.1) := by
  rw [cutAndJoinEigenvalue, sumByRow, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => (twiceRowContent i (ν.rowLen i)).symm)

lemma transposeContent (ν : YoungDiagram) :
    (∑ b ∈ ν.transpose.cells, ((b.2 : ℤ) - b.1)) =
      -(∑ b ∈ ν.cells, ((b.2 : ℤ) - b.1)) := by
  change (∑ b ∈ ν.cells.map (Equiv.prodComm ℕ ℕ).toEmbedding, ((b.2 : ℤ) - b.1)) = _
  rw [Finset.sum_map, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _
  change (b.1 : ℤ) - b.2 = -((b.2 : ℤ) - b.1)
  ring

end OMA.P_mo_59321

open OMA.P_mo_59321

theorem OMA.solution : type_of% @OMA.S_mo_59321.main := by
  intro ν
  refine ⟨eigenvalueContent ν, ?_⟩
  rw [eigenvalueContent ν.transpose, eigenvalueContent ν, transposeContent]
  ring
