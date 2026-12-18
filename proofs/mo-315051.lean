import OMAStatements.S_mo_315051

open OMA.S_mo_315051
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_315051.main := by
  intro K hc hn s hs
  let pieces (i n : ℕ) := (s ∩ K i) ∩ Icc (-(n : ℝ)) (n : ℝ)
  have hcover : s = ⋃ i, ⋃ n, pieces i n := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
      obtain ⟨n, hn'⟩ := exists_nat_ge |x|
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨n, ⟨⟨hx, hi⟩, abs_le.mp hn'⟩⟩⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨n, hpiece⟩ := mem_iUnion.mp hi
      exact hpiece.1.1
  rw [hcover]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun n => ?_
  apply MeasurableSpace.measurableSet_generateFrom
  change Bornology.IsBounded (pieces i n) ∧ volume (frontier (pieces i n)) = 0
  refine ⟨(Metric.isBounded_Icc _ _).subset (fun _ hx => hx.2), ?_⟩
  apply measure_mono_null _ (hn i)
  exact frontier_subset_closure.trans (closure_minimal (fun _ hx => hx.1.2) (hc i))
