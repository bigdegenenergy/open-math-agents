import OMAStatements.S_mo_149532
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.Set.Disjoint

open OMA.S_mo_149532

theorem OMA.solution : type_of% @OMA.S_mo_149532.main := by
  classical
  intro Ω _
  let wf : WellFounded (@WellOrderingRel Ω) := WellOrderingRel.isWellOrder.wf
  let P (X A : Set Ω) : ℝ :=
    if hA : A.Nonempty then if wf.min A hA ∈ X then 1 else 0 else 0
  have eval (X A : Set Ω) (hA : A.Nonempty) :
      P X A = if wf.min A hA ∈ X then 1 else 0 := by
    simp [P, hA]
  refine ⟨P, ?_, ?_⟩
  · intro A hA
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro X
      rw [eval X A hA]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    · simp [eval _ A hA]
    · simp [eval A A hA, wf.min_mem A hA]
    · simp [eval _ A hA]
    · intro X Y hXY
      rw [eval _ A hA, eval X A hA, eval Y A hA]
      by_cases hX : wf.min A hA ∈ X
      · have hY := Set.disjoint_left.mp hXY hX
        simp [Set.mem_union, hX, hY]
      · by_cases hY : wf.min A hA ∈ Y <;> simp [Set.mem_union, hX, hY]
  · intro A B C hAB hBC hB hC
    rw [eval A B hB, eval B C hC, eval A C hC]
    by_cases h : wf.min C hC ∈ B
    · have hmin : wf.min B hB = wf.min C hC :=
        wf.min_eq_of_forall_not_lt h (fun x hx => wf.not_lt_min C (hBC hx))
      simp [h, hmin]
    · have hn : wf.min C hC ∉ A := fun hx => h (hAB hx)
      simp [h, hn]
