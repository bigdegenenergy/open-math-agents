import OMAStatements.S_mo_169153

open OMA.S_mo_169153
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_169153.main := by
  intro E _ _ _ D k M_D M_E A C hDense hD hE hLocal
  have hIdentity (u : D) :
      A u = ∑ i : Fin k, ∑ j : Fin k, M_E i (A (M_D j u)) := by
    symm
    calc
      (∑ i : Fin k, ∑ j : Fin k, M_E i (A (M_D j u))) =
          ∑ i : Fin k, M_E i (A (∑ j : Fin k, M_D j u)) := by
        simp only [map_sum]
      _ = A u := by rw [hD, hE]
  let B : ℝ := ∑ i : Fin k, ∑ j : Fin k, C i j
  have hBound (u : D) : ‖A u‖ ≤ B * ‖(u : E)‖ := by
    calc
      ‖A u‖ = ‖∑ i : Fin k, ∑ j : Fin k, M_E i (A (M_D j u))‖ :=
        congrArg norm (hIdentity u)
      _ ≤ ∑ i : Fin k, ‖∑ j : Fin k, M_E i (A (M_D j u))‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, C i j * ‖(u : E)‖ := by
        refine Finset.sum_le_sum (fun i _ => (norm_sum_le _ _).trans ?_)
        exact Finset.sum_le_sum fun j _ => hLocal i j u
      _ = B * ‖(u : E)‖ := by simp only [B, Finset.sum_mul]
  have hRange : DenseRange D.subtype := by
    simpa only [DenseRange, Submodule.coe_subtype, Subtype.range_coe_subtype] using (show Dense {x : E | x ∈ D} from hDense)
  refine ⟨hIdentity, hBound, A.extendOfNorm D.subtype, ⟨?_, ?_⟩, ?_⟩
  · exact LinearMap.extendOfNorm_eq hRange ⟨B, hBound⟩
  · exact LinearMap.norm_extendOfNorm_apply_le hRange B hBound
  · intro g hg
    symm
    apply LinearMap.extendOfNorm_unique hRange B hBound
    ext u
    exact hg.1 u
