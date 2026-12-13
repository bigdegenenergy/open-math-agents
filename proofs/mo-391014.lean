import OMAStatements.S_mo_391014

open OMA.S_mo_391014

namespace OMA.P_mo_391014

private theorem subsetHull (K : Set ℂ) (hK : IsCompact K) : K ⊆ polyHull K := by
  intro z hz p
  exact le_csSup (hK.bddAbove_image p.continuous.norm.continuousOn) (Set.mem_image_of_mem _ hz)

private theorem hullEmpty : polyHull (∅ : Set ℂ) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have h := hz (1 : Polynomial ℂ)
  have hbad : (1 : ℝ) ≤ 0 := by simpa [Real.sSup_empty] using h
  exact (not_le_of_gt zero_lt_one) hbad

end OMA.P_mo_391014

open OMA.P_mo_391014

theorem OMA.solution : type_of% @OMA.S_mo_391014.main := by
  refine ⟨subsetHull, ?_, ?_, ?_⟩
  · intro K L hL hKL
    by_cases hK : K.Nonempty
    · intro z hz p
      exact (hz p).trans (csSup_le_csSup
        (hL.bddAbove_image p.continuous.norm.continuousOn) (hK.image _) (Set.image_mono hKL))
    · rw [Set.not_nonempty_iff_eq_empty.mp hK, hullEmpty]
      exact Set.empty_subset _
  · intro K hK
    by_cases h : K.Nonempty
    · have hHull : (polyHull K).Nonempty := h.mono (subsetHull K hK)
      have supEq (p : Polynomial ℂ) :
          sSup ((fun w => ‖p.eval w‖) '' polyHull K) =
            sSup ((fun w => ‖p.eval w‖) '' K) := by
        have bound : ∀ b ∈ (fun w => ‖p.eval w‖) '' polyHull K,
            b ≤ sSup ((fun w => ‖p.eval w‖) '' K) := by
          rintro _ ⟨w, hw, rfl⟩
          exact hw p
        exact le_antisymm (csSup_le (hHull.image _) bound)
          (csSup_le_csSup ⟨_, bound⟩ (h.image _) (Set.image_mono (subsetHull K hK)))
      ext z
      change (∀ p : Polynomial ℂ, ‖p.eval z‖ ≤
        sSup ((fun w => ‖p.eval w‖) '' polyHull K)) ↔ _
      simp only [supEq]
      rfl
    · rw [Set.not_nonempty_iff_eq_empty.mp h, hullEmpty, hullEmpty]
  · intro c r
    by_cases hr : 0 ≤ r
    · refine Set.Subset.antisymm ?_ (subsetHull _ (isCompact_closedBall c r))
      intro z hz
      have hc : c ∈ Metric.closedBall c r := Metric.mem_closedBall_self hr
      let p : Polynomial ℂ := Polynomial.X - Polynomial.C c
      have evalP (w : ℂ) : ‖p.eval w‖ = dist w c := by
        simp only [p, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, dist_eq_norm]
      have bound : sSup ((fun w => ‖p.eval w‖) '' Metric.closedBall c r) ≤ r := by
        apply csSup_le ((Set.nonempty_of_mem hc).image _)
        rintro _ ⟨w, hw, rfl⟩
        change ‖p.eval w‖ ≤ r
        rw [evalP]
        exact Metric.mem_closedBall.mp hw
      exact Metric.mem_closedBall.mpr ((evalP z).symm ▸ (hz p).trans bound)
    · rw [Metric.closedBall_of_neg (lt_of_not_ge hr), hullEmpty]
