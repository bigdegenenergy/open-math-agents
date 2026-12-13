import OMAStatements.S_mo_177149

open OMA.S_mo_177149

theorem OMA.solution : type_of% @OMA.S_mo_177149.main := by
  intro E _ _
  have bound (P : E →L[ℝ] E) (h : P.comp P = P) (hne : P ≠ 0) :
      (1 : ℝ) ≤ ‖P‖ := by
    have hex : ∃ x : E, P x ≠ 0 := by
      by_contra! hz
      apply hne
      ext x
      simpa using hz x
    obtain ⟨x, hx⟩ := hex
    have hfix : P (P x) = P x :=
      congrArg (fun T : E →L[ℝ] E => T x) h
    have hop := P.le_opNorm (P x)
    rw [hfix] at hop
    apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx)).mp
    simpa only [one_mul] using hop
  refine ⟨bound, ?_, ?_⟩
  · intro P h
    dsimp
    have hQ : (ContinuousLinearMap.id ℝ E - P).comp
        (ContinuousLinearMap.id ℝ E - P) = ContinuousLinearMap.id ℝ E - P := by
      ext x
      have hfix : P (P x) = P x :=
        congrArg (fun T : E →L[ℝ] E => T x) h
      simp [ContinuousLinearMap.comp_apply, map_sub, hfix]
    refine ⟨hQ, fun hne => bound _ hQ ?_⟩
    intro hz
    exact hne (sub_eq_zero.mp hz).symm
  · intro P B hid hex hB
    obtain ⟨m, hm⟩ := hex
    exact (bound (P m) (hid m) hm).trans (hB m)
