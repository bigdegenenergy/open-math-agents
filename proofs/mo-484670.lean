import OMAStatements.S_mo_484670

open OMA.S_mo_484670

theorem OMA.solution : type_of% @OMA.S_mo_484670.main := by
  intro V _ _ G _
  refine ⟨G.isSymm_lapMatrix ℝ, ?_, G.lapMatrix_mulVec_const_eq_zero, ?_, ?_⟩
  · intro x
    have h := G.lapMatrix_toLinearMap₂' ℝ x
    rw [Matrix.toLinearMap₂'_apply', div_eq_mul_inv, mul_comm, ← one_div] at h
    exact ⟨h, by rw [h]; positivity⟩
  · intro x
    exact G.lapMatrix_mulVec_eq_zero_iff_forall_adj
  · intro hG x
    rw [G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
    constructor
    · intro h
      obtain ⟨v⟩ := hG.nonempty
      exact ⟨x v, fun w => h w v (hG w v)⟩
    · rintro ⟨c, hc⟩ u v _
      exact (hc u).trans (hc v).symm
