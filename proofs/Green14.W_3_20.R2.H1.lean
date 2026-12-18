import OMAReductions.R_Green14_W_3_20_R2

/-! The restriction step for the computation of `W 3 20`.
Credit: @bigdegenenergy -/

open Green14 Set

theorem OMA.solution : OMA.R_Green14_W_3_20_R2.H1 := by
  intro hw c hblue
  have hn : (mixedMonoAPGuaranteeSet 3 19).Nonempty := by
    by_contra! he
    have hzero : W 3 19 = 0 := by
      unfold W
      rw [he, Nat.sInf_empty]
    omega
  have h349 : 349 ∈ mixedMonoAPGuaranteeSet 3 19 := by
    rw [← hw]
    exact Nat.sInf_mem hn
  have hle : (349 : ℕ) ≤ 389 := by decide
  let c' : Icc 1 (349 : ℕ) → Fin 2 :=
    fun x => c ⟨x.val, x.property.1, x.property.2.trans hle⟩
  rcases (show ∀ d : Icc 1 (349 : ℕ) → Fin 2, _ from h349) c' with hred | h19
  · obtain ⟨s, hs, hc⟩ := OMA.R_Green14_W_3_20_R2.liftAP hle c 0 hred
    exact ⟨s, hs, fun x hx => (hc x hx).2⟩
  · exact (hblue (OMA.R_Green14_W_3_20_R2.liftAP hle c 1 h19)).elim
