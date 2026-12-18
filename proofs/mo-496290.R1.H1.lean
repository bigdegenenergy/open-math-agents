import OMAReductions.R_mo_496290_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_496290 (IsCollineation IsTransitivePair)

private lemma transitivePair_image {P L : Type} [Membership P L]
    {s : P ≃ P} {t : L ≃ L} (hst : IsCollineation s t)
    {p : P} {A : L} (hpA : IsTransitivePair p A) :
    IsTransitivePair (s p) (t A) := by
  have hpre (z : P) (N : L) : s.symm z ∈ t.symm N ↔ z ∈ N := by
    simpa only [Equiv.apply_symm_apply] using (hst (s.symm z) (t.symm N)).symm
  intro x y hxp hxA hyp hyA hxy
  obtain ⟨N, hpN, hxN, hyN⟩ := hxy
  have away (z : P) (hz : z ≠ s p) : s.symm z ≠ p := by
    intro he
    apply hz
    simpa only [Equiv.apply_symm_apply] using congrArg s he
  have off (z : P) (hz : z ∉ t A) : s.symm z ∉ A := by
    intro hm
    exact hz (by simpa only [Equiv.apply_symm_apply] using (hst (s.symm z) A).2 hm)
  obtain ⟨a, b, hab, haxis, hcenter, hmove⟩ := hpA (s.symm x) (s.symm y)
    (away x hxp) (off x hxA) (away y hyp) (off y hyA)
    ⟨t.symm N, by simpa only [Equiv.symm_apply_apply] using (hpre (s p) N).2 hpN,
      (hpre x N).2 hxN, (hpre y N).2 hyN⟩
  refine ⟨(s.symm.trans a).trans s, (t.symm.trans b).trans t, ?_, ?_, ?_, ?_⟩
  · intro z M
    exact (hst (a (s.symm z)) (b (t.symm M))).trans
      ((hab (s.symm z) (t.symm M)).trans (hpre z M))
  · intro z hz
    have hm : s.symm z ∈ A := by
      simpa only [Equiv.symm_apply_apply] using (hpre z (t A)).2 hz
    simp only [Equiv.trans_apply, haxis _ hm, Equiv.apply_symm_apply]
  · intro M hM
    have hm : p ∈ t.symm M := by
      simpa only [Equiv.symm_apply_apply] using (hpre (s p) M).2 hM
    simp only [Equiv.trans_apply, hcenter _ hm, Equiv.apply_symm_apply]
  · simp only [Equiv.trans_apply, hmove, Equiv.apply_symm_apply]

theorem OMA.solution : OMA.R_mo_496290_R1.H1 := by
  intro P L _ _ htrans hI6
  obtain ⟨A, c, F, hc, _, _, _, hfigure⟩ := hI6
  obtain ⟨B, hcB⟩ := Configuration.Nondegenerate.exists_line (L := L) c
  have hAB : A ≠ B := fun h => hcB (h ▸ hc)
  obtain ⟨x, ⟨hxA, hxB⟩, _⟩ := Configuration.HasPoints.existsUnique_point P L A B hAB
  have hxc : x ≠ c := fun h => hcB (h ▸ hxB)
  have hx : IsTransitivePair x (F x) := (hfigure x (F x)).2 ⟨hxA, hxc, rfl⟩
  obtain ⟨s, t, hst, hsc⟩ := htrans x c
  have hy : IsTransitivePair c (t (F x)) := hsc ▸ transitivePair_image hst hx
  exact ((hfigure c (t (F x))).1 hy).2.1 rfl
