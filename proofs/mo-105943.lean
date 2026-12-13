import OMAStatements.S_mo_105943

open OMA.S_mo_105943

theorem OMA.solution : type_of% @OMA.S_mo_105943.main := by
  intro a b f g c
  have hc : BoundedVariationOn (fun _ : ℝ => c) (Set.Icc a b) := by
    unfold BoundedVariationOn
    rw [(eVariationOn.eq_zero_iff _).2 (by intros; exact edist_self c)]
    simp
  refine ⟨hc, fun hf hg => ⟨?_, ?_, hf.mul hg⟩⟩
  · have hle : eVariationOn (f + g) (Set.Icc a b) ≤
        eVariationOn f (Set.Icc a b) + eVariationOn g (Set.Icc a b) := by
      apply iSup_le
      rintro ⟨n, u, hu, hus⟩
      refine le_trans ?_ (add_le_add (eVariationOn.sum_le (n := n) hu hus) (eVariationOn.sum_le (n := n) hu hus))
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => edist_add_add_le _ _ _ _
    exact ne_of_lt (hle.trans_lt (ENNReal.add_lt_top.2 ⟨hf.lt_top, hg.lt_top⟩))
  · change BoundedVariationOn ((fun _ : ℝ => c) • f) (Set.Icc a b)
    exact hc.smul hf
