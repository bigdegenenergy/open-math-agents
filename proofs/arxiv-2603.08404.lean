import OMAStatements.S_arxiv_2603_08404

open OMA.S_arxiv_2603_08404

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_08404.main := by
  intro E F G _ _ _ _ _ _ _ _ _ f g k ℓ μ hcomp hdim boundaries
  have hle : f.range ≤ g.ker := LinearMap.range_le_ker_iff.mpr hcomp
  have hmap : boundaries.map g.ker.subtype = f.range := by
    change (f.range.comap g.ker.subtype).map g.ker.subtype = f.range
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hle]
  have hb : Module.finrank ℝ boundaries = Module.finrank ℝ f.range := by
    rw [← Submodule.finrank_map_subtype_eq g.ker boundaries, hmap]
  have hquot := boundaries.finrank_quotient_add_finrank
  rw [hb] at hquot
  have hrank := g.finrank_range_add_finrank_ker
  rw [hdim, ← hquot] at hrank
  have hz := congrArg (fun n : ℕ => (n : ℤ)) hrank
  simp only [Nat.cast_add] at hz
  linarith
