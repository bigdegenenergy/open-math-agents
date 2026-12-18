import OMAStatements.S_mo_458564

open OMA.S_mo_458564

theorem OMA.solution : type_of% @OMA.S_mo_458564.main := by
  intro R _ _ I
  obtain ⟨J, hJ⟩ := exists_isCompl (I : Submodule R R)
  let p : R →ₗ[R] R := (I : Submodule R R).projection J hJ
  let e : R := p 1
  have he : e ∈ I := Submodule.projection_apply_mem hJ 1
  have hp (x : R) : p x = x * e := by
    simpa only [smul_eq_mul, mul_one, e] using p.map_smul x (1 : R)
  have hfix (x : R) (hx : x ∈ I) : p x = x :=
    Submodule.projection_apply_of_mem_left hJ hx
  refine ⟨e, (hp e).symm.trans (hfix e he), le_antisymm ?_ ?_⟩
  · intro x hx
    exact Ideal.mem_span_singleton'.2 ⟨x, (hp x).symm.trans (hfix x hx)⟩
  · exact I.span_singleton_le_iff_mem.2 he
