import OMAReductions.R_mo_352011_R1

-- Credit: @bigdegenenergy

open scoped CStarAlgebra

 theorem OMA.solution : OMA.R_mo_352011_R1.H2 := by
  intro A _ H _ _ _ π x hπ hx
  let f : A →ₗ[ℂ] H :=
    { toFun := fun a => π a x
      map_add' := by intro a b; rw [map_add]; rfl
      map_smul' := by intro c a; rw [map_smul]; rfl }
  let S := LinearMap.range f
  have hinv (a : A) : S ∈ Module.End.invtSubmodule (π a : H →ₗ[ℂ] H) := by
    intro z hz
    obtain ⟨b, rfl⟩ := LinearMap.mem_range.mp hz
    exact LinearMap.mem_range.mpr ⟨a * b, by change π (a * b) x = π a (π b x); rw [map_mul]; rfl⟩
  have hclosure : S.topologicalClosure = ⊤ := by
    rcases hπ.2 S.topologicalClosure (Submodule.isClosed_topologicalClosure S)
        (fun a => Submodule.topologicalClosure_mem_invtSubmodule (f := π a) (hinv a)) with hb | ht
    · obtain ⟨a, ha⟩ := hx
      have hm : f a ∈ S.topologicalClosure :=
        S.le_topologicalClosure (LinearMap.mem_range_self f a)
      rw [hb, Submodule.mem_bot] at hm
      exact (ha hm).elim
    · exact ht
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hclosure
