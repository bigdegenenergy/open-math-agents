import OMAStatements.S_mo_462371

open OMA.S_mo_462371

theorem OMA.solution : type_of% @OMA.S_mo_462371.main := by
  intro R M N _ _ _ _ _ π hπ
  let e : Submodule R N ≃o {L : Submodule R M // LinearMap.ker π ≤ L} :=
    { toFun := fun S => ⟨S.comap π, LinearMap.ker_le_comap π⟩
      invFun := fun L => L.1.map π
      left_inv := Submodule.map_comap_eq_of_surjective hπ
      right_inv := by
        intro L
        apply Subtype.ext
        change (L.1.map π).comap π = L.1
        refine le_antisymm ?_ (Submodule.le_comap_map π L.1)
        intro x hx
        change π x ∈ L.1.map π at hx
        obtain ⟨y, hy, hey⟩ := Submodule.mem_map.mp hx
        have hk : x - y ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub, hey, sub_self]
        simpa only [sub_add_cancel] using L.1.add_mem (L.2 hk) hy
      map_rel_iff' := by
        intro S T
        change S.comap π ≤ T.comap π ↔ S ≤ T
        exact Submodule.comap_le_comap_iff_of_surjective hπ }
  exact ⟨e, fun _ => rfl, fun _ => rfl⟩
