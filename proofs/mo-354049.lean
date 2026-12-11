import OMAStatements.S_mo_354049

open OMA.S_mo_354049
open Set TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_354049.main := by
  intros
  rename_i I U n labels missing
  have same : hornOverlap U labels missing = simplexOverlap U labels := by
    apply Opens.ext
    ext x
    simp only [hornOverlap, simplexOverlap, Opens.coe_mk, Set.mem_iInter]
    constructor
    · intro hx i
      have existsFace : ∃ j : Fin (n + 3), j ≠ missing ∧ i ≠ j := by
        by_cases h0 : 0 ≠ missing.val ∧ i.val ≠ 0
        · exact ⟨⟨0, by omega⟩, fun h => h0.1 (congrArg Fin.val h),
            fun h => h0.2 (congrArg Fin.val h)⟩
        by_cases h1 : 1 ≠ missing.val ∧ i.val ≠ 1
        · exact ⟨⟨1, by omega⟩, fun h => h1.1 (congrArg Fin.val h),
            fun h => h1.2 (congrArg Fin.val h)⟩
        refine ⟨⟨2, by omega⟩, ?_, ?_⟩
        · intro h
          have he : 2 = missing.val := congrArg Fin.val h
          omega
        · intro h
          have he : i.val = 2 := congrArg Fin.val h
          omega
      obtain ⟨j, hj, hij⟩ := existsFace
      exact hx ⟨j, hj⟩ ⟨i, hij⟩
    · intro hx _ i
      exact hx i.val
  rw [same]
  exact ⟨Diffeomorph.refl I _ _, fun _ => rfl⟩
