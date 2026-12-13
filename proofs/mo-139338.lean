import OMAStatements.S_mo_139338

open OMA.S_mo_139338

theorem OMA.solution : type_of% @OMA.S_mo_139338.main := by
  intro R M _ _ _
  constructor
  · rintro ⟨U, W, hU, hW, h⟩
    refine ⟨U.projection W h, Submodule.isIdempotentElem_projection h, ?_, ?_⟩
    · intro hz
      apply hU
      rw [← Submodule.range_projection h, hz, LinearMap.range_zero]
    · intro ho
      apply hW
      rw [← Submodule.ker_projection h, ho]
      exact LinearMap.ker_id
  · rintro ⟨e, he, hz, ho⟩
    have hi : IsIdempotentElem e := he
    refine ⟨e.range, e.ker, fun h => hz (LinearMap.range_eq_bot.mp h), ?_, LinearMap.IsIdempotentElem.isCompl hi⟩
    intro hk
    apply ho
    ext x
    have hx : e (e x) = e x :=
      congrArg (fun f : Module.End R M => f x) he
    have hm : e x - x ∈ e.ker := by
      rw [LinearMap.mem_ker, map_sub, hx, sub_self]
    rw [hk, Submodule.mem_bot] at hm
    exact sub_eq_zero.mp hm
