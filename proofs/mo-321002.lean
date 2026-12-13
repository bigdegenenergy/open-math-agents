import OMAStatements.S_mo_321002
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Algebra.Group.Subgroup.Map

open OMA.S_mo_321002

theorem OMA.solution : type_of% @OMA.S_mo_321002.main := by
  intro K E L _ _ _ _ _ _ _ _ _
  let f : Lˣ →* Kˣ := Units.map (Algebra.norm K)
  constructor
  · refine ⟨(⊤ : Subgroup Lˣ).map f, ?_⟩
    intro k
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨x, _, hx⟩
      exact ⟨x, congrArg Units.val hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, Subgroup.mem_top x, Units.ext hx⟩
  · intro x
    refine ⟨Units.map (Algebra.norm E) x, ?_⟩
    exact Algebra.norm_norm (R := K) (S := E) (a := (x : L))
