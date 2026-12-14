import OMAStatements.S_mo_441280
import Mathlib.LinearAlgebra.Isomorphisms

open OMA.S_mo_441280

theorem OMA.solution : type_of% @OMA.S_mo_441280.main := by
  constructor
  · intro R M N _ _ _ _ _ f
    exact ⟨Submodule.ker_mkQ _, fun hf => ⟨f.quotKerEquivOfSurjective hf⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨b⟩
      cases b
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · intro n
      cases n with
      | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | succ n =>
        constructor
        · intro h
          have hval : true = false := congrArg BooleanSemifield.val h
          cases hval
        · intro h
          cases h
    · intro h
      have h12 : (1 : ℕ) = 2 := h (show natToBool 1 = natToBool 2 from rfl)
      exact (by decide : (1 : ℕ) ≠ 2) h12
