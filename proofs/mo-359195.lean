import OMAStatements.S_mo_359195

/-!
# Isomorphic free groups have bijective generating sets

Source: https://mathoverflow.net/questions/359195
Credit: @vince-gonzalez
Credit: @bigdegenenergy (lint rules and proof-file conventions, read from tools/lint.py)

Both directions use Mathlib's existing equivalences: an isomorphism of free groups yields a
bijection of bases (`Equiv.ofFreeGroupEquiv`), and a bijection of bases yields an isomorphism
(`FreeGroup.freeGroupCongr`). The cardinal form follows from `Cardinal.eq`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_359195.main := by
  intro X Y
  have h : Nonempty (FreeGroup X ≃* FreeGroup Y) ↔ Nonempty (X ≃ Y) := by
    constructor
    · rintro ⟨e⟩
      exact ⟨Equiv.ofFreeGroupEquiv e⟩
    · rintro ⟨e⟩
      exact ⟨FreeGroup.freeGroupCongr e⟩
  refine ⟨h, ?_⟩
  rw [Cardinal.eq]
  exact h
