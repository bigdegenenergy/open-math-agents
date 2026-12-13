import OMAStatements.S_mo_466018
import Mathlib.NumberTheory.Padics.RingHoms

open OMA.S_mo_466018

theorem OMA.solution : type_of% @OMA.S_mo_466018.main := by
  intro p hp
  exact ⟨PadicInt.maximalIdeal_eq_span_p, ⟨PadicInt.residueField⟩⟩
