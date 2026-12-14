import OMAStatements.S_mo_341700
import Mathlib.Tactic.Ring

open OMA.S_mo_341700

theorem OMA.solution : type_of% @OMA.S_mo_341700.main := by
  intro k _ K _ _ u v
  constructor <;> intro a b c <;>
    simp only [Derivation.leibniz, smul_eq_mul] <;> ring
