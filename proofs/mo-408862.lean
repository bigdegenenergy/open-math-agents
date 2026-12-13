import OMAStatements.S_mo_408862
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open OMA.S_mo_408862

theorem OMA.solution : type_of% @OMA.S_mo_408862.main := by
  intro R _ n M hM
  exact Matrix.isNilpotent_trace_of_isNilpotent hM
