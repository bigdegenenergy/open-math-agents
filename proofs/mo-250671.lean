import OMAStatements.S_mo_250671

open OMA.S_mo_250671

theorem OMA.solution : type_of% @OMA.S_mo_250671.main := by
  intro a b c
  have hfour : (4 : ZMod 4) = 0 := ZMod.natCast_self 4
  have hsquare : ∀ x : ZMod 4, x ^ 2 = 0 ∨ x ^ 2 = 1 := by
    decide +kernel
  push_cast
  simpa only [hfour, zero_mul, sub_zero] using hsquare (b : ZMod 4)
