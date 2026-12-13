import OMAStatements.S_mo_222839
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nakayama

open OMA.S_mo_222839

theorem OMA.solution : type_of% @OMA.S_mo_222839.main := by
  intro R M _ _ _ _ _ x h
  apply eq_top_iff.mpr
  exact Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge h.ge
