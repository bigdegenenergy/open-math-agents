import OMAStatements.S_mo_140287
import Mathlib.Analysis.Convex.Deriv

open OMA.S_mo_140287

theorem OMA.solution : type_of% @OMA.S_mo_140287.main := by
  intro h hh hd h0 x hx
  rcases lt_or_gt_of_ne hx with hxneg | hxpos
  · have hs := hh.slope_lt_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ 0) hxneg hd
    rw [slope_def_field, h0, zero_sub, zero_sub] at hs
    have hn := (div_lt_iff₀ (neg_pos.mpr hxneg)).mp hs
    simpa using hn
  · have hs := hh.lt_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ x) hxpos hd
    rw [slope_def_field, h0, sub_zero, sub_zero] at hs
    have hp := (lt_div_iff₀ hxpos).mp hs
    simpa using hp
