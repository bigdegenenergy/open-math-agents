import OMAStatements.S_mo_498670
import Mathlib.RingTheory.Nilpotent.Basic

open OMA.S_mo_498670

theorem OMA.solution : type_of% @OMA.S_mo_498670.main := by
  intro k A _ _ _ eps hnil
  have units (a : A) : IsUnit a ↔ eps a ≠ 0 := by
    constructor
    · intro ha
      exact isUnit_iff_ne_zero.mp (ha.map eps.toRingHom)
    · intro ha
      let u := algebraMap k A (eps a)
      have hu : IsUnit u := (isUnit_iff_ne_zero.mpr ha).map (algebraMap k A)
      have hz : eps (a - u) = 0 := by
        dsimp [u]
        rw [map_sub, eps.commutes]
        exact sub_self _
      have hc : Commute (a - u) u := (Algebra.commutes (eps a) (a - u)).symm
      simpa only [sub_add_cancel] using
        (hnil (a - u) hz).isUnit_add_right_of_commute hu hc
  have h01 : (0 : A) ≠ 1 := by
    intro h
    exact zero_ne_one (by simpa using congrArg eps h : (0 : k) = 1)
  letI : Nontrivial A := nontrivial_of_ne _ _ h01
  refine ⟨IsLocalRing.of_is_unit_or_is_unit_of_add_one ?_, units⟩
  intro a b hab
  by_cases ha : eps a = 0
  · right
    apply (units b).mpr
    have hb : eps b = 1 := by
      simpa only [map_add, map_one, ha, zero_add] using congrArg eps hab
    rw [hb]
    exact one_ne_zero
  · exact Or.inl ((units a).mpr ha)
