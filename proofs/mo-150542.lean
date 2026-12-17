import OMAStatements.S_mo_150542
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.GroupWithZero.Basic

open OMA.S_mo_150542

namespace OMA.P_mo_150542

theorem icoF_inv {K : Type*} [Field K] (r : K) (hr : r ≠ 0) :
    icoF (-r⁻¹) = icoF r / r ^ 12 := by
  unfold icoF
  field_simp
  ring

theorem icoH_inv {K : Type*} [Field K] (r : K) (hr : r ≠ 0) :
    icoH (-r⁻¹) = icoH r / r ^ 20 := by
  unfold icoH
  field_simp
  ring

theorem octF_inv {K : Type*} [Field K] (r : K) (hr : r ≠ 0) :
    octF r⁻¹ = -octF r / r ^ 6 := by
  unfold octF
  field_simp
  ring

theorem octH_inv {K : Type*} [Field K] (r : K) (hr : r ≠ 0) :
    octH r⁻¹ = octH r / r ^ 8 := by
  unfold octH
  field_simp
  ring

theorem ico_syz {R : Type*} [CommRing R] (r : R) :
    icoT r ^ 2 - icoH r ^ 3 = 1728 * icoF r ^ 5 := by
  unfold icoT icoH icoF
  ring

theorem oct_syz {R : Type*} [CommRing R] (r : R) :
    octH r ^ 3 - octT r ^ 2 = 108 * octF r ^ 4 := by
  unfold octH octT octF
  ring

end OMA.P_mo_150542

open OMA.P_mo_150542 in
theorem OMA.solution : type_of% @OMA.S_mo_150542.main := by
  refine ⟨fun R _ r => ico_syz r, ?_, ?_, fun R _ r => oct_syz r, ?_, ?_, ?_⟩
  · intro K _ r hF
    unfold icoJ
    have h := ico_syz r
    field_simp
    linear_combination (-1) * h
  · intro K _ r hr
    refine ⟨by field_simp; ring, fun hF => ?_⟩
    have h12 : r ^ 12 ≠ 0 := pow_ne_zero _ hr
    refine ⟨by rw [icoF_inv r hr]; exact div_ne_zero hF h12, ?_⟩
    unfold icoJ
    rw [icoF_inv r hr, icoH_inv r hr]
    field_simp
  · intro K _ r hF
    refine ⟨?_, fun hr => ?_⟩
    · unfold octJ
      have h := oct_syz r
      field_simp
      linear_combination 16 * h
    · have h6 : r ^ 6 ≠ 0 := pow_ne_zero _ hr
      refine ⟨by rw [octF_inv r hr]; exact div_ne_zero (neg_ne_zero.mpr hF) h6, ?_⟩
      unfold octJ
      rw [octF_inv r hr, octH_inv r hr]
      field_simp
  · intro R _ lam
    ring
  · intro K _ lam h0 h1
    have h1' : lam - 1 ≠ 0 := sub_ne_zero.mpr h1
    have h1'' : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    refine ⟨?_, ?_, ?_⟩
    · unfold lamJ
      field_simp
      ring
    · unfold lamJ
      have e : (1 - lam - 1) = -lam := by ring
      rw [e]
      congr 1
      · ring
      · ring
    · unfold lamJ
      have hi : lam⁻¹ - 1 ≠ 0 := by
        rw [sub_ne_zero]; intro h; exact h1 (inv_eq_one.mp h)
      field_simp
      ring
