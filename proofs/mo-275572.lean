import OMAStatements.S_mo_275572
import Mathlib

open OMA.S_mo_275572
open scoped BigOperators

namespace OMA.P_mo_275572

lemma prod_eq_range {R : Type} [CommRing R] (f : ℕ → R) (n : ℕ) :
    prodFin n f = ∏ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [prodFin]
  | succ n ih => rw [prodFin, ih, Finset.prod_range_succ]

lemma sum_eq_range {R : Type} [CommRing R] (f : ℕ → R) (n : ℕ) :
    sumFin n f = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Finset.sum_range_succ]

lemma shift_reflect (m j : ℕ) (hj : j < m) :
    spehShift m (m - 1 - j) = -spehShift m j := by
  unfold spehShift
  rw [Nat.cast_sub (show j ≤ m - 1 by omega)]
  ring

end OMA.P_mo_275572

open OMA.P_mo_275572

theorem OMA.solution : type_of% @OMA.S_mo_275572.main := by
  refine ⟨?_, shift_reflect, ?_, ?_, ?_, ?_⟩
  · intro K _ d m α r T
    simp only [spehEulerInv, localEulerInv, mul_assoc]
  · intro m _
    rw [sum_eq_range]
    have h :
        (∑ j ∈ Finset.range m, spehShift m j) =
          -(∑ j ∈ Finset.range m, spehShift m j) := by
      calc
        _ = ∑ j ∈ Finset.range m, spehShift m (m - 1 - j) :=
          (Finset.sum_range_reflect _ _).symm
        _ = ∑ j ∈ Finset.range m, -spehShift m j :=
          Finset.sum_congr rfl (fun j hj => shift_reflect m j (Finset.mem_range.mp hj))
        _ = _ := Finset.sum_neg_distrib (spehShift m)
    linarith only [h]
  · intro K _ m L Ldual eps h s
    simp only [spehCompletedL, prod_eq_range, h, Finset.prod_mul_distrib]
    congr 1
    calc
      _ = ∏ j ∈ Finset.range m, Ldual (1 - s + spehShift m (m - 1 - j)) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [shift_reflect m j (Finset.mem_range.mp hj)]
        congr 1
        ring
      _ = _ := Finset.prod_range_reflect (fun j => Ldual (1 - s + spehShift m j)) m
  · intro K _ d α r T
    simp [spehEulerInv, localEulerInv, prodFin]
  · intro m hm
    have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
    constructor
    · rw [spehEulerInv, prod_eq_range]
      apply Finset.prod_eq_zero (i := m - 1) (Finset.mem_range.mpr (by omega))
      simp only [prodFin, one_mul]
      rw [← zpow_add₀ (show (2 : ℚ) ≠ 0 by norm_num)]
      have he : 2 * ((m - 1 : ℕ) : ℤ) - ((m - 1 : ℕ) : ℤ) + (1 - (m : ℤ)) = 0 := by
        rw [hcast]
        ring
      rw [he, zpow_zero, sub_self]
    · have hlt : (2 : ℚ) ^ (1 - (m : ℤ)) < 1 :=
        zpow_lt_one_of_neg₀ (by norm_num) (by omega)
      simpa only [localEulerInv, prodFin, one_mul] using
        pow_ne_zero m (ne_of_gt (sub_pos.mpr hlt))
