import OMAStatements.S_mo_513055
import Mathlib.Tactic.NoncommRing

open OMA.S_mo_513055

namespace OMA.P_mo_513055

theorem inverse_of_sum {A : Type} [Ring A] (x v t : A)
    (hxv : x * v = 1) (hvx : v * x = 1) (ht : t * v * t = 0) :
    (x + t) * (v - v * t * v) = 1 ∧
    (v - v * t * v) * (x + t) = 1 ∧ IsUnit (x + t) := by
  have left : (x + t) * (v - v * t * v) = 1 := by
    calc
      _ = x * v + t * v - (x * v) * t * v - (t * v * t) * v := by
        noncomm_ring
      _ = 1 := by rw [hxv, ht, one_mul, zero_mul, add_sub_cancel_right, sub_zero]
  have right : (v - v * t * v) * (x + t) = 1 := by
    calc
      _ = v * x + v * t - v * t * (v * x) - v * (t * v * t) := by
        noncomm_ring
      _ = 1 := by rw [hvx, ht, mul_one, mul_zero, add_sub_cancel_right, sub_zero]
  exact ⟨left, right, ⟨⟨_, _, left, right⟩, rfl⟩⟩

end OMA.P_mo_513055

theorem OMA.solution : type_of% @OMA.S_mo_513055.main := by
  intro A _ u a ε hε _ hv ha
  let v : A := (u⁻¹ : Aˣ).val
  change v * ε = ε * v at hv
  have square : ∀ w : A, w * ε = ε * w → (a * ε) * w * (a * ε) = 0 := by
    intro w hw
    calc
      _ = a * (ε * w) * (a * ε) := by noncomm_ring
      _ = a * (w * ε) * (a * ε) := by rw [hw]
      _ = a * w * (ε * a) * ε := by noncomm_ring
      _ = a * w * (a * ε) * ε := by rw [ha]
      _ = a * w * a * (ε * ε) := by noncomm_ring
      _ = 0 := by rw [hε, mul_zero]
  have hinv : v * (a * ε) * v = v * a * v * ε := by
    calc
      _ = v * a * (ε * v) := by noncomm_ring
      _ = v * a * (v * ε) := by rw [hv]
      _ = _ := by noncomm_ring
  constructor
  · have h := OMA.P_mo_513055.inverse_of_sum (u : A) v (a * ε)
        u.val_inv u.inv_val (square v hv)
    rwa [hinv] at h
  · simpa only [one_mul, mul_one] using
      OMA.P_mo_513055.inverse_of_sum (1 : A) 1 (a * ε)
        (one_mul 1) (one_mul 1) (square 1 (by simp))
