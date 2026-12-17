import OMAReductions.R_mo_145621_R2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_145621 (Space quadratic)
open scoped BigOperators

private theorem q_smul {n : ℕ} (t : ℂ) (z : Space n) :
    quadratic (t • z) = t ^ 2 * quadratic z := by
  simp only [quadratic, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private theorem q_line {n : ℕ} (z e : Space n) (t : ℂ) :
    quadratic (z + t • e) =
      quadratic z + t * (∑ i, 2 * z i * e i) + t ^ 2 * quadratic e := by
  simp only [quadratic, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem OMA.solution : OMA.R_mo_145621_R2.H1 := by
  classical
  intro n hn A hA z
  -- Normalize every vector of nonzero quadratic value to the unit quadric.
  have hoff (w : Space n) (hw : quadratic w ≠ 0) : quadratic (A w) = quadratic w := by
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (quadratic w)⁻¹ (by decide : 0 < 2)
    have htq : t ^ 2 * quadratic w = 1 := by rw [ht, inv_mul_cancel₀ hw]
    have hx : quadratic (t • w) = 1 := by rw [q_smul, htq]
    have hAx := hA ⟨t • w, hx⟩
    change quadratic (A (t • w)) = 1 at hAx
    rw [map_smul, q_smul] at hAx
    have ht0 : t ^ 2 ≠ 0 := by rw [ht]; exact inv_ne_zero hw
    exact mul_left_cancel₀ ht0 (hAx.trans htq.symm)
  by_cases hz : quadratic z = 0
  · let j : Fin n := ⟨0, hn⟩
    let e : Space n := fun i => if i = j then 1 else 0
    have he : quadratic e = 1 := by
      unfold quadratic
      calc
        (∑ i, e i ^ 2) = ∑ i : Fin n, if i = j then (1 : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : i = j <;> simp [e, h]
        _ = 1 := by simp
    have hAe : quadratic (A e) = 1 := hA ⟨e, he⟩
    -- Choose opposite translates that both lie off the null cone.
    let b : ℂ := ∑ i, 2 * z i * e i
    obtain ⟨t, ht⟩ := Finset.exists_notMem ({0, b, -b} : Finset ℂ)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    have hp : quadratic (z + t • e) ≠ 0 := by
      rw [q_line, hz, he]
      change 0 + t * b + t ^ 2 * 1 ≠ 0
      rw [show 0 + t * b + t ^ 2 * 1 = t * (t + b) by ring]
      refine mul_ne_zero ht.1 (fun h => ht.2.2 ?_)
      linear_combination h
    have hm : quadratic (z + (-t) • e) ≠ 0 := by
      rw [q_line, hz, he]
      change 0 + (-t) * b + (-t) ^ 2 * 1 ≠ 0
      rw [show 0 + (-t) * b + (-t) ^ 2 * 1 = (-t) * (b - t) by ring]
      exact mul_ne_zero (neg_ne_zero.mpr ht.1) (sub_ne_zero.mpr (Ne.symm ht.2.1))
    have hplus := hoff _ hp
    have hminus := hoff _ hm
    rw [map_add, map_smul, q_line, q_line, hAe, he] at hplus hminus
    linear_combination (hplus + hminus) / 2
  · exact hoff z hz
