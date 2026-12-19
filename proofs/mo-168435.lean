import OMAStatements.S_mo_168435

open OMA.S_mo_168435
open scoped NNReal

namespace OMA.P_mo_168435

lemma shear_along_characteristic {Ω : Type} (y : ℝ≥0 → ℝ → Ω → ℝ)
    (t x : ℝ) (ht : 0 ≤ t + x ^ 2) :
    (fun r : ℝ≥0 => shear y (flowTime t x r) (x + r)) =
      (fun r : ℝ≥0 => y ((t + x ^ 2).toNNReal + r) (x + r)) := by
  funext r
  unfold shear flowTime
  have hclock : t + (r : ℝ) - 2 * x * (r : ℝ) - (r : ℝ) ^ 2 +
      (x + (r : ℝ)) ^ 2 = t + x ^ 2 + (r : ℝ) := by ring
  rw [hclock, Real.toNNReal_add ht r.coe_nonneg, Real.toNNReal_coe]

end OMA.P_mo_168435

open OMA.P_mo_168435

theorem OMA.solution : type_of% @OMA.S_mo_168435.main := by
  intro Ω m P hP F B hB hAdapt hIndep y
  constructor
  · intro h t x ht
    rw [shear_along_characteristic y t x ht]
    exact h (t + x ^ 2).toNNReal x
  · intro h s x
    let t : ℝ := (s : ℝ) - x ^ 2
    have hclock : t + x ^ 2 = (s : ℝ) := by dsimp [t]; ring
    have ht : 0 ≤ t + x ^ 2 := hclock.symm ▸ s.coe_nonneg
    have hchar := h t x ht
    rw [shear_along_characteristic y t x ht, hclock, Real.toNNReal_coe] at hchar
    exact hchar
