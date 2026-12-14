import OMAStatements.S_mo_392204
import Mathlib.Tactic

open OMA.S_mo_392204

theorem OMA.solution : type_of% @OMA.S_mo_392204.main := by
  intro d α hα had
  have hβ : 0 < d + 2 - α := by linarith
  refine ⟨?_, hβ, ?_, ?_⟩
  · intro β
    constructor <;> intro h <;> linarith
  · intro M C γ hM hC bound
    apply (eq_div_iff hβ.ne').2
    by_contra h
    let e : ℝ := d - (d + 2 - α) * γ
    have he : e ≠ 0 := by
      intro hz
      apply h
      dsimp [e] at hz
      linarith only [hz, mul_comm (d + 2 - α) γ]
    let x : ℝ := C / M + 1
    have hx : 0 < x := by
      dsimp [x]
      linarith [div_nonneg hC hM.le]
    let lam : ℝ := x ^ e⁻¹
    have hlam : 0 < lam := Real.rpow_pos_of_pos hx _
    have hb := bound lam hlam
    rw [← Real.rpow_mul hlam.le, neg_mul_neg] at hb
    have hd : d = e + (d + 2 - α) * γ := by dsimp [e]; ring
    conv at hb => lhs; rw [hd, Real.rpow_add hlam]
    have hb' : lam ^ e * M ≤ C := by
      refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hlam ((d + 2 - α) * γ))
      simpa only [mul_right_comm] using hb
    have hlam_e : lam ^ e = x := by
      dsimp [lam]
      rw [← Real.rpow_mul hx.le, inv_mul_cancel₀ he, Real.rpow_one]
    rw [hlam_e] at hb'
    have hxM : x * M = C + M := by
      dsimp [x]
      rw [add_mul, div_mul_cancel₀ _ hM.ne', one_mul]
    linarith
  · intro h
    rw [h, add_sub_cancel_right, div_self (show d ≠ 0 by linarith)]
