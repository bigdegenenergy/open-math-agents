import OMAStatements.S_mo_132221

open OMA.S_mo_132221
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_132221.main := by
  intro G X _ P _ act
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c x
    simp [transferOp, integral_const]
  · intro f hf x
    exact integral_nonneg (fun g => hf (act g x))
  · intro f C _ hf x
    have h := norm_integral_le_of_norm_le_const (μ := P)
      (Filter.Eventually.of_forall (fun g => (Real.norm_eq_abs _).trans_le (hf (act g x))))
    simpa [transferOp, Real.norm_eq_abs] using h
  · intro f₁ f₂ a b x h₁ h₂
    unfold transferOp
    rw [integral_add (h₁.const_mul a) (h₂.const_mul b), integral_const_mul, integral_const_mul]
