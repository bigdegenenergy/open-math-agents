import OMAStatements.S_mo_263432

open OMA.S_mo_263432

namespace OMA.P_mo_263432

lemma sub_sq_le_one {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) : (a - b)^2 ≤ 1 := by
  have h₁ : 0 ≤ 1 - (a - b) := by linarith
  have h₂ : 0 ≤ 1 + (a - b) := by linarith
  nlinarith only [mul_nonneg h₁ h₂]

end OMA.P_mo_263432

theorem OMA.solution : type_of% @OMA.S_mo_263432.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith only [h, sq_nonneg x, sq_nonneg (y - 1/2)]
    · nlinarith only [h, sq_nonneg (x - 1), sq_nonneg (y - 1/2)]
    · nlinarith only [h, sq_nonneg y, sq_nonneg (x - 1/2)]
    · nlinarith only [h, sq_nonneg (y - 1), sq_nonneg (x - 1/2)]
  · intro x₁ y₁ x₂ y₂ hx₁ hx₁' hy₁ hy₁' hx₂ hx₂' hy₂ hy₂'
    exact (add_le_add (OMA.P_mo_263432.sub_sq_le_one hx₁ hx₁' hx₂ hx₂')
      (OMA.P_mo_263432.sub_sq_le_one hy₁ hy₁' hy₂ hy₂')).trans (by norm_num)
  · norm_num
