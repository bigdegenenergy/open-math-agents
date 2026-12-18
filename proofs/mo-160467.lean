import OMAStatements.S_mo_160467

open OMA.S_mo_160467

namespace OMA.P_mo_160467

theorem kernel_iff (a b c d : ℂ) :
    a * d - b * c = 0 ↔
      ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ x * a + y * b = 0 ∧ x * c + y * d = 0 := by
  constructor
  · intro hd
    by_cases ha : a = 0
    · by_cases hc : c = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha], by simp [hc]⟩
      · refine ⟨d, -c, Or.inr (by simpa using hc), ?_, ?_⟩
        · linear_combination hd
        · ring
    · refine ⟨b, -a, Or.inr (by simpa using ha), ?_, ?_⟩
      · ring
      · linear_combination -hd
  · rintro ⟨x, y, hx | hy, hi, hj⟩
    · have h : (a * d - b * c) * x = 0 := by
        linear_combination d * hi - b * hj
      exact (mul_eq_zero.mp h).resolve_right hx
    · have h : (a * d - b * c) * y = 0 := by
        linear_combination a * hj - c * hi
      exact (mul_eq_zero.mp h).resolve_right hy

theorem value_iff (x y a b : ℂ) :
    x * (a - 1) + y * (b - 1) = 0 ↔ x * a + y * b = x + y := by
  constructor <;> intro h <;> linear_combination h

end OMA.P_mo_160467

theorem OMA.solution : type_of% @OMA.S_mo_160467.main := by
  intro α β i j _ _ _ _ _
  have h : α ^ i * β ^ j - α ^ j * β ^ i + β ^ i - β ^ j + α ^ j - α ^ i =
      (α ^ i - 1) * (β ^ j - 1) - (β ^ i - 1) * (α ^ j - 1) := by
    ring
  refine ⟨h, ?_⟩
  rw [h, OMA.P_mo_160467.kernel_iff]
  simp only [OMA.P_mo_160467.value_iff]
