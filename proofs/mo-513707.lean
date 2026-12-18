import OMAStatements.S_mo_513707

open OMA.S_mo_513707

theorem OMA.solution : type_of% @OMA.S_mo_513707.main := by
  intro G _ a b c d h₁ h₂ h₆ h₇
  have hb : b = a := calc
    b = (-a + b) + a := by abel
    _ = a := by rw [h₁, zero_add]
  subst b
  have hc : c = a := calc
    c = (a - (2 : ℤ) • a + c) + a := by abel
    _ = a := by rw [h₇, zero_add]
  subst c
  have ha : a = 0 := calc
    a = (2 : ℤ) • a - (3 : ℤ) • a + (2 : ℤ) • a := by abel
    _ = 0 := h₆
  subst a
  exact ⟨rfl, rfl, rfl, by simpa using h₂⟩
