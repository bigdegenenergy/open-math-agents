import OMAStatements.S_mo_181283
import Mathlib.Tactic

open OMA.S_mo_181283

theorem OMA.solution : type_of% @OMA.S_mo_181283.main := by
  intro a b c d x y hdet h
  obtain ⟨ht, htx⟩ := h
  unfold T at ht
  unfold Tx at htx
  have hx := Real.sin_sq_add_cos_sq x
  have ha : a * Real.cos y + b * Real.sin y = 0 := by
    linear_combination Real.cos x * ht - Real.sin x * htx -
      (a * Real.cos y + b * Real.sin y) * hx
  have hb : c * Real.cos y + d * Real.sin y = 0 := by
    linear_combination Real.sin x * ht + Real.cos x * htx -
      (c * Real.cos y + d * Real.sin y) * hx
  have hc : (a * d - b * c) * Real.cos y = 0 := by
    linear_combination d * ha - b * hb
  have hs : (a * d - b * c) * Real.sin y = 0 := by
    linear_combination a * hb - c * ha
  have hcy := (mul_eq_zero.mp hc).resolve_left hdet
  have hsy := (mul_eq_zero.mp hs).resolve_left hdet
  have hy := Real.sin_sq_add_cos_sq y
  rw [hcy, hsy] at hy
  norm_num at hy
