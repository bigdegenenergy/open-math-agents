import OMAStatements.S_mo_77039
import Mathlib.Algebra.Module.ZMod

open OMA.S_mo_77039

theorem OMA.solution : type_of% @OMA.S_mo_77039.main := by
  constructor
  · intro G _ h x y
    have hinv (z : G) : z⁻¹ = z := inv_eq_of_mul_eq_one_left (h z)
    calc
      x * y = (x * y)⁻¹ := (hinv _).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hinv y, hinv x]
  · intro A _ h
    exact ⟨AddCommGroup.zmodModule fun x => by simpa only [two_nsmul] using h x⟩
