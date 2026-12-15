import OMAStatements.S_mo_370616
import Mathlib.Tactic.Abel

-- Credit: @bigdegenenergy

theorem OMA.solution : type_of% @OMA.S_mo_370616.main := by
  intro k L _ _ _
  constructor
  · intro f hf x y
    rw [hf x y, neg_zero]
  · intro ω hAlt hCocycle x y z
    have skew (u v : L) : ω u v = -ω v u := by
      have h : ω u v + ω v u = 0 := by
        simpa only [map_add, LinearMap.add_apply, hAlt, zero_add, add_zero] using
          hAlt (v + u)
      exact eq_neg_of_add_eq_zero_left h
    have hbr : ⁅z, x⁆ = -⁅x, z⁆ := (lie_skew z x).symm
    have h := hCocycle x y z
    rw [skew ⁅y, z⁆ x, hbr, map_neg, LinearMap.neg_apply, skew ⁅x, z⁆ y, neg_neg] at h
    apply sub_eq_zero.mp
    calc
      (-ω ⁅x, y⁆ z - ω y ⁅x, z⁆) - (-ω x ⁅y, z⁆) =
          -(ω ⁅x, y⁆ z + -ω x ⁅y, z⁆ + ω y ⁅x, z⁆) := by abel
      _ = 0 := by rw [h, neg_zero]
