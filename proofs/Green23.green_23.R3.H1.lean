import OMAReductions.R_Green23_green_23_R3
import Mathlib.Tactic

-- Credit to @bigdegenenergy for the odd-cycle proof.
theorem OMA.solution : OMA.R_Green23_green_23_R3.H1 := by
  intro k c hk
  by_contra hn
  have edge (x y z : ℕ) (hx : 0 < x) (hy : 0 < y)
      (hz : x ^ 2 + y ^ 2 = z * z) : (c x).val + (c y).val = 1 := by
    have hne : (c x).val ≠ (c y).val := by
      intro heq
      exact hn ⟨x, y, hx, hy, Fin.ext heq, ⟨z, hz⟩⟩
    have hxk := (c x).isLt
    have hyk := (c y).isLt
    omega
  -- Each edge of the five-cycle must join different colours.
  have h1 := edge 40 9 41 (by decide) (by decide) (by decide)
  have h2 := edge 9 12 15 (by decide) (by decide) (by decide)
  have h3 := edge 12 16 20 (by decide) (by decide) (by decide)
  have h4 := edge 16 30 34 (by decide) (by decide) (by decide)
  have h5 := edge 30 40 50 (by decide) (by decide) (by decide)
  omega
