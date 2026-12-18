import OMAReductions.R_Erdos324_erdos_324_variants_quintic_R2
import Mathlib.Tactic

-- Credit: @bigdegenenergy.

/-- For a fixed sum, moving the two entries apart strictly increases the sum of fifth powers. -/
private theorem spread_lt {a b c d : ℕ} (hac : a < c) (hcd : c < d)
    (hs : a + b = c + d) : c ^ 5 + d ^ 5 < a ^ 5 + b ^ 5 := by
  let u := c - a
  let v := d - a
  have hu : 0 < u := by dsimp [u]; omega
  have hv : 0 < v := by dsimp [v]; omega
  have hc : c = a + u := by dsimp [u]; omega
  have hd : d = a + v := by dsimp [v]; omega
  have hb : b = a + u + v := by omega
  rw [hc, hd, hb]
  let p := 5 * u * v * (4 * a ^ 3 + 6 * a ^ 2 * (u + v) +
    4 * a * (u ^ 2 + v ^ 2) + 6 * a * u * v + u ^ 3 + 2 * u ^ 2 * v +
    2 * u * v ^ 2 + v ^ 3)
  have hp : 0 < p := by dsimp only [p]; positivity
  have he : a ^ 5 + (a + u + v) ^ 5 = (a + u) ^ 5 + (a + v) ^ 5 + p := by
    dsimp only [p]
    ring
  rw [he]
  omega

theorem OMA.solution : OMA.R_Erdos324_erdos_324_variants_quintic_R2.H1 := by
  intro a b c d hab hcd hs hp
  rcases lt_trichotomy a c with hac | hac | hca
  · exact (ne_of_gt (spread_lt hac hcd hs) hp).elim
  · exact ⟨hac, by omega⟩
  · exact (ne_of_lt (spread_lt hca hab hs.symm) hp).elim
