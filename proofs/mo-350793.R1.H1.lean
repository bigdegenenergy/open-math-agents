import OMAReductions.R_mo_350793_R1
import Mathlib.Analysis.Complex.Schwarz

-- Credit: @bigdegenenergy

open Set Metric

theorem OMA.solution : OMA.R_mo_350793_R1.H1 := by
  intro g k hg hk hgm hkm hg0 hk0 hkg
  have hgclosed : MapsTo g (ball 0 1) (closedBall 0 1) :=
    fun _ hz => ball_subset_closedBall (hgm hz)
  have hkclosed : MapsTo k (ball 0 1) (closedBall 0 1) :=
    fun _ hz => ball_subset_closedBall (hkm hz)
  have hnorm : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ = ‖z‖ := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz
    have hgz : ‖g z‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hgm hz
    have hle := Complex.norm_le_norm_of_mapsTo_ball hg hgclosed hg0 hz'
    have hge := Complex.norm_le_norm_of_mapsTo_ball hk hkclosed hk0 hgz
    rw [hkg z hz] at hge
    exact le_antisymm hle hge
  let z₀ : ℂ := ((1 / 2 : ℝ) : ℂ)
  have hz₀norm : ‖z₀‖ = (1 / 2 : ℝ) := by
    rw [show z₀ = ((1 / 2 : ℝ) : ℂ) from rfl, Complex.norm_real]
    norm_num
  have hz₀ : z₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_eq_norm, sub_zero, hz₀norm]
    norm_num
  have hz₀ne : z₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz₀norm
    norm_num at hz₀norm
  have hslope : ‖dslope g 0 z₀‖ = (1 : ℝ) := by
    rw [dslope_of_ne g hz₀ne, slope_def_field, hg0, sub_zero, sub_zero,
      norm_div, hnorm z₀ hz₀, hz₀norm]
    norm_num
  have hmap : MapsTo g (ball 0 1) (closedBall (g 0) 1) := by
    simpa only [hg0] using hgclosed
  have ha := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hg hmap hz₀
    (by simpa only [div_one] using hslope)
  exact ⟨dslope g 0 z₀, hslope, by
    simpa only [hg0, zero_add, sub_zero, smul_eq_mul] using ha⟩
