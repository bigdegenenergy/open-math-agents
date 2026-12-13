import OMAStatements.S_mo_454340

open OMA.S_mo_454340
open UpperHalfPlane

theorem OMA.solution : type_of% @OMA.S_mo_454340.main := by
  intro g
  rintro ⟨M, hM⟩
  let G := Matrix.SpecialLinearGroup.mapGL ℝ g
  change ∀ z : UpperHalfPlane, dist (G • z) z ≤ M at hM
  change ∀ z : UpperHalfPlane, G • z = z
  let K := Real.exp M
  have hK : 0 < K := Real.exp_pos _
  have hdet : G.det.val = 1 := by simp [G]
  have hExp (z : UpperHalfPlane) : Real.exp (dist (G • z) z) ≤ K :=
    Real.exp_le_exp.mpr (hM z)
  have hdenom (z : UpperHalfPlane) : Complex.normSq (denom G z) ≤ K := by
    have h := im_le_im_mul_exp_dist z (G • z)
    rw [dist_comm z (G • z), im_smul_eq_div_normSq, hdet, abs_one, one_mul] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (normSq_denom_pos G z.im_ne_zero)] at h
    exact (le_of_mul_le_mul_left h z.im_pos).trans (hExp z)
  have hc : G 1 0 = 0 := by
    by_contra hc
    let y := (K + 1) / |G 1 0|
    have hy : 0 < y := div_pos (by linarith) (abs_pos.mpr hc)
    let z : UpperHalfPlane := ⟨⟨0, y⟩, hy⟩
    have h := (c_mul_im_sq_le_normSq_denom G z).trans (hdenom z)
    change (G 1 0 * y) ^ 2 ≤ K at h
    have hy' : |G 1 0| * y = K + 1 := by
      dsimp [y]
      field_simp [abs_ne_zero.mpr hc]
    rw [mul_pow, ← sq_abs (G 1 0), ← mul_pow, hy'] at h
    nlinarith
  have hdenom' (z : UpperHalfPlane) : denom G z = (G 1 1 : ℂ) := by
    simp [denom, hc]
  have hd : G 1 1 ≠ 0 := by
    have h := denom_ne_zero G UpperHalfPlane.I
    rw [hdenom' UpperHalfPlane.I] at h
    exact_mod_cast h
  have hcoe (z : UpperHalfPlane) :
      ((G • z : UpperHalfPlane) : ℂ) =
        ((G 0 0 : ℂ) * (z : ℂ) + (G 0 1 : ℂ)) / (G 1 1 : ℂ) := by
    rw [coe_smul_of_det_pos (by rw [hdet]; exact zero_lt_one), hdenom', num]
  have hreal (x : ℝ) : (G 0 0 * x + G 0 1) / G 1 1 - x = 0 := by
    let δ := (G 0 0 * x + G 0 1) / G 1 1 - x
    change δ = 0
    by_contra hδ
    let y := |δ| / (2 * K)
    have hy : 0 < y := div_pos (abs_pos.mpr hδ) (by positivity)
    let z : UpperHalfPlane := ⟨⟨x, y⟩, hy⟩
    have hre : (G • z).re - z.re = δ := by
      change (((G • z : UpperHalfPlane) : ℂ).re - x) = δ
      rw [hcoe]
      simp [δ, z, coe_mk, Complex.mul_re]
    have habs : |δ| ≤ dist ((G • z : UpperHalfPlane) : ℂ) (z : ℂ) := by
      rw [Complex.dist_eq, ← hre]
      simpa only [Complex.sub_re, coe_re] using
        Complex.abs_re_le_norm (((G • z : UpperHalfPlane) : ℂ) - (z : ℂ))
    have hbound : |δ| ≤ y * K := calc
      |δ| ≤ dist ((G • z : UpperHalfPlane) : ℂ) (z : ℂ) := habs
      _ ≤ y * (Real.exp (dist (G • z) z) - 1) := dist_coe_le (G • z) z
      _ ≤ y * K := mul_le_mul_of_nonneg_left (by linarith [hExp z]) hy.le
    have hy' : y * K = |δ| / 2 := by
      dsimp [y]
      field_simp [hK.ne']
    rw [hy'] at hbound
    linarith [abs_pos.mpr hδ]
  have hb : G 0 1 = 0 := by
    have h : G 0 1 / G 1 1 = 0 := by simpa using hreal 0
    exact (div_eq_zero_iff.mp h).resolve_right hd
  have ha : G 0 0 = G 1 1 := by
    have h : G 0 0 / G 1 1 = 1 := by
      exact sub_eq_zero.mp (by simpa [hb] using hreal 1)
    exact (div_eq_iff hd).mp h |>.trans (one_mul _)
  intro z
  apply UpperHalfPlane.coe_injective
  rw [hcoe, ha, hb]
  simp [show (G 1 1 : ℂ) ≠ 0 by exact_mod_cast hd, mul_comm]
