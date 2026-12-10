import OMAStatements.S_mo_433288

open OMA.S_mo_433288

namespace OMA.P_mo_433288

lemma poly_bnd (k1 k2 k3 k4 : ℝ)
    (h : ∀ s : ℝ, 0 ≤ k1*s + k2*s^2 + k3*s^3 + k4*s^4) (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) :
    |k1| ≤ (|k2| + |k3| + |k4| + 1) * e ∧ (k1 = 0 → -k2 ≤ (|k2| + |k3| + |k4| + 1) * e) := by
  have h1 := h e
  have h2 := h (-e)
  have e2 : e^2 ≤ e := by nlinarith
  have e3 : e^3 ≤ e^2 := by nlinarith
  have e4 : e^4 ≤ e^3 := by nlinarith
  have a2 : k2 * e^2 ≤ |k2| * e^2 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have a3 : k3 * e^3 ≤ |k3| * e^3 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have a3' : -k3 * e^3 ≤ |k3| * e^3 := mul_le_mul_of_nonneg_right (neg_le_abs _) (by positivity)
  have a4 : k4 * e^4 ≤ |k4| * e^4 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have b3 : |k3| * e^3 ≤ |k3| * e^2 := mul_le_mul_of_nonneg_left e3 (abs_nonneg _)
  have b4 : |k4| * e^4 ≤ |k4| * e^2 := mul_le_mul_of_nonneg_left (e4.trans e3) (abs_nonneg _)
  have b4' : |k4| * e^4 ≤ |k4| * e^3 := mul_le_mul_of_nonneg_left e4 (abs_nonneg _)
  have n2 := abs_nonneg k2
  have n3 := abs_nonneg k3
  have n4 := abs_nonneg k4
  have hm : (-e)^3 = -e^3 := by ring
  have hm2 : (-e)^2 = e^2 := by ring
  have hm4 : (-e)^4 = e^4 := by ring
  rw [hm, hm2, hm4] at h2
  constructor
  · have u1 : -k1 * e ≤ (|k2| + |k3| + |k4| + 1) * e^2 := by nlinarith
    have u2 : k1 * e ≤ (|k2| + |k3| + |k4| + 1) * e^2 := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith
  · intro hk1
    subst hk1
    have e3p : 0 ≤ e^3 := by positivity
    have u : -k2 * e^2 ≤ ((|k2| + |k3| + |k4| + 1) * e) * e^2 := by nlinarith
    exact le_of_mul_le_mul_right u (by positivity)

lemma poly_aux (k1 k2 k3 k4 : ℝ)
    (h : ∀ s : ℝ, 0 ≤ k1*s + k2*s^2 + k3*s^3 + k4*s^4) : k1 = 0 ∧ 0 ≤ k2 := by
  set K : ℝ := |k2| + |k3| + |k4| + 1 with hK
  have hKpos : 0 < K := by positivity
  have hk1 : k1 = 0 := by
    by_contra hne
    have hp : 0 < |k1| := abs_pos.2 hne
    set e := min 1 (|k1| / (2 * K)) with he
    have he0 : 0 < e := lt_min one_pos (by positivity)
    have he1 : e ≤ 1 := min_le_left _ _
    have he2 : e ≤ |k1| / (2 * K) := min_le_right _ _
    have := (poly_bnd k1 k2 k3 k4 h e he0 he1).1
    have h3 : K * e ≤ |k1| / 2 := by
      calc K * e ≤ K * (|k1| / (2 * K)) := mul_le_mul_of_nonneg_left he2 hKpos.le
        _ = |k1| / 2 := by field_simp
    linarith
  refine ⟨hk1, ?_⟩
  by_contra hneg
  replace hneg := not_le.1 hneg
  set e := min 1 (-k2 / (2 * K)) with he
  have hp : 0 < -k2 := by linarith
  have he0 : 0 < e := lt_min one_pos (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : e ≤ -k2 / (2 * K) := min_le_right _ _
  have := (poly_bnd k1 k2 k3 k4 h e he0 he1).2 hk1
  have h3 : K * e ≤ -k2 / 2 := by
    calc K * e ≤ K * (-k2 / (2 * K)) := mul_le_mul_of_nonneg_left he2 hKpos.le
      _ = -k2 / 2 := by field_simp
  linarith

end OMA.P_mo_433288

theorem OMA.solution : type_of% @OMA.S_mo_433288.main := by
  intro n _ _ _ A
  set T := Matrix.toEuclideanLin A with hT
  have hQ : ∀ v, OMA.S_mo_433288.quadraticValue A v = inner ℂ v (T v) := fun v => rfl
  have hTc : Continuous fun v : EuclideanSpace ℂ n => T v := T.continuous_of_finiteDimensional
  have hcont : Continuous fun v : EuclideanSpace ℂ n =>
      ‖OMA.S_mo_433288.quadraticValue A v‖ ^ 2 := by
    simp only [hQ]
    exact (continuous_id.inner hTc).norm.pow 2
  obtain ⟨i⟩ := (inferInstance : Nonempty n)
  have hne : (Metric.sphere (0 : EuclideanSpace ℂ n) 1).Nonempty :=
    ⟨EuclideanSpace.single i 1, by simp⟩
  obtain ⟨x, hxS, hxmin⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℂ n) 1).exists_isMinOn hne hcont.continuousOn
  have hx1 : ‖x‖ = 1 := by simpa using hxS
  have hmin1 : ∀ y : EuclideanSpace ℂ n, ‖y‖ = 1 →
      ‖OMA.S_mo_433288.quadraticValue A x‖ ^ 2 ≤ ‖OMA.S_mo_433288.quadraticValue A y‖ ^ 2 :=
    fun y hy => hxmin (mem_sphere_zero_iff_norm.2 hy)
  refine ⟨x, hx1, hmin1, ?_, ?_⟩
  · set c := ‖OMA.S_mo_433288.quadraticValue A x‖ with hc
    rcases (norm_nonneg (OMA.S_mo_433288.quadraticValue A x)).eq_or_lt with h0 | hpos
    · refine ⟨0, by simp, fun y => ?_⟩
      rw [hc, ← h0]; simp
    have hmin : ∀ v : EuclideanSpace ℂ n, c * ‖v‖ ^ 2 ≤ ‖OMA.S_mo_433288.quadraticValue A v‖ := by
      intro v
      rcases eq_or_ne v 0 with rfl | hv
      · simp [hQ]
      · have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
        set u : EuclideanSpace ℂ n := ((‖v‖⁻¹ : ℝ) : ℂ) • v with hu_def
        have hu : ‖u‖ = 1 := by
          rw [hu_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          field_simp
        have hQu : OMA.S_mo_433288.quadraticValue A u
            = ((‖v‖⁻¹ ^ 2 : ℝ) : ℂ) * OMA.S_mo_433288.quadraticValue A v := by
          simp only [hQ, hu_def, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
          push_cast; ring
        have h1 := hmin1 u hu
        have h2 : c ≤ ‖OMA.S_mo_433288.quadraticValue A u‖ :=
          (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
        rw [hQu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
          le_inv_mul_iff₀ (by positivity)] at h2
        linarith [mul_comm c (‖v‖ ^ 2)]
    set q0 := OMA.S_mo_433288.quadraticValue A x with hq0
    set z : ℂ := q0 / (c : ℂ) with hz
    have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hznorm : ‖z‖ = 1 := by
      rw [hz, norm_div, Complex.norm_real, Real.norm_of_nonneg (by rw [hc]; exact hpos.le), ← hc]
      exact div_self (by rw [hc]; exact hpos.ne')
    have hRx : star z * q0 = (c : ℂ) := by
      rw [hz, star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
        Complex.conj_mul', ← hc]
      field_simp
    refine ⟨z, hznorm.le, fun y => ?_⟩
    by_contra hlt
    replace hlt := not_le.1 hlt
    set α := inner ℂ x (T y) with hα
    set β := inner ℂ y (T x) with hβ
    set γ := star z * α - z * (starRingEnd ℂ) β with hγ
    set μ : ℂ := if γ = 0 then 1 else (starRingEnd ℂ) γ with hμ
    have hμ0 : μ ≠ 0 := by
      rw [hμ]; split_ifs with h
      · exact one_ne_zero
      · simpa using h
    have hμγ : (μ * γ).im = 0 := by
      rw [hμ]; split_ifs with h
      · simp [h]
      · rw [mul_comm, Complex.mul_conj]; simp
    set w : EuclideanSpace ℂ n := μ • y with hw
    set M := star z * (inner ℂ x (T w) + inner ℂ w (T x)) with hM
    have hMim : M.im = 0 := by
      rw [← hμγ, hM, hw, map_smul, inner_smul_right, inner_smul_left, ← hα, ← hβ, hγ]
      simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re, Complex.sub_im,
        Complex.sub_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hRw : star z * OMA.S_mo_433288.quadraticValue A w
        = ((‖μ‖ ^ 2 : ℝ) : ℂ) * (star z * OMA.S_mo_433288.quadraticValue A y) := by
      rw [hQ, hQ, hw, map_smul, inner_smul_left, inner_smul_right]
      have : (starRingEnd ℂ) μ * μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj']; push_cast; ring
      rw [← this]; ring
    have hwn : ‖w‖ = ‖μ‖ * ‖y‖ := by rw [hw, norm_smul]
    have hμpos : 0 < ‖μ‖ := norm_pos_iff.2 hμ0
    set a := (star z * OMA.S_mo_433288.quadraticValue A w).re with ha
    set b := (star z * OMA.S_mo_433288.quadraticValue A w).im with hb
    set N := ‖w‖ ^ 2 with hN
    set p := (inner ℂ x w).re with hp
    set m := M.re with hm
    have haN : a < c * N := by
      rw [ha, hRw, Complex.re_ofReal_mul, hN, hwn]
      have : 0 < ‖μ‖ ^ 2 := by positivity
      nlinarith
    have key : ∀ s : ℝ, 0 ≤ (2*c*(m - 2*c*p))*s + (m^2 + 2*c*a - 4*c^2*p^2 - 2*c^2*N)*s^2
        + (2*m*a - 4*c^2*p*N)*s^3 + (a^2 + b^2 - c^2*N^2)*s^4 := by
      intro s
      have hv := hmin (x + (s : ℂ) • w)
      have hexp : star z * OMA.S_mo_433288.quadraticValue A (x + (s : ℂ) • w)
          = (c : ℂ) + (s : ℂ) * M + (s : ℂ)^2 * (star z * OMA.S_mo_433288.quadraticValue A w) := by
        rw [← hRx, hM, hq0]
        simp only [hQ, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, Complex.conj_ofReal]
        ring
      have hnorm : ‖x + (s : ℂ) • w‖ ^ 2 = 1 + 2 * s * p + s ^ 2 * N := by
        rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs, hx1, hN, hp]
        simp
        ring
      have hnR : ‖OMA.S_mo_433288.quadraticValue A (x + (s : ℂ) • w)‖
          = ‖star z * OMA.S_mo_433288.quadraticValue A (x + (s : ℂ) • w)‖ := by
        rw [norm_mul, norm_star, hznorm, one_mul]
      have hnn : 0 ≤ c * ‖x + (s : ℂ) • w‖ ^ 2 :=
        mul_nonneg (by rw [hc]; exact norm_nonneg _) (sq_nonneg _)
      rw [hnR, hexp, hnorm] at hv
      rw [hnorm] at hnn
      have hsq := pow_le_pow_left₀ hnn hv 2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, sq, ← ha, ← hb, ← hm, hMim] at hsq
      nlinarith [hsq]
    obtain ⟨k1, k2⟩ := OMA.P_mo_433288.poly_aux _ _ _ _ key
    have hm2 : m = 2 * c * p := by
      have : c * (m - 2 * c * p) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    rw [hm2] at k2
    nlinarith
  · rintro d ⟨z, hz, hd⟩
    have := hd x
    rw [hx1] at this
    calc d = d * 1 ^ 2 := by ring
      _ ≤ (star z * OMA.S_mo_433288.quadraticValue A x).re := this
      _ ≤ ‖star z * OMA.S_mo_433288.quadraticValue A x‖ := Complex.re_le_norm _
      _ = ‖z‖ * ‖OMA.S_mo_433288.quadraticValue A x‖ := by rw [norm_mul, norm_star]
      _ ≤ 1 * ‖OMA.S_mo_433288.quadraticValue A x‖ := by gcongr
      _ = _ := one_mul _
