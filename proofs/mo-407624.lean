import OMAStatements.S_mo_407624

open OMA.S_mo_407624

theorem OMA.solution : type_of% @OMA.S_mo_407624.main := by
  intro x T ψ c₀ C₁ C₂ θ φ Z hT hTx hc₀ _ hC₂ hθ hθmono hφ hφmono hZ herr hsum
  have hx : 1 ≤ x := hT.trans hTx
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT
  have hlogs : Real.log T ≤ Real.log x := Real.log_le_log hTpos hTx
  have hsquares : Real.log T ^ 2 ≤ Real.log x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlogs) (add_nonneg hlogx hlogT)]
  have htwoT : 0 ≤ 2 * T + 1 := by linarith
  let δ := c₀ * θ (2 * T + 1) / φ (2 * T + 1)
  let E := Real.exp (-c₀ * θ (2 * T + 1) * Real.log x / φ (2 * T + 1))
  have hfactor : Real.exp (Real.log x * (1 - δ)) = x * E := by
    have hexponent : Real.log x * (1 - δ) =
        Real.log x + (-c₀ * θ (2 * T + 1) * Real.log x / φ (2 * T + 1)) := by
      dsimp [δ]
      ring
    rw [hexponent, Real.exp_add, Real.exp_log hxpos]
  have hpoint (ρ : ℂ) (hρ : ρ ∈ Z) :
      ‖(x : ℂ) ^ ρ / ρ‖ ≤ (x * E) * ‖ρ‖⁻¹ := by
    let u := 2 * |ρ.im| + 1
    have hu : 0 ≤ u := by dsimp [u]; linarith [abs_nonneg ρ.im]
    have huT : u ≤ 2 * T + 1 := by dsimp [u]; linarith [(hZ ρ hρ).1]
    have hδ : δ ≤ c₀ * θ u / φ u := by
      calc
        δ ≤ c₀ * θ (2 * T + 1) / φ u :=
          div_le_div_of_nonneg_left (mul_nonneg hc₀.le (hθ _ htwoT).le)
            (hφ u hu) (hφmono u _ hu huT)
        _ ≤ c₀ * θ u / φ u :=
          (div_le_div_iff_of_pos_right (hφ u hu)).mpr
            (mul_le_mul_of_nonneg_left (hθmono u _ hu huT) hc₀.le)
    have hre : ρ.re ≤ 1 - δ :=
      (hZ ρ hρ).2.trans (sub_le_sub_left hδ 1)
    have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
    have hpow : ‖(x : ℂ) ^ ρ‖ ≤ x * E := by
      rw [Complex.cpow_def_of_ne_zero hxne, Complex.norm_exp,
        ← Complex.ofReal_log hxpos.le, Complex.re_ofReal_mul, ← hfactor]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre hlogx)
    rw [norm_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  let S : ℂ := ∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ
  have hsbound : ‖S‖ ≤ C₂ * x * (Real.log x) ^ 2 * E := by
    calc
      ‖S‖ ≤ ∑ ρ ∈ Z, ‖(x : ℂ) ^ ρ / ρ‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, (x * E) * ‖ρ‖⁻¹ := Finset.sum_le_sum hpoint
      _ = (x * E) * ∑ ρ ∈ Z, ‖ρ‖⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (x * E) * (C₂ * (Real.log x) ^ 2) :=
        mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hsquares hC₂))
          (mul_nonneg hxpos.le (Real.exp_pos _).le)
      _ = C₂ * x * (Real.log x) ^ 2 * E := by ring
  calc
    |ψ - x| = ‖(ψ : ℂ) - (x : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖((ψ : ℂ) - (x : ℂ) + S) + (-S)‖ := by rw [add_assoc, add_neg_cancel, add_zero]
    _ ≤ ‖(ψ : ℂ) - (x : ℂ) + S‖ + ‖S‖ := by
      simpa only [norm_neg] using norm_add_le ((ψ : ℂ) - (x : ℂ) + S) (-S)
    _ ≤ C₁ * x * Real.log x / T + C₂ * x * (Real.log x) ^ 2 * E :=
      add_le_add herr hsbound
    _ = _ := add_comm _ _
