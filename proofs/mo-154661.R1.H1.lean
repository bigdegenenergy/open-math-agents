import OMAReductions.R_mo_154661_R1

/-! Credit: @bigdegenenergy. -/

open Filter
open scoped Topology

private lemma avoids_gamma_poles {z : ℂ} (hz : 0 < z.re) (n : ℕ) : z ≠ -(n : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem OMA.solution : OMA.R_mo_154661_R1.H1 := by
  intro s hs hzero
  have hs0 : s ≠ 0 := by
    intro h
    subst s
    rw [riemannZeta_zero] at hzero
    norm_num at hzero
  have hs1 : s ≠ 1 := by
    intro h
    subst s
    norm_num at hs
  let t : ℂ := 1 - s
  have ht : 1 ≤ t.re := by
    simpa [t, Complex.sub_re, Complex.one_re] using (sub_le_sub_left hs (1 : ℝ))
  have htpos : 0 < t.re := lt_of_lt_of_le zero_lt_one ht
  have ht1 : t ≠ 1 := by
    intro h
    apply hs0
    exact sub_eq_self.mp h
  have hts : 1 - t = s := sub_sub_cancel _ _
  let p : ℂ := (Real.pi : ℂ)
  have hp : p ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  let A : ℂ → ℂ := fun z => 2 * (2 * p) ^ (-z) * Complex.Gamma z * riemannZeta z
  let C : ℂ → ℂ := fun z => Complex.cos (p * z / 2)
  have hA : A t ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero htwo (Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero htwo hp))))
        (Complex.Gamma_ne_zero_of_re_pos htpos))
      (riemannZeta_ne_zero_of_one_le_re ht)
  have hAd : DifferentiableAt ℂ A t := by
    have hpow : DifferentiableAt ℂ (fun z : ℂ => (2 * p) ^ (-z)) t :=
      (differentiableAt_id.neg).const_cpow (Or.inl (mul_ne_zero htwo hp))
    exact ((hpow.const_mul 2).mul (Complex.differentiableAt_Gamma t (avoids_gamma_poles htpos))).mul
      (differentiableAt_riemannZeta ht1)
  -- The functional equation holds on a neighborhood of the reflected point.
  have heq : (fun z : ℂ => riemannZeta (1 - z)) =ᶠ[𝓝 t] (fun z => A z * C z) := by
    have hnearPos : ∀ᶠ z : ℂ in 𝓝 t, 0 < z.re :=
      Complex.continuous_re.continuousAt.preimage_mem_nhds (Ioi_mem_nhds htpos)
    have hnearOne : ∀ᶠ z : ℂ in 𝓝 t, z ≠ 1 :=
      isOpen_compl_singleton.mem_nhds (by simpa using ht1)
    filter_upwards [hnearPos, hnearOne] with z hz hz1
    simpa only [A, C, p, mul_assoc, mul_comm, mul_left_comm] using
      (riemannZeta_one_sub (avoids_gamma_poles hz) hz1)
  have hC : C t = 0 := by
    have hv := heq.eq_of_nhds
    change riemannZeta (1 - t) = A t * C t at hv
    rw [hts, hzero] at hv
    exact (mul_eq_zero.mp hv.symm).resolve_left hA
  have hsin : Complex.sin (p * t / 2) ≠ 0 := by
    intro h
    have hh := Complex.sin_sq_add_cos_sq (x := p * t / 2)
    change Complex.cos (p * t / 2) = 0 at hC
    rw [h, hC] at hh
    norm_num at hh
  have hlinear : HasDerivAt (fun z : ℂ => p * z / 2) (p / 2) t :=
    (hasDerivAt_const_mul p).div_const 2
  have hCd : HasDerivAt C (-Complex.sin (p * t / 2) * (p / 2)) t := by
    simpa only [C, Function.comp_def] using
      (Complex.hasDerivAt_cos (p * t / 2)).comp t hlinear
  have hr := (hAd.hasDerivAt.mul hCd).congr_of_eventuallyEq heq
  have hl := ((differentiableAt_riemannZeta hs1).hasDerivAt :
      HasDerivAt riemannZeta (deriv riemannZeta s) s)
  rw [← hts] at hl
  have hd := (hl.comp_const_sub 1 t).unique hr
  intro h
  rw [hts, h, hC, mul_zero, zero_add, neg_zero] at hd
  exact mul_ne_zero hA (mul_ne_zero (neg_ne_zero.mpr hsin) (div_ne_zero hp htwo)) hd.symm
