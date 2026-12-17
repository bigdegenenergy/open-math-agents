import OMAStatements.S_mo_319845

open OMA.S_mo_319845 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_319845.main := by
  intro B hB
  let w := min 1 (width B / 2)
  let M := B * Real.cosh 1
  have hwB : 0 < width B :=
    Real.arsinh_pos_iff.mpr (one_div_pos.mpr (Real.sinh_pos_iff.mpr (by linarith)))
  have hw : 0 < w := lt_min (by norm_num) (by linarith)
  have hw₁ : w ≤ 1 := min_le_left _ _
  have hM : 0 < M := mul_pos hB (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _))
  refine ⟨M / w, div_pos hM hw, ?_⟩
  intro C P _ μ _ pants l len area hpants hl harea hlen hcollar
  obtain ⟨a, ha⟩ := hpants
  obtain ⟨hla, haB⟩ := hl a ha
  have hwa : w < width (l a) := by
    calc
      w ≤ width B / 2 := min_le_right _ _
      _ < width B := by linarith
      _ ≤ width (l a) := by
        apply Real.arsinh_le_arsinh.mpr
        apply one_div_le_one_div_of_le (Real.sinh_pos_iff.mpr (by linarith))
        exact Real.sinh_le_sinh.mpr (by linarith)
  refine ⟨a, ha, csSup_le (Set.range_nonempty _) ?_⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨ρ, hinner, houter, hA⟩ := hcollar a ha w hw hwa p
  let L := len p a
  have hL : 0 ≤ L := hlen p a
  have hrow : ∀ᵐ t ∂μ, L ^ 2 ≤ M * (∫ z, (ρ t z)^2 * circ (l a) w t ∂μ) := by
    filter_upwards [hinner] with t ht
    obtain ⟨hfirst, hsecond, hlength⟩ := ht
    let c := circ (l a) w t
    have hc : 0 ≤ c :=
      mul_nonneg hla.le (le_trans zero_le_one (Real.one_le_cosh _))
    have hcM : c ≤ M := by
      have ht0 : 0 ≤ t.val := t.property.1
      have ht1 : t.val ≤ 1 := t.property.2
      have hwt0 : 0 ≤ w * t.val := mul_nonneg hw.le ht0
      have hwt1 : w * t.val ≤ 1 := by
        calc
          w * t.val ≤ w * 1 := mul_le_mul_of_nonneg_left ht1 hw.le
          _ ≤ 1 := by simpa using hw₁
      have hcosh : Real.cosh (w * t.val) ≤ Real.cosh 1 := by
        apply Real.cosh_le_cosh.mpr
        simpa [abs_of_nonneg hwt0] using hwt1
      exact mul_le_mul haB hcosh
        (le_trans zero_le_one (Real.one_le_cosh _)) hB.le
    have hpoint (z : I) :
        (2 * M * L) * (ρ t z * c) - M ^ 2 * ((ρ t z)^2 * c) ≤ L ^ 2 * M := by
      have hs := mul_nonneg hc (sq_nonneg (M * ρ t z - L))
      have hb := mul_le_mul_of_nonneg_left hcM (sq_nonneg L)
      nlinarith only [hs, hb]
    have hi := integral_mono_ae
      ((hfirst.const_mul (2 * M * L)).sub (hsecond.const_mul (M ^ 2)))
      (integrable_const (L ^ 2 * M))
      (Filter.Eventually.of_forall hpoint)
    rw [integral_sub' (hfirst.const_mul (2 * M * L)) (hsecond.const_mul (M ^ 2)),
      integral_const_mul, integral_const_mul] at hi
    have hi' : (2 * M * L) * (∫ z, ρ t z * c ∂μ) -
        M ^ 2 * (∫ z, (ρ t z)^2 * c ∂μ) ≤ L ^ 2 * M := by
      simpa using hi
    change L ≤ ∫ z, ρ t z * c ∂μ at hlength
    have hmul := mul_le_mul_of_nonneg_left hlength
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM.le) hL)
    apply le_of_mul_le_mul_left _ hM
    nlinarith only [hi', hmul]
  have hout := integral_mono_ae (integrable_const (L ^ 2)) (houter.const_mul M) hrow
  rw [integral_const_mul] at hout
  have hbound : L ^ 2 ≤ M * (∫ t, ∫ z, (ρ t z)^2 * circ (l a) w t ∂μ ∂μ) := by
    simpa using hout
  have hE : (∫ t, ∫ z, (ρ t z)^2 * circ (l a) w t ∂μ ∂μ) ≤ area p / w :=
    (le_div_iff₀ hw).mpr (by simpa only [mul_comm] using hA)
  apply (div_le_iff₀ (harea p)).mpr
  calc
    L ^ 2 ≤ M * (∫ t, ∫ z, (ρ t z)^2 * circ (l a) w t ∂μ ∂μ) := hbound
    _ ≤ M * (area p / w) := mul_le_mul_of_nonneg_left hE hM.le
    _ = M / w * area p := by ring
