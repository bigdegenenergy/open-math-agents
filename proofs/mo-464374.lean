import OMAStatements.S_mo_464374

open OMA.S_mo_464374
open MeasureTheory Filter Set

theorem OMA.solution : type_of% @OMA.S_mo_464374.main := by
  intro X _ μ q hq f hf
  obtain ⟨a, ha, hμ⟩ : ∃ a : ℝ, 0 < a ∧ 0 < μ {x | a < |f x|} := by
    by_contra! h
    apply hf
    have hz (n : ℕ) : ∀ᵐ x ∂μ, ¬ (1 / (n + 1 : ℝ) < |f x|) := by
      have hn : 0 < 1 / (n + 1 : ℝ) := by positivity
      rw [ae_iff]
      simpa only [not_not] using (nonpos_iff_eq_zero.mp (h _ hn))
    filter_upwards [ae_all_iff.mpr hz] with x hx
    change f x = 0
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hne)
    exact hx n hn
  let b : ENNReal := min 1 (μ {x | a < |f x|})
  let c : ENNReal := ENNReal.ofReal (min ((a / 2) ^ (q - 1)) (a ^ (q - 1)))
  let d : ENNReal := (c * b) * ENNReal.ofReal (a - a / 2)
  have hb : 0 < b := lt_min one_pos hμ
  have hc : 0 < c := ENNReal.ofReal_pos.mpr
    (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos ha _))
  have hd : 0 < d := ENNReal.mul_pos
    (ENNReal.mul_pos hc.ne' hb.ne').ne' (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hr : 0 < 1 / q := one_div_pos.mpr hq
  have hd' : (d ^ (1 / q)) ≠ 0 := (ENNReal.rpow_pos_of_nonneg hd hr.le).ne'
  have hlim : Tendsto (fun p : ℝ => ENNReal.ofReal (p ^ (1 / q))) atTop (nhds ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_rpow_atTop hr)
  apply tendsto_nhds_top_mono (f := fun p : ℝ => ENNReal.ofReal (p ^ (1 / q)) * d ^ (1 / q))
  · simpa only [ENNReal.top_mul hd'] using ENNReal.Tendsto.mul_const hlim (Or.inl (by simp) :
      (⊤ : ENNReal) ≠ 0 ∨ d ^ (1 / q) ≠ ⊤)
  filter_upwards [eventually_ge_atTop q] with p hp
  have hp0 : 0 < p := hq.trans_le hp
  have he0 : 0 ≤ q / p := div_nonneg hq.le hp0.le
  have he1 : q / p ≤ 1 := (div_le_one hp0).mpr hp
  have hsub : Ioo (a / 2) a ⊆ Ioi (0 : ℝ) :=
    fun t ht => (half_pos ha).trans ht.1
  have hbound : ∀ t ∈ Ioo (a / 2) a,
      c * b ≤ ENNReal.ofReal (t ^ (q - 1)) * (μ {x | t < |f x|}) ^ (q / p) := by
    intro t ht
    have hct : c ≤ ENNReal.ofReal (t ^ (q - 1)) := by
      apply ENNReal.ofReal_le_ofReal
      by_cases he : 0 ≤ q - 1
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow (half_pos ha).le ht.1.le he)
      · exact (min_le_right _ _).trans
          (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (le_of_not_ge he) (hsub ht) ha ht.2.le)
    have hbt : b ≤ (μ {x | t < |f x|}) ^ (q / p) := calc
      b = b ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
      _ ≤ b ^ (q / p) := ENNReal.rpow_le_rpow_of_exponent_ge (min_le_left _ _) he1
      _ ≤ (μ {x | t < |f x|}) ^ (q / p) :=
        ENNReal.rpow_le_rpow
          ((min_le_right _ _).trans (measure_mono fun x hx => ht.2.trans hx)) he0
    gcongr
  have hint : d ≤ ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (q - 1)) * (μ {x | t < |f x|}) ^ (q / p) := calc
    d = ∫⁻ _ in Ioo (a / 2) a, c * b := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    _ ≤ ∫⁻ t in Ioo (a / 2) a,
        ENNReal.ofReal (t ^ (q - 1)) * (μ {x | t < |f x|}) ^ (q / p) :=
      lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hbound))
    _ ≤ _ := lintegral_mono_set hsub
  unfold lorentzNorm
  have := ENNReal.rpow_le_rpow hint hr.le
  gcongr
