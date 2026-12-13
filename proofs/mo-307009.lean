import OMAStatements.S_mo_307009

open OMA.S_mo_307009

namespace OMA.P_mo_307009

open MeasureTheory Filter Set
open scoped Topology

/-! ### Part 1: Sharp Dirichlet Poincare (Wirtinger) inequality on [0, L] -/

private lemma hasDerivAt_sin_mul (k x : ℝ) :
    HasDerivAt (fun t => Real.sin (k * t)) (k * Real.cos (k * x)) x :=
  ((Real.hasDerivAt_sin (k * x)).comp x ((hasDerivAt_id x).const_mul k)).congr_deriv (by simp; ring)

private lemma hasDerivAt_cos_mul (k x : ℝ) :
    HasDerivAt (fun t => Real.cos (k * t)) (-k * Real.sin (k * x)) x :=
  ((Real.hasDerivAt_cos (k * x)).comp x ((hasDerivAt_id x).const_mul k)).congr_deriv (by simp; ring)

private lemma integral_sin_mul_sq {L : ℝ} (hL : 0 < L) :
    ∫ x in (0 : ℝ)..L, Real.sin (Real.pi * x / L) ^ 2 = L / 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hL0 : L ≠ 0 := hL.ne'
  let F : ℝ → ℝ := fun x => x / 2 - (L / (4 * Real.pi)) * Real.sin (2 * Real.pi * x / L)
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt F (Real.sin (Real.pi * x / L) ^ 2) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).div_const 2
    have harg : HasDerivAt (fun t : ℝ => 2 * Real.pi * t / L) (2 * Real.pi / L) x :=
      (((hasDerivAt_id x).const_mul (2 * Real.pi)).div_const L).congr_deriv (by simp)
    have hd2 := ((Real.hasDerivAt_sin _).comp x harg).const_mul (L / (4 * Real.pi))
    refine (hd1.sub hd2).congr_deriv ?_
    have hcos : Real.cos (2 * Real.pi * x / L) = 1 - 2 * Real.sin (Real.pi * x / L) ^ 2 := by
      have h2 : 2 * Real.pi * x / L = 2 * (Real.pi * x / L) := by ring
      rw [h2, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (Real.pi * x / L)]
    rw [hcos]
    field_simp [hpi, hL0]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF]
  · have h2pi : 2 * Real.pi * L / L = 2 * Real.pi := by field_simp [hL0]
    simp [F, h2pi, Real.sin_two_pi]
  · exact Continuous.intervalIntegrable (by fun_prop) 0 L

private lemma integral_cos_mul_sq {L : ℝ} (hL : 0 < L) :
    ∫ x in (0 : ℝ)..L, Real.cos (Real.pi * x / L) ^ 2 = L / 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hL0 : L ≠ 0 := hL.ne'
  let F : ℝ → ℝ := fun x => x / 2 + (L / (4 * Real.pi)) * Real.sin (2 * Real.pi * x / L)
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt F (Real.cos (Real.pi * x / L) ^ 2) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).div_const 2
    have harg : HasDerivAt (fun t : ℝ => 2 * Real.pi * t / L) (2 * Real.pi / L) x :=
      (((hasDerivAt_id x).const_mul (2 * Real.pi)).div_const L).congr_deriv (by simp)
    have hd2 := ((Real.hasDerivAt_sin _).comp x harg).const_mul (L / (4 * Real.pi))
    refine (hd1.add hd2).congr_deriv ?_
    have hcos : Real.cos (2 * Real.pi * x / L) = 2 * Real.cos (Real.pi * x / L) ^ 2 - 1 := by
      have h2 : 2 * Real.pi * x / L = 2 * (Real.pi * x / L) := by ring
      rw [h2, Real.cos_two_mul]
    rw [hcos]
    field_simp [hpi, hL0]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF]
  · have h2pi : 2 * Real.pi * L / L = 2 * Real.pi := by field_simp [hL0]
    simp [F, h2pi, Real.sin_two_pi]
  · exact Continuous.intervalIntegrable (by fun_prop) 0 L

private lemma poincare_dirichlet {L : ℝ} {u u' : ℝ → ℝ}
    (hL : 0 < L)
    (hu : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt u (u' x) x)
    (hu' : ContinuousOn u' (Set.Icc (0 : ℝ) L))
    (hu0 : u 0 = 0)
    (huL : u L = 0) :
    (Real.pi / L) ^ 2 * ∫ x in (0 : ℝ)..L, u x ^ 2 ≤ ∫ x in (0 : ℝ)..L, u' x ^ 2 ∧
    ((Real.pi / L) ^ 2 * ∫ x in (0 : ℝ)..L, u x ^ 2 = ∫ x in (0 : ℝ)..L, u' x ^ 2 ↔
      ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) L, u x = c * Real.sin (Real.pi * x / L)) := by
  have hk_pos : 0 < Real.pi / L := div_pos Real.pi_pos hL
  set k : ℝ := Real.pi / L
  have hkL : k * L = Real.pi := div_mul_cancel₀ Real.pi hL.ne'
  let s : ℝ → ℝ := fun x => Real.sin (k * x)
  let s' : ℝ → ℝ := fun x => k * Real.cos (k * x)
  let g : ℝ → ℝ := fun x => u x ^ 2 * s' x / s x
  have hs_pos : ∀ x ∈ Set.Ioo (0 : ℝ) L, 0 < s x := by
    intro x hx
    apply Real.sin_pos_of_pos_of_lt_pi (mul_pos hk_pos hx.1)
    calc k * x < k * L := mul_lt_mul_of_pos_left hx.2 hk_pos
      _ = Real.pi := hkL
  have hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) L) := fun x hx =>
    (hu x hx).continuousAt.continuousWithinAt
  have hdiff_int : IntervalIntegrable (fun x => u' x ^ 2 - k ^ 2 * u x ^ 2) volume 0 L := by
    refine ContinuousOn.intervalIntegrable_of_Icc hL.le ?_
    exact (hu'.pow 2).sub (continuousOn_const.mul (hu_cont.pow 2))
  have hu2_int : IntervalIntegrable (fun x => u x ^ 2) volume 0 L :=
    (hu_cont.pow 2).intervalIntegrable_of_Icc hL.le
  have hu'2_int : IntervalIntegrable (fun x => u' x ^ 2) volume 0 L :=
    (hu'.pow 2).intervalIntegrable_of_Icc hL.le
  have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) L,
      HasDerivAt g (u' x ^ 2 - k ^ 2 * u x ^ 2 - (u' x - u x * s' x / s x) ^ 2) x := by
    intro x hx
    have hsx : s x ≠ 0 := (hs_pos x hx).ne'
    have hux : HasDerivAt u (u' x) x := hu x ⟨hx.1.le, hx.2.le⟩
    have hs_d : HasDerivAt s (s' x) x := hasDerivAt_sin_mul k x
    have hs'_d : HasDerivAt s' (-k ^ 2 * s x) x :=
      ((hasDerivAt_cos_mul k x).const_mul k).congr_deriv (by ring)
    have hnum : HasDerivAt (fun t => u t ^ 2 * s' t)
        (2 * u x * u' x * s' x + u x ^ 2 * (-k ^ 2 * s x)) x := by
      have h1' : HasDerivAt (fun t => u t ^ 2) (2 * u x * u' x) x :=
        (hux.pow 2).congr_deriv (by simp)
      exact h1'.mul hs'_d
    exact (hnum.div hs_d hsx).congr_deriv (by field_simp [hsx]; ring)
  have hrem_int_on : ∀ a b : ℝ, 0 < a → a ≤ b → b < L →
      IntervalIntegrable (fun x => (u' x - u x * s' x / s x) ^ 2) volume a b := by
    intro a b ha hab hb
    have hsub_icc : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) L :=
      fun x hx => ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩
    have hsub_icc0 : Set.Icc a b ⊆ Set.Icc (0 : ℝ) L :=
      fun x hx => ⟨ha.le.trans hx.1, hx.2.trans hb.le⟩
    have hcont_rem : ContinuousOn (fun x => (u' x - u x * s' x / s x) ^ 2) (Set.Icc a b) := by
      refine (ContinuousOn.sub (hu'.mono hsub_icc0) ?_).pow 2
      refine ContinuousOn.div ((hu_cont.mono hsub_icc0).mul (Continuous.continuousOn (by fun_prop)))
        (Continuous.continuousOn (by fun_prop)) ?_
      intro x hx
      exact (hs_pos x (hsub_icc hx)).ne'
    exact hcont_rem.intervalIntegrable_of_Icc hab
  have hpicone : ∀ a b : ℝ, 0 < a → a ≤ b → b < L →
      ∫ x in a..b, (u' x ^ 2 - k ^ 2 * u x ^ 2) =
        (∫ x in a..b, (u' x - u x * s' x / s x) ^ 2) + (g b - g a) := by
    intro a b ha hab hb
    have hsub_icc : Set.uIcc a b ⊆ Set.Ioo (0 : ℝ) L := by
      rw [Set.uIcc_of_le hab]
      exact fun x hx => ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩
    have hsub_icc0 : Set.uIcc a b ⊆ Set.uIcc 0 L := by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le hL.le]
      exact fun x hx => ⟨ha.le.trans hx.1, hx.2.trans hb.le⟩
    have hrem_int := hrem_int_on a b ha hab hb
    have hdiff_ab := hdiff_int.mono_set hsub_icc0
    have hdg_int := hdiff_ab.sub hrem_int
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hg_deriv x (hsub_icc hx)) hdg_int
    rw [intervalIntegral.integral_sub hdiff_ab hrem_int] at hftc
    linarith
  -- Limits of g ε and g (L - ε) as ε → 0+
  have hsin_slope : Tendsto (fun y : ℝ => Real.sin y / y) (𝓝[≠] 0) (𝓝 1) := by
    have hs0 := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa [smul_eq_mul, div_eq_inv_mul] using hs0
  have hkε_ne : Tendsto (fun ε : ℝ => k * ε) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ => k * ε) (𝓝 0) (𝓝 (k * 0)) :=
        (continuous_const_mul k).continuousAt.tendsto
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (mul_pos hk_pos hε).ne'
  have hsin_lim : Tendsto (fun ε : ℝ => Real.sin (k * ε) / (k * ε)) (𝓝[>] 0) (𝓝 1) :=
    hsin_slope.comp hkε_ne
  have hg_zero : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hu_slope0 : Tendsto (fun ε : ℝ => u ε / ε) (𝓝[>] 0) (𝓝 (u' 0)) := by
      have h0 := (hu 0 ⟨le_rfl, hL.le⟩).tendsto_slope_zero_right
      simpa [hu0, smul_eq_mul, div_eq_inv_mul] using h0
    have hu_lim0 : Tendsto u (𝓝[>] 0) (𝓝 0) := by
      have h0 := (hu 0 ⟨le_rfl, hL.le⟩).continuousAt.tendsto
      rw [hu0] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hcos_lim0 : Tendsto (fun ε : ℝ => Real.cos (k * ε)) (𝓝[>] 0) (𝓝 1) := by
      have h0 : ContinuousAt (fun ε : ℝ => Real.cos (k * ε)) 0 := by fun_prop
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    have hcomb := (((hu_slope0.mul hu_lim0).mul hcos_lim0).div hsin_lim one_ne_zero)
    rw [mul_zero, zero_mul, zero_div] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hL] with ε hε
    have hε0 : ε ≠ 0 := hε.1.ne'
    have hs0 : Real.sin (k * ε) ≠ 0 := (hs_pos ε hε).ne'
    dsimp only [Pi.div_apply, g, s, s']
    field_simp [hε0, hk_pos.ne', hs0]
  have hg_L : Tendsto (fun ε : ℝ => g (L - ε)) (𝓝[>] 0) (𝓝 0) := by
    have hu_slopeL : Tendsto (fun ε : ℝ => u (L - ε) / (-ε)) (𝓝[>] 0) (𝓝 (u' L)) := by
      have hL0 := (hu L ⟨hL.le, le_rfl⟩).tendsto_slope_zero
      have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          exact neg_ne_zero.mpr hε.ne'
      refine (hL0.comp hneg).congr' (Eventually.of_forall fun ε => ?_)
      simp [huL, sub_eq_add_neg, smul_eq_mul, div_eq_inv_mul]
    have hu_limL : Tendsto (fun ε : ℝ => u (L - ε)) (𝓝[>] 0) (𝓝 0) := by
      have hL0 := (hu L ⟨hL.le, le_rfl⟩).continuousAt.tendsto
      rw [huL] at hL0
      have hsub : Tendsto (fun ε : ℝ => L - ε) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
        have : ContinuousAt (fun ε : ℝ => L - ε) 0 := by fun_prop
        simpa using this.tendsto.mono_left nhdsWithin_le_nhds
      exact hL0.comp hsub
    have hcos_lim0 : Tendsto (fun ε : ℝ => Real.cos (k * ε)) (𝓝[>] 0) (𝓝 1) := by
      have h0 : ContinuousAt (fun ε : ℝ => Real.cos (k * ε)) 0 := by fun_prop
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    have hcomb := (((hu_slopeL.mul hu_limL).mul hcos_lim0).div hsin_lim one_ne_zero)
    rw [mul_zero, zero_mul, zero_div] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hL] with ε hε
    have hε0 : ε ≠ 0 := hε.1.ne'
    have hsin_eq : s (L - ε) = Real.sin (k * ε) := by
      simp only [s, mul_sub, hkL, Real.sin_pi_sub]
    have hcos_eq : Real.cos (k * (L - ε)) = -Real.cos (k * ε) := by
      rw [mul_sub, hkL, Real.cos_pi_sub]
    have hs0 : s (L - ε) ≠ 0 := by rw [hsin_eq]; exact (hs_pos ε hε).ne'
    dsimp only [Pi.div_apply, g, s']
    rw [hsin_eq, hcos_eq]
    field_simp [hε0, hk_pos.ne', hs0]
  -- Limit of I_ε = ∫ x in ε..(L - ε), (u' x ^ 2 - k ^ 2 * u x ^ 2) as ε → 0+
  let F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, (u' t ^ 2 - k ^ 2 * u t ^ 2)
  have hF_cont : ContinuousOn F (Set.Icc 0 L) := by
    have hint_icc : IntegrableOn (fun t => u' t ^ 2 - k ^ 2 * u t ^ 2) (Set.uIcc 0 L) volume := by
      rw [Set.uIcc_of_le hL.le]
      exact (ContinuousOn.sub (hu'.pow 2) (continuousOn_const.mul (hu_cont.pow 2))).integrableOn_Icc
    simpa [Set.uIcc_of_le hL.le] using intervalIntegral.continuousOn_primitive_interval hint_icc
  have hI_lim : Tendsto (fun ε : ℝ => ∫ x in ε..(L - ε), (u' x ^ 2 - k ^ 2 * u x ^ 2))
      (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..L, (u' x ^ 2 - k ^ 2 * u x ^ 2))) := by
    have hF0 : F 0 = 0 := intervalIntegral.integral_same
    have hFL : F L = ∫ x in (0 : ℝ)..L, (u' x ^ 2 - k ^ 2 * u x ^ 2) := rfl
    have hL_tend : Tendsto (fun ε : ℝ => F (L - ε)) (𝓝[>] 0) (𝓝 (F L)) := by
      refine (hF_cont L ⟨hL.le, le_rfl⟩).tendsto.comp ?_
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : ContinuousAt (fun ε : ℝ => L - ε) 0 := by fun_prop
        simpa using this.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hL] with ε hε
        exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have h0_tend : Tendsto (fun ε : ℝ => F ε) (𝓝[>] 0) (𝓝 (F 0)) := by
      refine (hF_cont 0 ⟨le_rfl, hL.le⟩).tendsto.comp ?_
      refine tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hL] with ε hε
      exact ⟨hε.1.le, hε.2.le⟩
    have hsub := hL_tend.sub h0_tend
    rw [hF0, sub_zero, hFL] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hL)] with ε hε
    have ha_mem : ε ∈ Set.uIcc 0 L := by rw [Set.uIcc_of_le hL.le]; exact ⟨hε.1.le, by linarith [hε.2]⟩
    have hb_mem : L - ε ∈ Set.uIcc 0 L := by rw [Set.uIcc_of_le hL.le]; exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
    exact intervalIntegral.integral_interval_sub_left
      (hdiff_int.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc hb_mem))
      (hdiff_int.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc ha_mem))
  have hg_diff_lim : Tendsto (fun ε : ℝ => g (L - ε) - g ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using hg_L.sub hg_zero
  have hI_nonneg : 0 ≤ ∫ x in (0 : ℝ)..L, (u' x ^ 2 - k ^ 2 * u x ^ 2) := by
    refine le_of_tendsto_of_tendsto hg_diff_lim hI_lim ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hL)] with ε hε
    have hle : ε ≤ L - ε := by linarith [hε.2]
    have hb : L - ε < L := by linarith [hε.1]
    rw [hpicone ε (L - ε) hε.1 hle hb]
    have hnn : 0 ≤ ∫ x in ε..(L - ε), (u' x - u x * s' x / s x) ^ 2 :=
      intervalIntegral.integral_nonneg hle (fun _ _ => sq_nonneg _)
    linarith
  have hineq : k ^ 2 * ∫ x in (0 : ℝ)..L, u x ^ 2 ≤ ∫ x in (0 : ℝ)..L, u' x ^ 2 := by
    have hsub := intervalIntegral.integral_sub hu'2_int (hu2_int.const_mul (k ^ 2))
    rw [intervalIntegral.integral_const_mul] at hsub
    linarith
  refine ⟨hineq, ?_⟩
  constructor
  · intro heq
    have hI_zero : ∫ x in (0 : ℝ)..L, (u' x ^ 2 - k ^ 2 * u x ^ 2) = 0 := by
      have hsub := intervalIntegral.integral_sub hu'2_int (hu2_int.const_mul (k ^ 2))
      rw [intervalIntegral.integral_const_mul] at hsub
      linarith
    have hrem_zero : ∀ x ∈ Set.Ioo (0 : ℝ) L, u' x - u x * s' x / s x = 0 := by
      intro x hx
      by_contra hne
      let q : ℝ → ℝ := fun t => (u' t - u t * s' t / s t) ^ 2
      have hq_pos : 0 < q x := sq_pos_iff.mpr hne
      have hq_cont : ContinuousAt q x := by
        have hIoo_nhds : Set.Ioo (0 : ℝ) L ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
        have hcon : ContinuousOn q (Set.Ioo (0 : ℝ) L) := by
          refine (ContinuousOn.sub (hu'.mono Ioo_subset_Icc_self) ?_).pow 2
          refine ContinuousOn.div
            ((hu_cont.mono Ioo_subset_Icc_self).mul (Continuous.continuousOn (by fun_prop)))
            (Continuous.continuousOn (by fun_prop)) ?_
          intro t ht
          exact (hs_pos t ht).ne'
        exact hcon.continuousAt hIoo_nhds
      have hnhds : {t : ℝ | 0 < q t} ∩ Set.Ioo (0 : ℝ) L ∈ 𝓝 x :=
        Filter.inter_mem (hq_cont.eventually (Ioi_mem_nhds hq_pos)) (isOpen_Ioo.mem_nhds hx)
      rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ_pos, hδ_sub⟩
      set d := δ / 2
      have hd_eq : d = δ / 2 := rfl
      have hd_pos : 0 < d := half_pos hδ_pos
      have hIcc_sub : Set.Icc (x - d) (x + d) ⊆ Metric.ball x δ := by
        intro t ht
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2, hd_eq, hδ_pos]
      have hxd1 : 0 < x - d := (hδ_sub (hIcc_sub ⟨le_rfl, by linarith [hd_pos]⟩)).2.1
      have hxd2 : x + d < L := (hδ_sub (hIcc_sub ⟨by linarith [hd_pos], le_rfl⟩)).2.2
      have hxd_le : x - d < x + d := by linarith [hd_pos]
      have hint_d : IntervalIntegrable q volume (x - d) (x + d) :=
        hrem_int_on (x - d) (x + d) hxd1 hxd_le.le hxd2
      have hpos_int : 0 < ∫ t in (x - d)..(x + d), q t := by
        refine intervalIntegral.intervalIntegral_pos_of_pos_on hint_d ?_ hxd_le
        intro t ht
        exact (hδ_sub (hIcc_sub ⟨ht.1.le, ht.2.le⟩)).1
      set ε₀ := min (x - d) (L - (x + d))
      have hε₀_pos : 0 < ε₀ := lt_min hxd1 (sub_pos.mpr hxd2)
      have hle_zero : ∫ t in (x - d)..(x + d), q t ≤ 0 := by
        have htend_rhs : Tendsto (fun ε : ℝ =>
            (∫ t in ε..(L - ε), (u' t ^ 2 - k ^ 2 * u t ^ 2)) - (g (L - ε) - g ε))
            (𝓝[>] 0) (𝓝 0) := by
          simpa [hI_zero] using hI_lim.sub hg_diff_lim
        refine le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs ?_
        filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hL) hε₀_pos)] with ε hε
        have hε_half : ε < L / 2 := lt_of_lt_of_le hε.2 (min_le_left _ _)
        have hε_xd : ε < x - d := lt_of_lt_of_le hε.2 (min_le_of_right_le (min_le_left _ _))
        have hε_L : x + d < L - ε := by
          have := lt_of_lt_of_le hε.2 (min_le_of_right_le (min_le_right _ _))
          linarith
        have hε_le : ε ≤ L - ε := by linarith [hε_half]
        have hε_L' : L - ε < L := by linarith [hε.1]
        have hp := hpicone ε (L - ε) hε.1 hε_le hε_L'
        have h1 : IntervalIntegrable q volume ε (x - d) :=
          hrem_int_on ε (x - d) hε.1 hε_xd.le (by linarith [hxd2, hd_pos])
        have h2 : IntervalIntegrable q volume (x - d) (x + d) := hint_d
        have h3 : IntervalIntegrable q volume (x + d) (L - ε) :=
          hrem_int_on (x + d) (L - ε) (by linarith [hxd1, hd_pos]) hε_L.le hε_L'
        have h12 : (∫ t in ε..(x - d), q t) + ∫ t in (x - d)..(x + d), q t =
            ∫ t in ε..(x + d), q t :=
          intervalIntegral.integral_add_adjacent_intervals h1 h2
        have h123 : (∫ t in ε..(x + d), q t) + ∫ t in (x + d)..(L - ε), q t =
            ∫ t in ε..(L - ε), q t :=
          intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
        have hn1 : 0 ≤ ∫ t in ε..(x - d), q t :=
          intervalIntegral.integral_nonneg hε_xd.le (fun _ _ => sq_nonneg _)
        have hn3 : 0 ≤ ∫ t in (x + d)..(L - ε), q t :=
          intervalIntegral.integral_nonneg hε_L.le (fun _ _ => sq_nonneg _)
        linarith
      linarith
    let h : ℝ → ℝ := fun x => u x / s x
    have hh_diff : DifferentiableOn ℝ h (Set.Ioo (0 : ℝ) L) := by
      intro x hx
      have hsx : s x ≠ 0 := (hs_pos x hx).ne'
      exact ((hu x ⟨hx.1.le, hx.2.le⟩).differentiableAt.div
        (hasDerivAt_sin_mul k x).differentiableAt hsx).differentiableWithinAt
    have hh_deriv : Set.EqOn (deriv h) 0 (Set.Ioo (0 : ℝ) L) := by
      intro x hx
      have hsx : s x ≠ 0 := (hs_pos x hx).ne'
      have hd : HasDerivAt h ((u' x * s x - u x * s' x) / s x ^ 2) x :=
        (hu x ⟨hx.1.le, hx.2.le⟩).div (hasDerivAt_sin_mul k x) hsx
      have hnum0 : u' x * s x - u x * s' x = 0 := by
        have := hrem_zero x hx
        field_simp [hsx] at this ⊢
        linarith
      rw [hd.deriv, hnum0, zero_div, Pi.zero_apply]
    obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hh_diff hh_deriv
    refine ⟨c, fun x hx => ?_⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · simp [hu0]
    rcases eq_or_lt_of_le hx.2 with rfl | hxL
    · simp [huL, mul_div_cancel_right₀ _ hL.ne']
    · have hsx : s x ≠ 0 := (hs_pos x ⟨hx0, hxL⟩).ne'
      have hcx : u x / s x = c := hc x ⟨hx0, hxL⟩
      have hmul : u x = c * s x := (div_eq_iff hsx).mp hcx
      rw [hmul]
      simp only [s, k]
      congr 2
      ring
  · rintro ⟨c, hc⟩
    have hu_eq : ∫ x in (0 : ℝ)..L, u x ^ 2 = c ^ 2 * (L / 2) := by
      have hcon : Set.EqOn (fun x => u x ^ 2) (fun x => c ^ 2 * Real.sin (Real.pi * x / L) ^ 2)
          (Set.uIcc 0 L) := by
        intro x hx
        rw [Set.uIcc_of_le hL.le] at hx
        dsimp only
        rw [hc x hx]
        ring
      rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_const_mul,
        integral_sin_mul_sq hL]
    have hu'_eq_on : Set.EqOn u' (fun x => c * (Real.pi / L) * Real.cos (Real.pi * x / L))
        (Set.Ioo (0 : ℝ) L) := by
      intro x hx
      have harg : HasDerivAt (fun t => Real.pi * t / L) (Real.pi / L) x := by
        refine (((hasDerivAt_id x).const_mul Real.pi).div_const L).congr_deriv ?_
        simp
      have hd_sin : HasDerivAt (fun t => c * Real.sin (Real.pi * t / L))
          (c * (Real.pi / L) * Real.cos (Real.pi * x / L)) x :=
        (((Real.hasDerivAt_sin _).comp x harg).const_mul c).congr_deriv (by ring)
      have hev : u =ᶠ[𝓝 x] (fun t => c * Real.sin (Real.pi * t / L)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
        exact hc t ⟨ht.1.le, ht.2.le⟩
      exact (hu x ⟨hx.1.le, hx.2.le⟩).unique (hd_sin.congr_of_eventuallyEq hev)
    have hu'_eq : ∫ x in (0 : ℝ)..L, u' x ^ 2 = c ^ 2 * (Real.pi / L) ^ 2 * (L / 2) := by
      have hcon : Set.EqOn (fun x => u' x ^ 2)
          (fun x => (c * (Real.pi / L)) ^ 2 * Real.cos (Real.pi * x / L) ^ 2)
          (Set.Ioo (0 : ℝ) L) := by
        intro x hx
        dsimp only
        rw [hu'_eq_on hx]
        ring
      rw [intervalIntegral.integral_congr_Ioo_of_le hL.le hcon,
        intervalIntegral.integral_const_mul, integral_cos_mul_sq hL]
      ring
    rw [hu_eq, hu'_eq]
    ring

/-! ### Part 2: Global 1D Nash inequality on R -/

private lemma integral_cauchy_schwarz {f g : ℝ → ℝ}
    (hf2 : Integrable (fun x => f x ^ 2))
    (hg2 : Integrable (fun x => g x ^ 2))
    (hfg : Integrable (fun x => f x * g x)) :
    (∫ x, f x * g x) ^ 2 ≤ (∫ x, f x ^ 2) * (∫ x, g x ^ 2) := by
  set A := ∫ x, f x ^ 2
  set B := ∫ x, g x ^ 2
  set M := ∫ x, f x * g x
  have hB : 0 ≤ B := integral_nonneg (fun _ => sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * M + t ^ 2 * B := by
    intro t
    have hnn : 0 ≤ ∫ x, (f x - t * g x) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
    have h2 : Integrable (fun x => 2 * t * (f x * g x)) := hfg.const_mul (2 * t)
    have h3 : Integrable (fun x => t ^ 2 * g x ^ 2) := hg2.const_mul (t ^ 2)
    have heq : (fun x => (f x - t * g x) ^ 2) =
        (fun x => f x ^ 2 - 2 * t * (f x * g x) + t ^ 2 * g x ^ 2) := by
      ext x; ring
    have h12 : (∫ x, (f x ^ 2 - 2 * t * (f x * g x)) + t ^ 2 * g x ^ 2) =
        (∫ x, f x ^ 2 - 2 * t * (f x * g x)) + ∫ x, t ^ 2 * g x ^ 2 :=
      integral_add (hf2.sub h2) h3
    have hsub : (∫ x, f x ^ 2 - 2 * t * (f x * g x)) =
        (∫ x, f x ^ 2) - ∫ x, 2 * t * (f x * g x) :=
      integral_sub hf2 h2
    rw [heq, h12, hsub, integral_const_mul, integral_const_mul] at hnn
    exact hnn
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · have hM0 : M = 0 := by
      by_contra hMne
      have ht := hquad ((A + 1) / (2 * M))
      rw [← hB0, mul_zero, add_zero] at ht
      have hcancel : 2 * ((A + 1) / (2 * M)) * M = A + 1 := by
        field_simp [hMne]
      linarith
    rw [hM0, ← hB0]
    ring_nf
    exact le_rfl
  · have ht := hquad (M / B)
    have hcancel : 2 * (M / B) * M = 2 * (M ^ 2 / B) := by ring
    have hcancel2 : (M / B) ^ 2 * B = M ^ 2 / B := by field_simp [hBpos.ne']
    have hineq : 0 ≤ A - M ^ 2 / B := by linarith
    have := mul_le_mul_of_nonneg_right (sub_nonneg.mp hineq) hB
    rw [div_mul_cancel₀ _ hBpos.ne'] at this
    exact this

private lemma nash_1d {u u' : ℝ → ℝ}
    (hu : ∀ x : ℝ, HasDerivAt u (u' x) x)
    (hu' : Continuous u')
    (htop : Tendsto u Filter.atTop (𝓝 0))
    (hbot : Tendsto u Filter.atBot (𝓝 0))
    (hu_int : Integrable u)
    (hu2_int : Integrable (fun x => u x ^ 2))
    (hu'2_int : Integrable (fun x => u' x ^ 2)) :
    (∫ x : ℝ, u x ^ 2) ^ 3 ≤ (∫ x : ℝ, u' x ^ 2) * (∫ x : ℝ, |u x|) ^ 4 := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr (fun x => (hu x).continuousAt)
  have huu'_int : Integrable (fun x => u x * u' x) := by
    have hbd : ∀ x, ‖u x * u' x‖ ≤ (u x ^ 2 + u' x ^ 2) / 2 := by
      intro x
      rw [Real.norm_eq_abs]
      have : 2 * |u x * u' x| ≤ u x ^ 2 + u' x ^ 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|u x| - |u' x|), sq_abs (u x), sq_abs (u' x)]
      linarith
    exact ((hu2_int.add hu'2_int).div_const 2).mono'
      (hu_cont.mul hu').aestronglyMeasurable (ae_of_all _ hbd)
  have h2uu'_int : Integrable (fun x => 2 * u x * u' x) := by
    simpa [mul_assoc] using huu'_int.const_mul 2
  have habs_int : Integrable (fun x => |u x * u' x|) := huu'_int.abs
  have h2abs_int : Integrable (fun x => 2 * |u x * u' x|) := habs_int.const_mul 2
  have hsq_deriv : ∀ x : ℝ, HasDerivAt (fun t => u t ^ 2) (2 * u x * u' x) x := by
    intro x
    exact ((hu x).pow 2).congr_deriv (by simp)
  have hsq_top : Tendsto (fun x => u x ^ 2) Filter.atTop (𝓝 0) := by
    simpa using htop.pow 2
  have hsq_bot : Tendsto (fun x => u x ^ 2) Filter.atBot (𝓝 0) := by
    simpa using hbot.pow 2
  set M := ∫ x : ℝ, |u x * u' x|
  have hM_nonneg : 0 ≤ M := integral_nonneg (fun _ => abs_nonneg _)
  have hpoint : ∀ x : ℝ, u x ^ 2 ≤ M := by
    intro x
    have hIic : ∫ t in Set.Iic x, 2 * u t * u' t = u x ^ 2 := by
      rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hsq_deriv t)
        h2uu'_int.integrableOn hsq_bot, sub_zero]
    have hIoi : ∫ t in Set.Ioi x, 2 * u t * u' t = -u x ^ 2 := by
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hsq_deriv t)
        h2uu'_int.integrableOn hsq_top, zero_sub]
    have h1 : ∫ t in Set.Iic x, 2 * u t * u' t ≤ ∫ t in Set.Iic x, 2 * |u t * u' t| := by
      refine integral_mono h2uu'_int.integrableOn h2abs_int.integrableOn ?_
      intro t
      have := le_abs_self (u t * u' t)
      linarith
    have h2 : -(∫ t in Set.Ioi x, 2 * u t * u' t) ≤ ∫ t in Set.Ioi x, 2 * |u t * u' t| := by
      rw [← integral_neg]
      refine integral_mono h2uu'_int.neg.integrableOn h2abs_int.integrableOn ?_
      intro t
      have := neg_le_abs (u t * u' t)
      linarith
    have hunion : (∫ t in Set.Iic x, 2 * |u t * u' t|) +
        (∫ t in Set.Ioi x, 2 * |u t * u' t|) = 2 * M := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        h2abs_int.integrableOn h2abs_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ,
        integral_const_mul]
    linarith
  have hL2_L1 : ∫ x : ℝ, u x ^ 2 ≤ Real.sqrt M * ∫ x : ℝ, |u x| := by
    have hmono : ∫ x : ℝ, u x ^ 2 ≤ ∫ x : ℝ, Real.sqrt M * |u x| := by
      refine integral_mono hu2_int (hu_int.abs.const_mul (Real.sqrt M)) ?_
      intro x
      have hsqrt : |u x| ≤ Real.sqrt M := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq_abs]
        exact hpoint x
      calc u x ^ 2 = |u x| * |u x| := by rw [← sq, sq_abs]
        _ ≤ Real.sqrt M * |u x| := mul_le_mul_of_nonneg_right hsqrt (abs_nonneg _)
    rwa [integral_const_mul] at hmono
  have hL2_nonneg : 0 ≤ ∫ x : ℝ, u x ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  have hL1_nonneg : 0 ≤ ∫ x : ℝ, |u x| := integral_nonneg (fun _ => abs_nonneg _)
  have hsq1 : (∫ x : ℝ, u x ^ 2) ^ 2 ≤ M * (∫ x : ℝ, |u x|) ^ 2 := by
    have hs := mul_self_le_mul_self hL2_nonneg hL2_L1
    have hsqrt_sq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM_nonneg
    nlinarith
  have hcs : M ^ 2 ≤ (∫ x : ℝ, u x ^ 2) * (∫ x : ℝ, u' x ^ 2) := by
    have hf2 : Integrable (fun x => |u x| ^ 2) := by simpa [sq_abs] using hu2_int
    have hg2 : Integrable (fun x => |u' x| ^ 2) := by simpa [sq_abs] using hu'2_int
    have hfg : Integrable (fun x => |u x| * |u' x|) := by simpa [abs_mul] using habs_int
    have h := integral_cauchy_schwarz hf2 hg2 hfg
    simpa [M, abs_mul, sq_abs] using h
  have hpow4 : (∫ x : ℝ, u x ^ 2) ^ 4 ≤
      (∫ x : ℝ, u x ^ 2) * (∫ x : ℝ, u' x ^ 2) * (∫ x : ℝ, |u x|) ^ 4 := by
    have h1 := mul_self_le_mul_self (sq_nonneg _) hsq1
    have h2 : (M * (∫ x : ℝ, |u x|) ^ 2) ^ 2 = M ^ 2 * (∫ x : ℝ, |u x|) ^ 4 := by ring
    have h3 : M ^ 2 * (∫ x : ℝ, |u x|) ^ 4 ≤
        ((∫ x : ℝ, u x ^ 2) * (∫ x : ℝ, u' x ^ 2)) * (∫ x : ℝ, |u x|) ^ 4 :=
      mul_le_mul_of_nonneg_right hcs (pow_nonneg hL1_nonneg 4)
    linarith [show ((∫ x : ℝ, u x ^ 2) ^ 2) ^ 2 = (∫ x : ℝ, u x ^ 2) ^ 4 by ring]
  rcases eq_or_lt_of_le hL2_nonneg with h0 | hpos
  · rw [← h0]
    have hB_nn : 0 ≤ ∫ x : ℝ, u' x ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
    simpa using mul_nonneg hB_nn (pow_nonneg hL1_nonneg 4)
  · have h4' : (∫ x : ℝ, u x ^ 2) * (∫ x : ℝ, u x ^ 2) ^ 3 ≤
        (∫ x : ℝ, u x ^ 2) * ((∫ x : ℝ, u' x ^ 2) * (∫ x : ℝ, |u x|) ^ 4) := by
      linarith [show (∫ x : ℝ, u x ^ 2) ^ 4 =
        (∫ x : ℝ, u x ^ 2) * (∫ x : ℝ, u x ^ 2) ^ 3 by ring]
    exact le_of_mul_le_mul_left h4' hpos

/-! ### Part 3: Carlen-Loss 1D Nash extremal family -/

private lemma hasDerivAt_carlen_cos (c R x₀ x : ℝ) :
    HasDerivAt (fun y => c * (1 + Real.cos (Real.pi * (y - x₀) / R)))
      (-c * (Real.pi / R) * Real.sin (Real.pi * (x - x₀) / R)) x := by
  have h1 : HasDerivAt (fun y => Real.pi * (y - x₀) / R) (Real.pi / R) x := by
    refine (((hasDerivAt_id x).sub_const x₀).const_mul Real.pi |>.div_const R).congr_deriv ?_
    simp
  have h2 := (Real.hasDerivAt_cos (Real.pi * (x - x₀) / R)).comp x h1
  exact ((h2.const_add 1).const_mul c).congr_deriv (by ring)

private lemma hasDerivAt_carlen_sin (c R x₀ x : ℝ) :
    HasDerivAt (fun y => -c * (Real.pi / R) * Real.sin (Real.pi * (y - x₀) / R))
      (-c * (Real.pi / R) ^ 2 * Real.cos (Real.pi * (x - x₀) / R)) x := by
  have h1 : HasDerivAt (fun y => Real.pi * (y - x₀) / R) (Real.pi / R) x := by
    refine (((hasDerivAt_id x).sub_const x₀).const_mul Real.pi |>.div_const R).congr_deriv ?_
    simp
  have h2 := (Real.hasDerivAt_sin (Real.pi * (x - x₀) / R)).comp x h1
  exact (h2.const_mul (-c * (Real.pi / R))).congr_deriv (by ring)

private lemma carlen_loss_properties {c R x₀ : ℝ} (hc : 0 < c) (hR : 0 < R) :
    ∃ u' : ℝ → ℝ,
      (∀ x : ℝ, HasDerivAt (carlenLossExtremal c R x₀) (u' x) x) ∧
      Continuous u' ∧
      u' (x₀ - R) = 0 ∧
      u' (x₀ + R) = 0 ∧
      ¬ DifferentiableAt ℝ u' (x₀ + R) ∧
      (∀ x ∈ Set.Ioo (x₀ - R) (x₀ + R),
        HasDerivAt u' (-c * (Real.pi / R) ^ 2 * Real.cos (Real.pi * (x - x₀) / R)) x) ∧
      Integrable (carlenLossExtremal c R x₀) ∧
      Integrable (fun x : ℝ => carlenLossExtremal c R x₀ x ^ 2) ∧
      Integrable (fun x : ℝ => u' x ^ 2) ∧
      (∫ x : ℝ, carlenLossExtremal c R x₀ x ^ 2) ^ 3 =
        (27 / (16 * Real.pi ^ 2)) *
          (∫ x : ℝ, u' x ^ 2) * (∫ x : ℝ, |carlenLossExtremal c R x₀ x|) ^ 4 := by
  let f := carlenLossExtremal c R x₀
  let u' : ℝ → ℝ := fun x =>
    if |x - x₀| ≤ R then -c * (Real.pi / R) * Real.sin (Real.pi * (x - x₀) / R) else 0
  refine ⟨u', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- HasDerivAt f (u' x) x for all x
    intro x
    have hlt_or : |x - x₀| < R ∨ R < |x - x₀| ∨ x = x₀ - R ∨ x = x₀ + R := by
      rcases lt_trichotomy |x - x₀| R with h1 | h1 | h1
      · exact Or.inl h1
      · right; right
        rcases eq_or_eq_neg_of_abs_eq h1 with h2 | h2
        · right; linarith
        · left; linarith
      · exact Or.inr (Or.inl h1)
    rcases hlt_or with hlt | hgt | rfl | rfl
    · -- |x - x₀| < R
      have hu'_eq : u' x = -c * (Real.pi / R) * Real.sin (Real.pi * (x - x₀) / R) :=
        if_pos hlt.le
      rw [hu'_eq]
      have hev : f =ᶠ[𝓝 x] (fun y => c * (1 + Real.cos (Real.pi * (y - x₀) / R))) := by
        have hopen : {y : ℝ | |y - x₀| < R} ∈ 𝓝 x :=
          (isOpen_lt (continuous_abs.comp (continuous_sub_right x₀)) continuous_const).mem_nhds hlt
        filter_upwards [hopen] with y hy
        exact if_pos hy.le
      exact (hasDerivAt_carlen_cos c R x₀ x).congr_of_eventuallyEq hev
    · -- R < |x - x₀|
      have hu'_eq : u' x = 0 := if_neg hgt.not_ge
      rw [hu'_eq]
      have hev : f =ᶠ[𝓝 x] (fun _ => 0) := by
        have hopen : {y : ℝ | R < |y - x₀|} ∈ 𝓝 x :=
          (isOpen_lt continuous_const (continuous_abs.comp (continuous_sub_right x₀))).mem_nhds hgt
        filter_upwards [hopen] with y hy
        exact if_neg hy.not_ge
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    · -- x = x₀ - R
      have hu'_eq : u' (x₀ - R) = 0 := by
        simp only [u', sub_sub_cancel_left, abs_neg, abs_of_pos hR, le_refl, ↓reduceIte]
        have : Real.pi * (-R) / R = -Real.pi := by field_simp [hR.ne']
        rw [this, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero]
      rw [hu'_eq]
      have hf_at : f (x₀ - R) = 0 := by
        simp only [f, carlenLossExtremal, sub_sub_cancel_left, abs_neg, abs_of_pos hR, le_refl,
          ↓reduceIte]
        have : Real.pi * (-R) / R = -Real.pi := by field_simp [hR.ne']
        rw [this, Real.cos_neg, Real.cos_pi]
        ring
      have hleft : HasDerivWithinAt f 0 (Set.Iic (x₀ - R)) (x₀ - R) := by
        refine (hasDerivWithinAt_const (x₀ - R) (Set.Iic (x₀ - R)) (0 : ℝ)).congr ?_ hf_at
        intro y hy
        rcases eq_or_lt_of_le (show y ≤ x₀ - R from hy) with rfl | hylt
        · exact hf_at
        · have hygt : R < |y - x₀| := by
            rw [abs_of_neg (by linarith)]
            linarith
          exact if_neg hygt.not_ge
      have hright : HasDerivWithinAt f 0 (Set.Ici (x₀ - R)) (x₀ - R) := by
        have hcos : HasDerivWithinAt (fun y => c * (1 + Real.cos (Real.pi * (y - x₀) / R)))
            0 (Set.Ici (x₀ - R)) (x₀ - R) := by
          have hd := (hasDerivAt_carlen_cos c R x₀ (x₀ - R)).hasDerivWithinAt (s := Set.Ici (x₀ - R))
          have hval : -c * (Real.pi / R) * Real.sin (Real.pi * ((x₀ - R) - x₀) / R) = 0 := by
            have : Real.pi * ((x₀ - R) - x₀) / R = -Real.pi := by field_simp [hR.ne']; ring
            rw [this, Real.sin_neg, Real.sin_pi]
            ring
          rwa [hval] at hd
        refine hcos.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Ici.mpr le_rfl)
        have hmem : Set.Iio (x₀ + R) ∈ 𝓝 (x₀ - R) := isOpen_Iio.mem_nhds (Set.mem_Iio.mpr (by linarith))
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with y hy1 hy2
        have hy_abs : |y - x₀| ≤ R :=
          abs_le.mpr ⟨by linarith [Set.mem_Ici.mp hy2], by linarith [Set.mem_Iio.mp hy1]⟩
        exact if_pos hy_abs
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := x₀ - R)]
      exact hleft.union hright
    · -- x = x₀ + R
      have hu'_eq : u' (x₀ + R) = 0 := by
        simp only [u', add_sub_cancel_left, abs_of_pos hR, le_refl, ↓reduceIte]
        have : Real.pi * R / R = Real.pi := by field_simp [hR.ne']
        rw [this, Real.sin_pi, mul_zero]
      rw [hu'_eq]
      have hf_at : f (x₀ + R) = 0 := by
        simp only [f, carlenLossExtremal, add_sub_cancel_left, abs_of_pos hR, le_refl, ↓reduceIte]
        have : Real.pi * R / R = Real.pi := by field_simp [hR.ne']
        rw [this, Real.cos_pi]
        ring
      have hleft : HasDerivWithinAt f 0 (Set.Iic (x₀ + R)) (x₀ + R) := by
        have hcos : HasDerivWithinAt (fun y => c * (1 + Real.cos (Real.pi * (y - x₀) / R)))
            0 (Set.Iic (x₀ + R)) (x₀ + R) := by
          have hd := (hasDerivAt_carlen_cos c R x₀ (x₀ + R)).hasDerivWithinAt (s := Set.Iic (x₀ + R))
          have hval : -c * (Real.pi / R) * Real.sin (Real.pi * ((x₀ + R) - x₀) / R) = 0 := by
            have : Real.pi * ((x₀ + R) - x₀) / R = Real.pi := by field_simp [hR.ne']; ring
            rw [this, Real.sin_pi, mul_zero]
          rwa [hval] at hd
        refine hcos.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Iic.mpr le_rfl)
        have hmem : Set.Ioi (x₀ - R) ∈ 𝓝 (x₀ + R) := isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith))
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with y hy1 hy2
        have hy_abs : |y - x₀| ≤ R :=
          abs_le.mpr ⟨by linarith [Set.mem_Ioi.mp hy1], by linarith [Set.mem_Iic.mp hy2]⟩
        exact if_pos hy_abs
      have hright : HasDerivWithinAt f 0 (Set.Ici (x₀ + R)) (x₀ + R) := by
        refine (hasDerivWithinAt_const (x₀ + R) (Set.Ici (x₀ + R)) (0 : ℝ)).congr ?_ hf_at
        intro y hy
        rcases eq_or_lt_of_le (show x₀ + R ≤ y from hy) with rfl | hylt
        · exact hf_at
        · have hygt : R < |y - x₀| := by
            rw [abs_of_pos (by linarith)]
            linarith
          exact if_neg hygt.not_ge
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := x₀ + R)]
      exact hleft.union hright
  · -- Continuous u'
    have hcont1 : ContinuousOn u' (Set.Icc (x₀ - R) (x₀ + R)) := by
      have h_eq : Set.EqOn u' (fun x => -c * (Real.pi / R) * Real.sin (Real.pi * (x - x₀) / R))
          (Set.Icc (x₀ - R) (x₀ + R)) := fun x hx => if_pos (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      exact (Continuous.continuousOn (by fun_prop)).congr h_eq
    have hcont2 : ContinuousOn u' (Set.Iic (x₀ - R)) := by
      have h_eq : Set.EqOn u' 0 (Set.Iic (x₀ - R)) := by
        intro x hx
        rcases eq_or_lt_of_le (show x ≤ x₀ - R from hx) with rfl | hlt
        · simp only [u', sub_sub_cancel_left, abs_neg, abs_of_pos hR, le_refl, ↓reduceIte]
          have : Real.pi * (-R) / R = -Real.pi := by field_simp [hR.ne']
          rw [this, Real.sin_neg, Real.sin_pi]
          simp
        · exact if_neg (by rw [abs_of_neg (by linarith)]; linarith)
      exact continuousOn_const.congr h_eq
    have hcont3 : ContinuousOn u' (Set.Ici (x₀ + R)) := by
      have h_eq : Set.EqOn u' 0 (Set.Ici (x₀ + R)) := by
        intro x hx
        rcases eq_or_lt_of_le (show x₀ + R ≤ x from hx) with rfl | hlt
        · simp only [u', add_sub_cancel_left, abs_of_pos hR, le_refl, ↓reduceIte]
          have : Real.pi * R / R = Real.pi := by field_simp [hR.ne']
          rw [this, Real.sin_pi, mul_zero, Pi.zero_apply]
        · exact if_neg (by rw [abs_of_pos (by linarith)]; linarith)
      exact continuousOn_const.congr h_eq
    have h12 : ContinuousOn u' (Set.Iic (x₀ - R) ∪ Set.Icc (x₀ - R) (x₀ + R)) :=
      hcont2.union_of_isClosed hcont1 isClosed_Iic isClosed_Icc
    have hunion12 : Set.Iic (x₀ - R) ∪ Set.Icc (x₀ - R) (x₀ + R) = Set.Iic (x₀ + R) := by
      ext x
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro (h | ⟨_, h⟩) <;> linarith
      · intro h
        rcases le_or_gt x (x₀ - R) with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨h1.le, h⟩
    rw [hunion12] at h12
    have h123 : ContinuousOn u' (Set.Iic (x₀ + R) ∪ Set.Ici (x₀ + R)) :=
      h12.union_of_isClosed hcont3 isClosed_Iic isClosed_Ici
    rw [Set.Iic_union_Ici] at h123
    exact continuousOn_univ.mp h123
  · -- u' (x₀ - R) = 0
    simp only [u', sub_sub_cancel_left, abs_neg, abs_of_pos hR, le_refl, ↓reduceIte]
    have : Real.pi * (-R) / R = -Real.pi := by field_simp [hR.ne']
    rw [this, Real.sin_neg, Real.sin_pi]
    ring
  · -- u' (x₀ + R) = 0
    simp only [u', add_sub_cancel_left, abs_of_pos hR, le_refl, ↓reduceIte]
    have : Real.pi * R / R = Real.pi := by field_simp [hR.ne']
    rw [this, Real.sin_pi, mul_zero]
  · -- ¬ DifferentiableAt ℝ u' (x₀ + R)
    intro hdiff
    have hd := hdiff.hasDerivAt
    set d := deriv u' (x₀ + R)
    have hu'_R : u' (x₀ + R) = 0 := by
      simp only [u', add_sub_cancel_left, abs_of_pos hR, le_refl, ↓reduceIte]
      have : Real.pi * R / R = Real.pi := by field_simp [hR.ne']
      rw [this, Real.sin_pi, mul_zero]
    have hright : HasDerivWithinAt u' 0 (Set.Ici (x₀ + R)) (x₀ + R) := by
      refine (hasDerivWithinAt_const (x₀ + R) (Set.Ici (x₀ + R)) (0 : ℝ)).congr ?_ hu'_R
      intro y hy
      rcases eq_or_lt_of_le (show x₀ + R ≤ y from hy) with rfl | hlt
      · exact hu'_R
      · exact if_neg (by rw [abs_of_pos (by linarith)]; linarith)
    have hd_right : d = 0 :=
      (uniqueDiffWithinAt_Ici (x₀ + R)).eq_deriv _ hd.hasDerivWithinAt hright
    have hleft : HasDerivWithinAt u' (c * (Real.pi / R) ^ 2) (Set.Iic (x₀ + R)) (x₀ + R) := by
      have hsin := (hasDerivAt_carlen_sin c R x₀ (x₀ + R)).hasDerivWithinAt (s := Set.Iic (x₀ + R))
      have hval : -c * (Real.pi / R) ^ 2 * Real.cos (Real.pi * ((x₀ + R) - x₀) / R) =
          c * (Real.pi / R) ^ 2 := by
        have : Real.pi * ((x₀ + R) - x₀) / R = Real.pi := by field_simp [hR.ne']; ring
        rw [this, Real.cos_pi]
        ring
      rw [hval] at hsin
      refine hsin.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Iic.mpr le_rfl)
      have hmem : Set.Ioi (x₀ - R) ∈ 𝓝 (x₀ + R) := isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith))
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with y hy1 hy2
      exact if_pos (abs_le.mpr ⟨by linarith [Set.mem_Ioi.mp hy1], by linarith [Set.mem_Iic.mp hy2]⟩)
    have hd_left : d = c * (Real.pi / R) ^ 2 :=
      (uniqueDiffWithinAt_Iic (x₀ + R)).eq_deriv _ hd.hasDerivWithinAt hleft
    have hzero : c * (Real.pi / R) ^ 2 = 0 := hd_left.symm.trans hd_right
    have hpos : 0 < c * (Real.pi / R) ^ 2 := by positivity
    linarith
  · -- ∀ x ∈ Set.Ioo (x₀ - R) (x₀ + R), HasDerivAt u' ... x
    intro x hx
    have hev : u' =ᶠ[𝓝 x] (fun y => -c * (Real.pi / R) * Real.sin (Real.pi * (y - x₀) / R)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact if_pos (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    exact (hasDerivAt_carlen_sin c R x₀ x).congr_of_eventuallyEq hev
  · -- Integrable f
    have hf_cont : ContinuousOn f (Set.Icc (x₀ - R) (x₀ + R)) := by
      have h_eq : Set.EqOn f (fun x => c * (1 + Real.cos (Real.pi * (x - x₀) / R)))
          (Set.Icc (x₀ - R) (x₀ + R)) :=
        fun x hx => if_pos (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      exact (Continuous.continuousOn (by fun_prop)).congr h_eq
    have hind : f = (Set.Icc (x₀ - R) (x₀ + R)).indicator f := by
      ext x
      by_cases hx : x ∈ Set.Icc (x₀ - R) (x₀ + R)
      · simp [hx]
      · have habs : ¬ |x - x₀| ≤ R := fun h => hx (abs_le.mp h |>.imp (fun h1 => by linarith) (fun h2 => by linarith))
        simp [hx, f, carlenLossExtremal, habs]
    change Integrable f
    rw [hind, integrable_indicator_iff measurableSet_Icc]
    exact hf_cont.integrableOn_Icc
  · -- Integrable (fun x => f x ^ 2)
    have hf_cont : ContinuousOn (fun x => f x ^ 2) (Set.Icc (x₀ - R) (x₀ + R)) := by
      have h_eq : Set.EqOn (fun x => f x ^ 2)
          (fun x => (c * (1 + Real.cos (Real.pi * (x - x₀) / R))) ^ 2)
          (Set.Icc (x₀ - R) (x₀ + R)) := by
        intro x hx
        dsimp only [f, carlenLossExtremal]
        rw [if_pos (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
      exact (Continuous.continuousOn (by fun_prop)).congr h_eq
    have hind : (fun x => f x ^ 2) = (Set.Icc (x₀ - R) (x₀ + R)).indicator (fun x => f x ^ 2) := by
      ext x
      by_cases hx : x ∈ Set.Icc (x₀ - R) (x₀ + R)
      · simp [hx]
      · have habs : ¬ |x - x₀| ≤ R := fun h => hx (abs_le.mp h |>.imp (fun h1 => by linarith) (fun h2 => by linarith))
        simp [hx, f, carlenLossExtremal, habs]
    change Integrable (fun x => f x ^ 2)
    rw [hind, integrable_indicator_iff measurableSet_Icc]
    exact hf_cont.integrableOn_Icc
  · -- Integrable (fun x => u' x ^ 2)
    have hu'_cont : ContinuousOn (fun x => u' x ^ 2) (Set.Icc (x₀ - R) (x₀ + R)) := by
      have h_eq : Set.EqOn (fun x => u' x ^ 2)
          (fun x => (-c * (Real.pi / R) * Real.sin (Real.pi * (x - x₀) / R)) ^ 2)
          (Set.Icc (x₀ - R) (x₀ + R)) := by
        intro x hx
        dsimp only [u']
        rw [if_pos (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
      exact (Continuous.continuousOn (by fun_prop)).congr h_eq
    have hind : (fun x => u' x ^ 2) = (Set.Icc (x₀ - R) (x₀ + R)).indicator (fun x => u' x ^ 2) := by
      ext x
      by_cases hx : x ∈ Set.Icc (x₀ - R) (x₀ + R)
      · simp [hx]
      · have habs : ¬ |x - x₀| ≤ R := fun h => hx (abs_le.mp h |>.imp (fun h1 => by linarith) (fun h2 => by linarith))
        simp [hx, u', habs]
    rw [hind, integrable_indicator_iff measurableSet_Icc]
    exact hu'_cont.integrableOn_Icc
  · -- Exact equality (∫ f^2)^3 = (27/(16 π^2)) * (∫ u'^2) * (∫ |f|)^4
    have hle : x₀ - R ≤ x₀ + R := by linarith
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hR0 : R ≠ 0 := hR.ne'
    have hf_nonneg : ∀ x, 0 ≤ f x := by
      intro x
      dsimp only [f, carlenLossExtremal]
      split_ifs
      · have hcos : -1 ≤ Real.cos (Real.pi * (x - x₀) / R) := Real.neg_one_le_cos _
        nlinarith
      · exact le_rfl
    have hL1 : ∫ x : ℝ, |f x| = 2 * c * R := by
      have habs_eq : (fun x => |f x|) = f := by ext x; exact abs_of_nonneg (hf_nonneg x)
      rw [habs_eq]
      have hcompl : ∀ x, x ∉ Set.Icc (x₀ - R) (x₀ + R) → f x = 0 := by
        intro x hx
        have habs : ¬ |x - x₀| ≤ R := fun h => hx (abs_le.mp h |>.imp (fun h1 => by linarith) (fun h2 => by linarith))
        exact if_neg habs
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hle]
      have hcon : Set.EqOn f (fun x => c * (1 + Real.cos (Real.pi * (x - x₀) / R)))
          (Set.uIcc (x₀ - R) (x₀ + R)) := by
        intro x hx
        rw [Set.uIcc_of_le hle] at hx
        exact if_pos (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      rw [intervalIntegral.integral_congr hcon]
      let H₁ : ℝ → ℝ := fun x => c * (x + (R / Real.pi) * Real.sin (Real.pi * (x - x₀) / R))
      have hH₁ : ∀ x ∈ Set.uIcc (x₀ - R) (x₀ + R),
          HasDerivAt H₁ (c * (1 + Real.cos (Real.pi * (x - x₀) / R))) x := by
        intro x _
        have harg : HasDerivAt (fun y => Real.pi * (y - x₀) / R) (Real.pi / R) x := by
          refine (((hasDerivAt_id x).sub_const x₀).const_mul Real.pi |>.div_const R).congr_deriv ?_
          simp
        have hs := (Real.hasDerivAt_sin (Real.pi * (x - x₀) / R)).comp x harg
        have hadd := (hasDerivAt_id x).add (hs.const_mul (R / Real.pi))
        refine (hadd.const_mul c).congr_deriv ?_
        field_simp [hpi, hR0]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH₁]
      · have hp1 : Real.pi * ((x₀ + R) - x₀) / R = Real.pi := by field_simp [hR0]; ring
        have hm1 : Real.pi * ((x₀ - R) - x₀) / R = -Real.pi := by field_simp [hR0]; ring
        simp only [H₁, hp1, hm1, Real.sin_pi, Real.sin_neg, mul_zero, add_zero]
        ring
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hL2 : ∫ x : ℝ, f x ^ 2 = 3 * c ^ 2 * R := by
      have hcompl : ∀ x, x ∉ Set.Icc (x₀ - R) (x₀ + R) → f x ^ 2 = 0 := by
        intro x hx
        have habs : ¬ |x - x₀| ≤ R := fun h => hx (abs_le.mp h |>.imp (fun h1 => by linarith) (fun h2 => by linarith))
        simp [f, carlenLossExtremal, habs]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hle]
      have hcon : Set.EqOn (fun x => f x ^ 2)
          (fun x => (c * (1 + Real.cos (Real.pi * (x - x₀) / R))) ^ 2)
          (Set.uIcc (x₀ - R) (x₀ + R)) := by
        intro x hx
        rw [Set.uIcc_of_le hle] at hx
        dsimp only [f, carlenLossExtremal]
        rw [if_pos (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
      rw [intervalIntegral.integral_congr hcon]
      let H₂ : ℝ → ℝ := fun x => c ^ 2 * (3 / 2 * x +
        2 * (R / Real.pi) * Real.sin (Real.pi * (x - x₀) / R) +
        (R / (4 * Real.pi)) * Real.sin (2 * Real.pi * (x - x₀) / R))
      have hH₂ : ∀ x ∈ Set.uIcc (x₀ - R) (x₀ + R),
          HasDerivAt H₂ ((c * (1 + Real.cos (Real.pi * (x - x₀) / R))) ^ 2) x := by
        intro x _
        have ha1 : HasDerivAt (fun y => Real.pi * (y - x₀) / R) (Real.pi / R) x := by
          refine (((hasDerivAt_id x).sub_const x₀).const_mul Real.pi |>.div_const R).congr_deriv ?_
          simp
        have ha2 : HasDerivAt (fun y => 2 * Real.pi * (y - x₀) / R) (2 * Real.pi / R) x := by
          refine (((hasDerivAt_id x).sub_const x₀).const_mul (2 * Real.pi) |>.div_const R).congr_deriv ?_
          simp
        have hd1 : HasDerivAt (fun y : ℝ => 3 / 2 * y) (3 / 2) x := by
          simpa using (hasDerivAt_id x).const_mul (3 / 2 : ℝ)
        have hd2 := ((Real.hasDerivAt_sin _).comp x ha1).const_mul (2 * (R / Real.pi))
        have hd3 := ((Real.hasDerivAt_sin _).comp x ha2).const_mul (R / (4 * Real.pi))
        refine (((hd1.add hd2).add hd3).const_mul (c ^ 2)).congr_deriv ?_
        have hcos2 : Real.cos (2 * Real.pi * (x - x₀) / R) =
            2 * Real.cos (Real.pi * (x - x₀) / R) ^ 2 - 1 := by
          have h2 : 2 * Real.pi * (x - x₀) / R = 2 * (Real.pi * (x - x₀) / R) := by ring
          rw [h2, Real.cos_two_mul]
        rw [hcos2]
        field_simp [hpi, hR0]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH₂]
      · have hp1 : Real.pi * ((x₀ + R) - x₀) / R = Real.pi := by field_simp [hR0]; ring
        have hm1 : Real.pi * ((x₀ - R) - x₀) / R = -Real.pi := by field_simp [hR0]; ring
        have hp2 : 2 * Real.pi * ((x₀ + R) - x₀) / R = 2 * Real.pi := by field_simp [hR0]; ring
        have hm2 : 2 * Real.pi * ((x₀ - R) - x₀) / R = -(2 * Real.pi) := by field_simp [hR0]; ring
        simp only [H₂, hp1, hm1, hp2, hm2, Real.sin_pi, Real.sin_neg, Real.sin_two_pi, mul_zero,
          add_zero]
        ring
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hH1 : ∫ x : ℝ, u' x ^ 2 = c ^ 2 * Real.pi ^ 2 / R := by
      have hcompl : ∀ x, x ∉ Set.Icc (x₀ - R) (x₀ + R) → u' x ^ 2 = 0 := by
        intro x hx
        have habs : ¬ |x - x₀| ≤ R := fun h => hx (abs_le.mp h |>.imp (fun h1 => by linarith) (fun h2 => by linarith))
        simp [u', habs]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hle]
      have hcon : Set.EqOn (fun x => u' x ^ 2)
          (fun x => (-c * (Real.pi / R) * Real.sin (Real.pi * (x - x₀) / R)) ^ 2)
          (Set.uIcc (x₀ - R) (x₀ + R)) := by
        intro x hx
        rw [Set.uIcc_of_le hle] at hx
        dsimp only [u']
        rw [if_pos (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
      rw [intervalIntegral.integral_congr hcon]
      let H₃ : ℝ → ℝ := fun x => (c * (Real.pi / R)) ^ 2 *
        (x / 2 - (R / (4 * Real.pi)) * Real.sin (2 * Real.pi * (x - x₀) / R))
      have hH₃ : ∀ x ∈ Set.uIcc (x₀ - R) (x₀ + R),
          HasDerivAt H₃ ((-c * (Real.pi / R) * Real.sin (Real.pi * (x - x₀) / R)) ^ 2) x := by
        intro x _
        have ha2 : HasDerivAt (fun y => 2 * Real.pi * (y - x₀) / R) (2 * Real.pi / R) x := by
          refine (((hasDerivAt_id x).sub_const x₀).const_mul (2 * Real.pi) |>.div_const R).congr_deriv ?_
          simp
        have hd1 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
          simpa using (hasDerivAt_id x).div_const 2
        have hd2 := ((Real.hasDerivAt_sin _).comp x ha2).const_mul (R / (4 * Real.pi))
        refine ((hd1.sub hd2).const_mul ((c * (Real.pi / R)) ^ 2)).congr_deriv ?_
        have hcos2 : Real.cos (2 * Real.pi * (x - x₀) / R) =
            1 - 2 * Real.sin (Real.pi * (x - x₀) / R) ^ 2 := by
          have h2 : 2 * Real.pi * (x - x₀) / R = 2 * (Real.pi * (x - x₀) / R) := by ring
          rw [h2, Real.cos_two_mul]
          linarith [Real.sin_sq_add_cos_sq (Real.pi * (x - x₀) / R)]
        rw [hcos2]
        field_simp [hpi, hR0]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH₃]
      · have hp2 : 2 * Real.pi * ((x₀ + R) - x₀) / R = 2 * Real.pi := by field_simp [hR0]; ring
        have hm2 : 2 * Real.pi * ((x₀ - R) - x₀) / R = -(2 * Real.pi) := by field_simp [hR0]; ring
        simp only [H₃, hp2, hm2, Real.sin_neg, Real.sin_two_pi, neg_zero, mul_zero, sub_zero]
        field_simp [hR0]
        ring
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [hL2, hH1, hL1]
    field_simp [hpi, hR0]
    ring

end OMA.P_mo_307009

theorem OMA.solution : type_of% @OMA.S_mo_307009.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L u u' hL hu hu' hu0 huL
    exact OMA.P_mo_307009.poincare_dirichlet hL hu hu' hu0 huL
  · intro u u' hu hu' htop hbot hu_int hu2_int hu'2_int
    exact OMA.P_mo_307009.nash_1d hu hu' htop hbot hu_int hu2_int hu'2_int
  · intro c R x₀ hc hR
    exact OMA.P_mo_307009.carlen_loss_properties hc hR
