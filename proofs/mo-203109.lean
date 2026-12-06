import OMAStatements.S_mo_203109

open OMA.S_mo_203109

open MeasureTheory Set

namespace OMA.P_mo_203109

abbrev E := Fin 1 → ℝ

def U0 : Set E := {1, -1}

lemma norm_le_one_of_mem {v : E} (hv : v ∈ U0) : ‖v‖ ≤ 1 := by
  rcases hv with rfl | rfl <;> simp

lemma ne_zero_of_mem {v : E} (hv : v ∈ U0) : v ≠ 0 := by
  rcases hv with rfl | rfl <;> simp

def ff : E → E → E := fun _ v => v

noncomputable def cc : E → E → ℝ := fun x _ => min ‖x‖ 1

lemma adm_iff (u x : ℝ → E) : Admissible 1 1 1 0 0 U0 ff u x ↔
    (Measurable u ∧ (∀ t ∈ Icc (0:ℝ) 1, u t ∈ U0) ∧ IntervalIntegrable u volume 0 1 ∧
      (∀ t ∈ Icc (0:ℝ) 1, x t = ∫ s in (0:ℝ)..t, u s) ∧ x 1 = 0) := by
  simp only [Admissible, ff, zero_add]

lemma ii {u : ℝ → E} (hu : Measurable u) (hU : ∀ t ∈ Icc (0:ℝ) 1, u t ∈ U0) :
    IntervalIntegrable u volume 0 1 := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun' hu.aestronglyMeasurable ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine Filter.Eventually.of_forall (fun t ht => ?_)
  rw [uIoc_of_le zero_le_one] at ht
  exact norm_le_one_of_mem (hU t ⟨ht.1.le, ht.2⟩)

noncomputable def F (u : ℝ → E) (t : ℝ) : E := ∫ s in (0:ℝ)..t, u s

noncomputable def C (u : ℝ → E) : ℝ := ∫ t in (0:ℝ)..1, min ‖F u t‖ 1

lemma F_cont {u : ℝ → E} (hi : IntervalIntegrable u volume 0 1) :
    ContinuousOn (F u) (Icc 0 1) := by
  have := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rwa [uIcc_of_le zero_le_one] at this

lemma G_cont {u : ℝ → E} (hi : IntervalIntegrable u volume 0 1) :
    ContinuousOn (fun t => min ‖F u t‖ 1) (Icc 0 1) :=
  (continuous_norm.min continuous_const).comp_continuousOn (F_cont hi)

lemma F_norm {u : ℝ → E} (hU : ∀ t ∈ Icc (0:ℝ) 1, u t ∈ U0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖F u t‖ ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 1) (f := u)
    (fun s hs => by
      rw [uIoc_of_le ht.1] at hs
      exact norm_le_one_of_mem (hU s ⟨hs.1.le, hs.2.trans ht.2⟩))
  simp only [F]
  calc _ ≤ 1 * |t - 0| := h
    _ ≤ 1 := by rw [sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]

lemma cost_eq {u x : ℝ → E} (h : Admissible 1 1 1 0 0 U0 ff u x) :
    cost 1 1 1 cc u x = C u := by
  rw [adm_iff] at h
  unfold cost C cc
  refine intervalIntegral.integral_congr (fun t ht => ?_)
  rw [uIcc_of_le zero_le_one] at ht
  simp only [h.2.2.2.1 t ht, F]

lemma C_pos {u : ℝ → E} (hu : Measurable u) (hU : ∀ t ∈ Icc (0:ℝ) 1, u t ∈ U0) : 0 < C u := by
  have hi := ii hu hU
  by_cases hex : ∃ t ∈ Icc (0:ℝ) 1, F u t ≠ 0
  · obtain ⟨t, ht, hne⟩ := hex
    refine intervalIntegral.integral_pos zero_lt_one (G_cont hi) (fun s _ => by positivity)
      ⟨t, ht, ?_⟩
    exact lt_min (norm_pos_iff.mpr hne) zero_lt_one
  · push Not at hex
    exfalso
    have hd := hi.ae_hasDerivAt_integral
    have hnull : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ Ioo (0:ℝ) 1 := by
      filter_upwards [hd] with s hs hmem
      have hs' := hs (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hmem) 0
        left_mem_uIcc
      have h0 : HasDerivAt (F u) 0 s := by
        refine (hasDerivAt_const s (0:E)).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with r hr
        exact hex r (Ioo_subset_Icc_self hr)
      exact ne_zero_of_mem (hU s (Ioo_subset_Icc_self hmem)) (hs'.unique h0)
    have := measure_eq_zero_iff_ae_notMem.mpr hnull
    simp at this

noncomputable def D (u : ℝ → E) (t : ℝ) : E := if t ≤ 1/2 then u (2*t) else u (2*t - 1)

lemma D_meas {u : ℝ → E} (hu : Measurable u) : Measurable (D u) := by
  unfold D
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    (hu.comp (measurable_id.const_mul 2)) (hu.comp ((measurable_id.const_mul 2).sub_const 1))

lemma D_mem {u : ℝ → E} (hU : ∀ t ∈ Icc (0:ℝ) 1, u t ∈ U0) :
    ∀ t ∈ Icc (0:ℝ) 1, D u t ∈ U0 := by
  intro t ht
  unfold D
  split_ifs with h
  · exact hU _ ⟨by linarith [ht.1], by linarith⟩
  · push Not at h
    exact hU _ ⟨by linarith, by linarith [ht.2]⟩

lemma F_D_le {u : ℝ → E} {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1/2) :
    F (D u) t = (2:ℝ)⁻¹ • F u (2*t) := by
  unfold F
  rw [intervalIntegral.integral_congr (g := fun s => u (2*s)) (fun s hs => ?_)]
  · rw [intervalIntegral.integral_comp_mul_left (f := u) two_ne_zero, mul_zero]
  · rw [uIcc_of_le ht0] at hs
    simp only [D, if_pos (hs.2.trans ht)]

lemma F_D_gt {u : ℝ → E} (hm : Measurable u) (hU : ∀ t ∈ Icc (0:ℝ) 1, u t ∈ U0)
    (h1 : F u 1 = 0) {t : ℝ} (ht : 1/2 < t) (ht1 : t ≤ 1) :
    F (D u) t = (2:ℝ)⁻¹ • F u (2*t - 1) := by
  have hi := ii (D_meas hm) (D_mem hU)
  have hA : IntervalIntegrable (D u) volume 0 (1/2) := hi.mono_set (by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (by norm_num))
  have hB : IntervalIntegrable (D u) volume (1/2) t := hi.mono_set (by
    rw [uIcc_of_le ht.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by norm_num) ht1)
  have h1' := F_D_le (u := u) (t := 1/2) (by norm_num) le_rfl
  unfold F at h1' h1 ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals hA hB, h1']
  rw [intervalIntegral.integral_congr_ae (a := 1/2) (b := t) (g := fun s => u (2*s - 1)) ?_]
  · rw [intervalIntegral.integral_comp_mul_sub (a := 1/2) (b := t) (f := u) two_ne_zero]
    have e1 : (2:ℝ) * (1/2) = 1 := by norm_num
    rw [e1, sub_self, h1, smul_zero, zero_add]
  · refine Filter.Eventually.of_forall (fun s hs => ?_)
    rw [uIoc_of_le ht.le] at hs
    simp only [D, if_neg (not_le.mpr hs.1)]

lemma C_D {u : ℝ → E} (hm : Measurable u) (hU : ∀ t ∈ Icc (0:ℝ) 1, u t ∈ U0)
    (h1 : F u 1 = 0) : C (D u) = C u / 2 := by
  have hi := ii (D_meas hm) (D_mem hU)
  have hG := (G_cont hi).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hA := hG.mono_set (by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (by norm_num))
  have hB := hG.mono_set (by
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by norm_num) le_rfl)
  have hg : ∫ s in (0:ℝ)..1, min ‖(2:ℝ)⁻¹ • F u s‖ 1 = 2⁻¹ * C u := by
    unfold C
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [uIcc_of_le zero_le_one] at hs
    have hb := F_norm hU hs
    have hn : ‖(2:ℝ)⁻¹ • F u s‖ = 2⁻¹ * ‖F u s‖ := by rw [norm_smul]; norm_num
    rw [hn, min_eq_left hb, min_eq_left (by linarith)]
  have split : C (D u) = (∫ t in (0:ℝ)..1/2, min ‖F (D u) t‖ 1) +
      ∫ t in (1/2:ℝ)..1, min ‖F (D u) t‖ 1 := by
    unfold C
    rw [intervalIntegral.integral_add_adjacent_intervals hA hB]
  have p1 : ∫ t in (0:ℝ)..1/2, min ‖F (D u) t‖ 1 = 2⁻¹ * (2⁻¹ * C u) := by
    rw [intervalIntegral.integral_congr (g := fun t => min ‖(2:ℝ)⁻¹ • F u (2*t)‖ 1)
      (fun t ht => ?_)]
    · rw [intervalIntegral.integral_comp_mul_left (f := fun s => min ‖(2:ℝ)⁻¹ • F u s‖ 1)
        two_ne_zero]
      rw [mul_zero, show (2:ℝ) * (1/2) = 1 by norm_num, hg, smul_eq_mul]
    · rw [uIcc_of_le (by norm_num)] at ht
      simp only [F_D_le ht.1 ht.2]
  have p2 : ∫ t in (1/2:ℝ)..1, min ‖F (D u) t‖ 1 = 2⁻¹ * (2⁻¹ * C u) := by
    rw [intervalIntegral.integral_congr_ae (g := fun t => min ‖(2:ℝ)⁻¹ • F u (2*t - 1)‖ 1) ?_]
    · rw [intervalIntegral.integral_comp_mul_sub (f := fun s => min ‖(2:ℝ)⁻¹ • F u s‖ 1)
        two_ne_zero]
      rw [show (2:ℝ) * (1/2) - 1 = 0 by norm_num, show (2:ℝ) * 1 - 1 = 1 by norm_num, hg,
        smul_eq_mul]
    · refine Filter.Eventually.of_forall (fun t ht => ?_)
      rw [uIoc_of_le (by norm_num)] at ht
      simp only [F_D_gt hm hU h1 ht.1 ht.2]
  rw [split, p1, p2]
  ring

noncomputable def u0 (t : ℝ) : E := if t ≤ 1/2 then 1 else -1

lemma u0_meas : Measurable u0 := by
  unfold u0
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    measurable_const

lemma u0_mem : ∀ t ∈ Icc (0:ℝ) 1, u0 t ∈ U0 := by
  intro t _
  unfold u0 U0
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma u0_F1 : F u0 1 = 0 := by
  have hi := ii u0_meas u0_mem
  have hA : IntervalIntegrable u0 volume 0 (1/2) := hi.mono_set (by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (by norm_num))
  have hB : IntervalIntegrable u0 volume (1/2) 1 := hi.mono_set (by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by norm_num) le_rfl)
  unfold F
  rw [← intervalIntegral.integral_add_adjacent_intervals hA hB]
  rw [intervalIntegral.integral_congr (g := fun _ => (1:E)) (fun s hs => ?_),
    intervalIntegral.integral_congr_ae (a := 1/2) (b := 1) (g := fun _ => (-1:E)) ?_]
  · rw [intervalIntegral.integral_const, intervalIntegral.integral_const, smul_neg]
    norm_num
  · refine Filter.Eventually.of_forall (fun s hs => ?_)
    rw [uIoc_of_le (by norm_num)] at hs
    simp only [u0, if_neg (not_le.mpr hs.1)]
  · rw [uIcc_of_le (by norm_num)] at hs
    simp only [u0, if_pos hs.2]

end OMA.P_mo_203109

open OMA.P_mo_203109

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203109.main) := by
  intro h
  have hM : ∃ M : ℝ, ∀ x u, |cc x u| ≤ M := ⟨1, fun x _ => by
    unfold cc
    rw [abs_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
    exact min_le_right _ _⟩
  have hlsc : LowerSemicontinuous (fun p : E × E => cc p.1 p.2) :=
    ((continuous_norm.comp continuous_fst).min continuous_const).lowerSemicontinuous
  have hcd : ContDiff ℝ 1 (fun p : E × E => ff p.1 p.2) := contDiff_snd
  have hK : IsCompact U0 := ((Set.finite_singleton _).insert _).isCompact
  have hseed : ∃ u x, Admissible 1 1 1 0 0 U0 ff u x :=
    ⟨u0, F u0, (adm_iff _ _).mpr ⟨u0_meas, u0_mem, ii u0_meas u0_mem, fun _ _ => rfl, u0_F1⟩⟩
  obtain ⟨u, x, hadm, hopt⟩ := h 1 1 1 0 0 cc ff U0 one_pos hM hlsc hcd hK hseed
  obtain ⟨hm, hU, _, hx, h1⟩ := (adm_iff u x).mp hadm
  have hF1 : F u 1 = 0 := by
    unfold F
    rw [← hx 1 ⟨zero_le_one, le_rfl⟩, h1]
  have hadm2 : Admissible 1 1 1 0 0 U0 ff (D u) (F (D u)) := by
    rw [adm_iff]
    refine ⟨D_meas hm, D_mem hU, ii (D_meas hm) (D_mem hU), fun t _ => rfl, ?_⟩
    rw [F_D_gt hm hU hF1 (by norm_num) le_rfl]
    norm_num [hF1]
  have hle := hopt (D u) (F (D u)) hadm2
  rw [cost_eq hadm, cost_eq hadm2, C_D hm hU hF1] at hle
  have := C_pos hm hU
  linarith
