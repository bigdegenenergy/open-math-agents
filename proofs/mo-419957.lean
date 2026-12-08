import OMAStatements.S_mo_419957

open OMA.S_mo_419957
open MeasureTheory
open scoped ContDiff ENNReal

namespace OMA.P_mo_419957

noncomputable def u (x : E 1) : ℝ := (1 + ‖x‖ ^ 2) ^ (-(1/4 : ℝ))

noncomputable def g (x : E 1) : E 1 := (-(1/2 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(5/4 : ℝ))) • x

lemma u_pos (x : E 1) : 0 < u x := by
  unfold u
  positivity

lemma u_cont : Continuous u := by
  unfold u
  exact (show Continuous (fun x : E 1 => 1 + ‖x‖ ^ 2) from by fun_prop).rpow_const
    (fun x => Or.inl (by positivity))

lemma g_cont : Continuous g := by
  unfold g
  have hc : Continuous (fun x : E 1 => (1 + ‖x‖ ^ 2) ^ (-(5/4 : ℝ))) :=
    (show Continuous (fun x : E 1 => 1 + ‖x‖ ^ 2) from by fun_prop).rpow_const
      (fun x => Or.inl (by positivity))
  exact (continuous_const.mul hc).smul continuous_id

lemma u_deriv (x : E 1) :
    HasFDerivAt u (innerSL ℝ (g x)) x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).rpow_const
    (p := -(1/4 : ℝ)) (Or.inl (by positivity))
  have he : innerSL ℝ (g x) =
      (-(1/4 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(1/4 : ℝ) - 1)) • 2 • innerSL ℝ x := by
    ext v
    simp only [g, ContinuousLinearMap.smul_apply, innerSL_apply_apply, real_inner_smul_left,
      smul_eq_mul]
    norm_num
    ring
  rw [he]
  exact h

lemma weak : IsWeakGradient u g := by
  refine ⟨u_cont.locallyIntegrable, g_cont.locallyIntegrable, ?_⟩
  intro φ hφ hc v
  have hd : ∀ x, fderiv ℝ u x v = @Inner.inner ℝ (E 1) _ (g x) v := by
    intro x
    rw [(u_deriv x).fderiv, innerSL_apply_apply]
  have hdc : Continuous (fun x => fderiv ℝ u x v) := by
    simp_rw [hd]
    exact g_cont.inner continuous_const
  have hparts : (∫ x, u x * fderiv ℝ φ x v) =
      -(∫ x, fderiv ℝ u x v * φ x) := by
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    · exact (hdc.mul hφ.continuous).integrable_of_hasCompactSupport (hc.mul_left)
    · exact (u_cont.mul (hφ.continuous_fderiv_apply (by simp) |>.comp
        (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
          ((hc.fderiv_apply ℝ v).mul_left)
    · exact (u_cont.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
    · exact fun x _ => (u_deriv x).differentiableAt
    · exact fun x _ => hφ.differentiable (by simp) x
  simpa only [hd] using hparts

lemma upow (x : E 1) (p : ℝ) : |u x| ^ p = (1 + ‖x‖ ^ 2) ^ (-(1/4 : ℝ) * p) := by
  rw [abs_of_pos (u_pos x), u, Real.rpow_mul (by positivity)]

lemma u6 : MemLp u 6 volume := by
  apply (integrable_norm_rpow_iff u_cont.aestronglyMeasurable (by norm_num) (by norm_num)).mp
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, upow]
  have hi : Integrable (fun x : E 1 => (1 + ‖x‖ ^ 2) ^ (-3/2 : ℝ)) volume :=
    integrable_rpow_neg_one_add_norm_sq (r := 3) (by simp [finrank_euclideanSpace])
  have he : -(1/4 : ℝ) * 6 = -3/2 := by norm_num
  rw [he]
  exact hi

lemma g2 : MemLp g 2 volume := by
  apply (integrable_norm_rpow_iff g_cont.aestronglyMeasurable (by norm_num) (by norm_num)).mp
  have hi := integrable_rpow_neg_one_add_norm_sq (E := E 1) (μ := volume)
    (r := 3) (by simp [finrank_euclideanSpace])
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  apply hi.mono' (g_cont.norm.pow 2).aestronglyMeasurable
  filter_upwards with x
  change |‖g x‖ ^ (2 : ℕ)| ≤ _
  rw [abs_of_nonneg (sq_nonneg ‖g x‖)]
  let a : ℝ := 1 + ‖x‖ ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hx : ‖x‖ ^ 2 ≤ a := by dsimp [a]; linarith
  change ‖g x‖ ^ 2 ≤ a ^ (-3 / 2 : ℝ)
  rw [g, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ha.le _)]
  norm_num only [abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
  change ((1/2 : ℝ) * a ^ (-(5/4 : ℝ)) * ‖x‖) ^ 2 ≤ _
  have hpw : (a ^ (-(5/4 : ℝ))) ^ (2 : ℕ) = a ^ (-(5/2 : ℝ)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul ha.le]
    congr 1
    norm_num
  rw [mul_pow, mul_pow, hpw]
  calc
    (1 / 2 : ℝ) ^ 2 * a ^ (-(5/2 : ℝ)) * ‖x‖ ^ 2
      ≤ a ^ (-(5/2 : ℝ)) * a := by
        have hp : 0 ≤ a ^ (-(5/2 : ℝ)) := by positivity
        calc
          _ ≤ 1 * a ^ (-(5/2 : ℝ)) * a := by gcongr <;> norm_num
          _ = _ := by ring
    _ = _ := by rw [← Real.rpow_add_one ha.ne']; norm_num

lemma unot2 : ¬ Integrable (fun x : E 1 => |u x| ^ (2 : ℝ)) volume := by
  intro h
  simp_rw [upow] at h
  norm_num at h
  have hr := (integrable_fun_norm_addHaar (volume : Measure (E 1))
    (f := fun y : ℝ => (1 + y ^ 2) ^ (-(1/2 : ℝ)))).mp h
  simp [finrank_euclideanSpace] at hr
  have hi := (hr.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))).const_mul 2
  have hn : IntegrableOn (fun y : ℝ => y ^ (-1 : ℝ)) (Set.Ioi 1) := by
    apply hi.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : 1 < y := hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg_one]
    rw [show (2 : ℝ)⁻¹ = 1/2 by norm_num]
    rw [Real.rpow_neg (by positivity : 0 ≤ 1 + y ^ 2), ← Real.sqrt_eq_rpow]
    have hs : Real.sqrt (1 + y ^ 2) ≤ 2 * y := by
      apply (Real.sqrt_le_left (by linarith)).2
      nlinarith
    have hspos : 0 < Real.sqrt (1 + y ^ 2) := by positivity
    calc
      y⁻¹ = 2 * (2 * y)⁻¹ := by field_simp
      _ ≤ 2 * (Real.sqrt (1 + y ^ 2))⁻¹ := by
        gcongr
  have := (integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)).mp hn
  linarith

end OMA.P_mo_419957

open OMA.P_mo_419957

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419957.main) := by
  intro h
  obtain ⟨us, gs, hu, _, _, _, _, _, heq⟩ :=
    h 1 (by norm_num) Set.univ MeasurableSet.univ.nullMeasurableSet u g u6 weak g2
      (Filter.Eventually.of_forall fun x => (u_pos x).le)
  have he := heq 2 (by norm_num)
  simp only [Measure.restrict_univ, Real.rpow_eq_pow, Real.rpow_two] at he
  have hi := hu.integrable_norm_rpow (by norm_num) (by norm_num)
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs] at hi
  have hnon : 0 ≤ᵐ[(volume : Measure (E 1))] (fun x => |us x| ^ (2 : ℝ)) :=
    Filter.Eventually.of_forall fun x => by positivity
  have hh := (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable hnon).mpr hi
  simp only [Real.rpow_two] at hh
  have hhu : (∫⁻ x : E 1, ENNReal.ofReal (|u x| ^ (2 : ℕ))) ≠ (⊤ : ℝ≥0∞) := by
    intro htop
    apply hh
    exact he.trans htop
  apply unot2
  simp only [Real.rpow_two]
  exact (lintegral_ofReal_ne_top_iff_integrable (u_cont.abs.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => sq_nonneg |u x|)).mp hhu
