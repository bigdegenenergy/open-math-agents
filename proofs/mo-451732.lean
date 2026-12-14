import OMAStatements.S_mo_451732

open Filter Set
open scoped Topology

namespace OMA.P_mo_451732

open OMA.S_mo_451732

lemma sinc_pos_on {t : ℝ} (ht : 0 ≤ t) (htp : t < Real.pi) : 0 < Real.sinc t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  · rw [Real.sinc_of_ne_zero ht.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi ht htp) ht

lemma coordinate_covers (n : ℕ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ θ, IsAngle n x θ := by
  have hpos : 0 < angleEnd n := by unfold angleEnd; positivity
  have hden : 0 < (n : ℝ) + 2 := by positivity
  have hmul : ((n : ℝ) + 2) * angleEnd n = Real.pi := by
    unfold angleEnd
    field_simp
  have hlt : ((n : ℝ) + 1) * angleEnd n < Real.pi := by nlinarith
  have hangle : angleEnd n < Real.pi := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hcont : ContinuousOn (coordinate n) (Icc 0 (angleEnd n)) := by
    unfold coordinate
    refine (Real.continuous_sinc.comp (continuous_const.mul continuous_id') |>.pow _).continuousOn.div
      ((Real.continuous_sinc.mul
        (Real.continuous_sinc.comp (continuous_const.mul continuous_id') |>.pow _)).continuousOn) ?_
    intro θ hθ
    have ha := (mem_Icc.mp hθ).1
    have hb := (mem_Icc.mp hθ).2
    have hc : 0 ≤ ((n : ℝ) + 1) * θ := by positivity
    have hle : ((n : ℝ) + 1) * θ ≤ ((n : ℝ) + 1) * angleEnd n :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    exact mul_ne_zero (sinc_pos_on ha (hb.trans_lt hangle)).ne'
      (pow_ne_zero _ (sinc_pos_on hc (hle.trans_lt hlt)).ne')
  have hleft : coordinate n 0 = 1 := by simp [coordinate]
  have hright : coordinate n (angleEnd n) = 0 := by
    have hs : Real.sinc Real.pi = 0 := by
      simp [Real.sinc_of_ne_zero Real.pi_pos.ne']
    simp [coordinate, hmul, hs]
  obtain ⟨θ, hθ, heq⟩ := intermediate_value_Icc' hpos.le hcont
    (show x ∈ Icc (coordinate n (angleEnd n)) (coordinate n 0) by
      rw [hleft, hright]
      exact ⟨hx.1.le, hx.2.le⟩)
  refine ⟨θ, ⟨lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_⟩, heq⟩
  · intro h
    rw [← h, hleft] at heq
    exact hx.2.ne heq.symm
  · intro h
    rw [h, hright] at heq
    exact hx.1.ne heq

lemma weight_bounds (n : ℕ) (θ : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) (angleEnd n)) :
    0 ≤ weight n θ ∧ weight n θ ≤ 2 / ((n : ℝ) + 2) := by
  have ha : 0 < θ := hθ.1
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hden : 0 < (n : ℝ) + 2 := by positivity
  have hb : ((n : ℝ) + 2) * θ < Real.pi := by
    simpa [angleEnd, mul_comm] using (lt_div_iff₀ hden).mp hθ.2
  have hm : 0 < ((n : ℝ) + 1) * θ := by positivity
  have hmp : ((n : ℝ) + 1) * θ < Real.pi := by nlinarith
  have hap : θ < Real.pi := by nlinarith
  have hs := Real.sin_pos_of_pos_of_lt_pi ha hap
  have hsm := Real.sin_pos_of_pos_of_lt_pi hm hmp
  have hsb := Real.sin_pos_of_pos_of_lt_pi (mul_pos hden ha) hb
  let q : ℝ := ((n : ℝ) + 1) / ((n : ℝ) + 2)
  have hq : (1 : ℝ) / 2 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ hden]
    linarith
  have hq1 : q ≤ 1 := (div_le_one hden).2 (by linarith)
  have hqmul : q * (((n : ℝ) + 2) * θ) = ((n : ℝ) + 1) * θ := by
    dsimp [q]
    field_simp
  have hc := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    (show ((n : ℝ) + 2) * θ ∈ Icc 0 Real.pi from ⟨by positivity, hb.le⟩)
    (sub_nonneg.mpr hq1) (by linarith : 0 ≤ q) (sub_add_cancel 1 q)
  simp only [smul_eq_mul, mul_zero, Real.sin_zero, zero_add, hqmul] at hc
  have hratio : Real.sin (((n : ℝ) + 2) * θ) ≤
      2 * Real.sin (((n : ℝ) + 1) * θ) := by
    have hqle := mul_le_mul_of_nonneg_right hq hsb.le
    linarith
  unfold weight
  refine ⟨by positivity, ?_⟩
  have hp : 0 < Real.pi * Real.sin (((n : ℝ) + 1) * θ) :=
    mul_pos Real.pi_pos hsm
  calc
    _ ≤ (2 * θ) / Real.pi := by
      apply (div_le_iff₀ hp).2
      rw [show (2 * θ / Real.pi) * (Real.pi * Real.sin (((n : ℝ) + 1) * θ)) =
          θ * (2 * Real.sin (((n : ℝ) + 1) * θ)) by field_simp]
      exact mul_le_mul (Real.sin_le ha.le) hratio hsb.le ha.le
    _ ≤ 2 / ((n : ℝ) + 2) := by
      have heq : (2 : ℝ) * (Real.pi / ((n : ℝ) + 2)) / Real.pi =
          2 / ((n : ℝ) + 2) := by field_simp
      rw [← heq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθ.2.le (by norm_num))
        Real.pi_pos.le

lemma density_bounds (n : ℕ) (x : ℝ) :
    0 ≤ weightedDensity n x ∧ weightedDensity n x ≤ 2 / ((n : ℝ) + 2) := by
  unfold weightedDensity
  split
  next h => exact weight_bounds n _ (Classical.choose_spec h.2).1
  next => exact ⟨le_rfl, by positivity⟩

lemma uniform_limit : TendstoUniformly weightedDensity (fun _ => 0) atTop := by
  have hlim : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_add_atTop_nat 2)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hlim.eventually_lt_const hε] with n hn x
  rw [dist_comm, Real.dist_eq, sub_zero, abs_of_nonneg (density_bounds n x).1]
  exact (density_bounds n x).2.trans_lt hn

lemma inv_shift_tendsto (k : ℕ) :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + k)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Nat.cast_add] using
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat k)

lemma plot_limits (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) Real.pi) :
    Tendsto (fun n : ℕ => (coordinate n (plotAngle n t), plotScale n * weight n (plotAngle n t)))
      atTop (𝓝 (Real.sinc t * Real.exp (t * Real.cos t / Real.sin t - 1),
        Real.exp 1 * t / Real.pi)) := by
  have ht0 : 0 < t := ht.1
  have hs : 0 < Real.sin t := Real.sin_pos_of_mem_Ioo ht
  let u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  let z : ℕ → ℝ := fun n => t * (1 - u n)
  let r : ℝ → ℝ := fun v => (1 - v) * Real.sin t / Real.sin (t * (1 - v))
  have hu0 (n : ℕ) : 0 < u n := by dsimp [u]; positivity
  have hu1 (n : ℕ) : u n < 1 := by
    dsimp [u]
    exact (div_lt_one (by positivity)).2 (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hzpos (n : ℕ) : 0 < z n := mul_pos ht0 (sub_pos.mpr (hu1 n))
  have hzp (n : ℕ) : z n < Real.pi := by
    exact (mul_lt_of_lt_one_right ht0 (by linarith [hu0 n]) : z n < t).trans ht.2
  have hap (n : ℕ) : 0 < plotAngle n t := div_pos ht0 (by positivity)
  have hub (n : ℕ) : ((n : ℝ) + 2) * plotAngle n t = t := by
    unfold plotAngle
    field_simp
  have huz (n : ℕ) : ((n : ℝ) + 1) * plotAngle n t = z n := by
    dsimp [plotAngle, z, u]
    field_simp
    <;> ring
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa [u] using inv_shift_tendsto 2
  have hz : Tendsto z atTop (𝓝 t) := by
    simpa [z] using tendsto_const_nhds.mul (tendsto_const_nhds.sub hu :
      Tendsto (fun n => 1 - u n) atTop (𝓝 (1 - 0)))
  have ha : Tendsto (fun n => plotAngle n t) atTop (𝓝 0) := by
    simpa [plotAngle, u, div_eq_mul_inv] using hu.const_mul t
  have hsin := Real.continuous_sin.continuousAt.tendsto.comp hz
  have hsinc : Tendsto (fun n => Real.sinc (plotAngle n t)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sinc_zero] using
      Real.continuous_sinc.continuousAt.tendsto.comp ha
  have hr0 : r 0 = 1 := by simp [r, hs.ne']
  have hderiv : HasDerivAt r (t * Real.cos t / Real.sin t - 1) 0 := by
    have hf : HasDerivAt (fun v : ℝ => 1 - v) (-1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_sub 1
    have hg : HasDerivAt (fun v : ℝ => Real.sin (t * (1 - v)))
        (Real.cos t * (-t)) 0 := by
      simpa only [sub_zero, mul_one, mul_neg] using (hf.const_mul t).sin
    have hj : HasDerivAt (fun v : ℝ => (1 - v) * Real.sin t) (-Real.sin t) 0 := by
      simpa only [neg_mul, one_mul] using hf.mul_const (Real.sin t)
    have h := hj.fun_div hg (by simpa only [sub_zero, mul_one] using hs.ne')
    have heq : (-Real.sin t * Real.sin t - Real.sin t * (Real.cos t * (-t))) /
        Real.sin t ^ 2 = t * Real.cos t / Real.sin t - 1 := by
      field_simp [hs.ne']
      <;> ring
    simpa only [r, sub_zero, one_mul, mul_one, heq] using h
  have hpunctured : Tendsto u atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall (fun n => (hu0 n).ne')⟩
  have hdifference :
      Tendsto (fun n => (u n)⁻¹ * (r (u n) - 1)) atTop
        (𝓝 (t * Real.cos t / Real.sin t - 1)) := by
    simpa only [Function.comp_def, zero_add, smul_eq_mul, hr0] using
      hderiv.tendsto_slope_zero.comp hpunctured
  have hr : Tendsto (fun n => r (u n)) atTop (𝓝 1) := by
    rw [← hr0]
    exact hderiv.continuousAt.tendsto.comp hu
  have hcoefficient : Tendsto (fun n => 1 - 2 * u n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hu.const_mul 2)
  have hfirstOrder : Tendsto (fun n : ℕ => (n : ℝ) * (r (u n) - 1)) atTop
      (𝓝 (t * Real.cos t / Real.sin t - 1)) := by
    have h := hcoefficient.mul hdifference
    rw [one_mul] at h
    apply h.congr
    intro n
    dsimp [u]
    field_simp
    <;> ring
  have hpowers : Tendsto (fun n => r (u n) ^ (n + 1)) atTop
      (𝓝 (Real.exp (t * Real.cos t / Real.sin t - 1))) := by
    have h := Real.tendsto_one_add_pow_exp_of_tendsto hfirstOrder
    simp only [add_sub_cancel] at h
    simpa only [pow_succ, mul_one] using h.mul hr
  have hratio (n : ℕ) : r (u n) = Real.sinc t / Real.sinc (z n) := by
    rw [Real.sinc_of_ne_zero ht0.ne', Real.sinc_of_ne_zero (hzpos n).ne']
    have hne := (Real.sin_pos_of_pos_of_lt_pi (hzpos n) (hzp n)).ne'
    change (1 - u n) * Real.sin t / Real.sin (z n) = _
    field_simp [ht0.ne', hne]
    simp only [z]
    <;> ring
  have hx : Tendsto (fun n => coordinate n (plotAngle n t)) atTop
      (𝓝 (Real.sinc t * Real.exp (t * Real.cos t / Real.sin t - 1))) := by
    have h := (tendsto_const_nhds.div hsinc one_ne_zero :
      Tendsto (fun n => Real.sinc t / Real.sinc (plotAngle n t)) atTop (𝓝 (Real.sinc t / 1))).mul hpowers
    rw [div_one] at h
    apply h.congr
    intro n
    change Real.sinc t / Real.sinc (plotAngle n t) * r (u n) ^ (n + 1) = _
    rw [coordinate, hub, huz, hratio, div_pow, pow_succ _ (n + 1)]
    have hA : Real.sinc (plotAngle n t) ≠ 0 :=
      (sinc_pos_on (hap n).le
        ((div_lt_self ht0 (by have := Nat.cast_nonneg (α := ℝ) n; linarith)).trans ht.2)).ne'
    have hZ := (sinc_pos_on (hzpos n).le (hzp n)).ne'
    field_simp
    <;> ring
  have hexp : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1)) atTop
      (𝓝 (Real.exp 1)) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (Real.tendsto_one_add_div_pow_exp 1).comp (tendsto_add_atTop_nat 1)
  have hsinRatio : Tendsto (fun n => Real.sin t / Real.sin (z n)) atTop (𝓝 1) := by
    rw [← div_self hs.ne']
    exact tendsto_const_nhds.div hsin hs.ne'
  have hy : Tendsto (fun n => plotScale n * weight n (plotAngle n t)) atTop
      (𝓝 (Real.exp 1 * t / Real.pi)) := by
    have h := (((hexp.mul hsinc).mul hsinRatio).mul_const t).div_const Real.pi
    simp only [mul_one] at h
    apply h.congr
    intro n
    rw [plotScale, weight, hub, huz, Real.sinc_of_ne_zero (hap n).ne']
    have hne := (Real.sin_pos_of_pos_of_lt_pi (hzpos n) (hzp n)).ne'
    have hd : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hne, Real.pi_pos.ne', (hap n).ne']
    linear_combination -Real.sin (plotAngle n t) * hub n
  exact hx.prodMk_nhds hy

end OMA.P_mo_451732

theorem OMA.solution : type_of% @OMA.S_mo_451732.main :=
  ⟨OMA.P_mo_451732.coordinate_covers, OMA.P_mo_451732.weight_bounds,
    OMA.P_mo_451732.uniform_limit, OMA.P_mo_451732.plot_limits⟩
