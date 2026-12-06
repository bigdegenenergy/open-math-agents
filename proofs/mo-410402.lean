import OMAStatements.S_mo_410402

open OMA.S_mo_410402
open Set Real MeasureTheory

namespace OMA.P_mo_410402

lemma cint {g : Scalar} (h : Continuous g) : Integrable g area := by
  rw [area, Measure.prod_restrict, ← Measure.volume_eq_prod, Icc_prod_Icc]
  exact h.continuousOn.integrableOn_compact isCompact_Icc

lemma clp {g : Scalar} (h : Continuous g) : MemLp g 2 area :=
  (memLp_two_iff_integrable_sq h.aestronglyMeasurable).2 (cint (h.pow 2))

lemma cs {g h : Scalar} (hg : MemLp g 2 area) (hh : MemLp h 2 area) :
    |∫ z, g z * h z ∂area| ≤ size g * size h := by
  have H := integral_mul_norm_le_Lp_mul_Lq (μ := area) Real.HolderConjugate.two_two
    (show MemLp g (ENNReal.ofReal 2) area by simpa using hg)
    (show MemLp h (ENNReal.ofReal 2) area by simpa using hh)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow] at H
  have H' := norm_integral_le_integral_norm (μ := area) (fun z => g z * h z)
  simp only [Real.norm_eq_abs, abs_mul] at H'
  exact H'.trans (by simpa [size] using H)

lemma fub {g : Scalar} (h : Continuous g) :
    (∫ z, g z ∂area) = ∫ x in (-1:ℝ)..1, ∫ s in (0:ℝ)..1, g (x,s) := by
  rw [area, integral_prod _ (cint h), intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc]
  congr 1
  funext x
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

lemma cv {φ : Scalar} (h : ContDiff ℝ 1 φ) : Continuous (vertical φ) := by
  exact (h.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)

lemma slice {φ : Scalar} (h : ContDiff ℝ 1 φ) (x s : ℝ) :
    HasDerivAt (fun t => φ (x,t)) (vertical φ (x,s)) s := by
  exact ((h.differentiable (by norm_num) (x,s)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s x).prodMk (hasDerivAt_id s)))

lemma ibp {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q) {φ : Scalar} (hφ : ContDiff ℝ 1 φ) :
    (∫ z, deriv q z.2 * φ z ∂area) =
      (∫ x in (-1:ℝ)..1, q 1 * φ (x,1) - q 0 * φ (x,0)) -
      ∫ z, q z.2 * vertical φ z ∂area := by
  have hd : Continuous (deriv q) := (hq.deriv' (n := 1)).continuous
  rw [fub (g := fun z => deriv q z.2 * φ z) (hd.comp continuous_snd |>.mul hφ.continuous),
    fub (g := fun z => q z.2 * vertical φ z) (hq.continuous.comp continuous_snd |>.mul (cv hφ)),
    ← intervalIntegral.integral_sub]
  · apply intervalIntegral.integral_congr
    intro x hx
    have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun s _ => (hq.differentiable (by norm_num) s).hasDerivAt)
      (fun s _ => slice hφ x s) (hd.intervalIntegrable 0 1)
      (((cv hφ).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
    linarith
  · exact ((continuous_const.mul (hφ.continuous.comp (continuous_id.prodMk continuous_const))).sub
      (continuous_const.mul (hφ.continuous.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _
  · apply Continuous.intervalIntegrable
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hq.continuous.comp continuous_snd |>.mul (cv hφ)) 0 1

noncomputable def Q (m : ℕ) (s : ℝ) := (2*s-1)^m
noncomputable def A (m : ℕ) (s : ℝ) := (2*s-1)^(m+1)/(2*(m+1:ℝ))

lemma aq (m : ℕ) (s : ℝ) : HasDerivAt (A m) (Q m s) s := by
  have H := ((((hasDerivAt_id s).const_mul 2).sub_const 1).pow (m+1)).div_const (2*(m+1:ℝ))
  change HasDerivAt (A m) _ s at H
  convert H using 1
  simp [Q]
  field_simp

lemma qi (m : ℕ) (hm : Even m) : (∫ s in (0:ℝ)..1, Q m s) = 1/(m+1:ℝ) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => aq m s)
    ((show Continuous (Q m) by unfold Q; fun_prop).intervalIntegrable 0 1)]
  · simp [A, pow_succ, hm.neg_pow]
    field_simp
    <;> ring

lemma areaq (m : ℕ) (hm : Even m) :
    (∫ z, Q m z.2 ∂area) = 2/(m+1:ℝ) := by
  rw [fub (show Continuous (fun z : Plane => Q m z.2) by unfold Q; fun_prop)]
  simp [qi m hm]
  ring

lemma ones : size (fun _ => 1) = sqrt 2 := by
  unfold size
  rw [fub (show Continuous (fun _ : Plane => (1:ℝ)^2) by fun_prop)]
  norm_num

lemma oneInt : (∫ _ : Plane, (1:ℝ) ∂area) = 2 := by
  rw [fub continuous_const]
  norm_num

end OMA.P_mo_410402

open OMA.P_mo_410402

theorem OMA.solution : type_of% @OMA.S_mo_410402.main := by
  intro C hC
  let ε : ℝ := 1/(C+1)
  have he : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (2/ε^2)
  let m := 2*n
  have hm : Even m := ⟨n, by dsimp [m]; omega⟩
  have hq : ContDiff ℝ 2 (Q m) := by unfold Q; fun_prop
  have hf : ContDiff ℝ 1 (deriv (Q m)) := hq.deriv'
  have h0 : Q m 0 = 1 := by simp [Q, hm.neg_pow]
  have h1 : Q m 1 = 1 := by simp [Q]; norm_num
  have hv : deriv (fun s => s - A m s) = fun s => 1-Q m s := by
    funext s
    exact ((hasDerivAt_id s).sub (aq m s)).deriv
  have hp : size (fun z => Q m z.2) ≤ ε := by
    have H : (∫ z : Plane, (Q m z.2)^2 ∂area) = 2/((m*2:ℕ)+1:ℝ) := by
      simpa only [Q, ← pow_mul] using areaq (m*2) (even_two.mul_left m)
    unfold size
    rw [H]
    apply (Real.sqrt_le_iff).2
    refine ⟨he.le, ?_⟩
    push_cast
    apply (div_le_iff₀ (by positivity)).2
    have h := (div_lt_iff₀ (sq_pos_of_pos he)).1 hn
    dsimp [m]
    push_cast
    nlinarith [sq_nonneg ε]
  have hlp : MemLp (fun z : Plane => Q m z.2) 2 area := clp (hq.continuous.comp continuous_snd)
  refine ⟨deriv (Q m), fun s => s-A m s, ε, he, ?_, hf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold A; fun_prop
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (hq.differentiable (by norm_num) s).hasDerivAt) (hf.continuous.intervalIntegrable _ _), h1, h0, sub_self]
  · intro s
    rw [hv]
    have H := ((hq.differentiable (by norm_num) s).hasDerivAt.const_sub 1).deriv
    rw [H, neg_neg]
  · simp [hv, h0]
  · simp [hv, h1]
  · intro φ hφ hb
    rw [ibp hq hφ.1]
    simp only [hφ.2.2, hb, mul_zero, sub_self, intervalIntegral.integral_zero, zero_sub, abs_neg]
    exact (cs hlp (clp (cv hφ.1))).trans (mul_le_mul_of_nonneg_right hp (sqrt_nonneg _))
  · intro gx gy h
    let φ : Scalar := fun z => z.2-1
    have ht : Test φ := ⟨by dsimp [φ]; fun_prop, by intros; rfl, by intro; simp [φ]⟩
    have hd (z : Plane) : fderiv ℝ φ z = ContinuousLinearMap.snd ℝ ℝ ℝ :=
      (hasFDerivAt_snd.sub_const (1:ℝ)).fderiv
    have hx : horizontal φ = fun _ => 0 := by funext z; simp [horizontal, hd]
    have hy : vertical φ = fun _ => 1 := by funext z; simp [vertical, hd]
    have H := h.2.2 φ ht
    rw [ibp hq ht.1, hx, hy] at H
    simp [φ, h0, h1] at H
    have H1 := cs h.2.1 (clp (g := fun _ => 1) continuous_const)
    have H2 := cs hlp (clp (g := fun _ => 1) continuous_const)
    simp only [mul_one, ones] at H1 H2
    have HH : (∫ z, gy z ∂area) ≤ size gy * sqrt 2 := (le_abs_self _).trans H1
    have HQ : (∫ z : Plane, Q m z.2 ∂area) ≤ ε * sqrt 2 :=
      (le_abs_self _).trans (H2.trans (mul_le_mul_of_nonneg_right hp (sqrt_nonneg _)))
    have hs : 0 < sqrt (2:ℝ) := by positivity
    have hs2 := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have heq : (C+1)*ε = 1 := by dsimp [ε]; field_simp
    by_contra! hc
    have ht := mul_le_mul_of_nonneg_right hc hs.le
    nlinarith [mul_pos (show 0 < sqrt (2:ℝ)-1 by nlinarith) hs]
