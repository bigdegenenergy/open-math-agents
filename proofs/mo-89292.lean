import OMAStatements.S_mo_89292

open OMA.S_mo_89292 MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal

namespace OMA.P_mo_89292

noncomputable def sFun (t : ℝ) : ℝ := Real.sin ((1 / 2 : ℝ) * Real.log (1 + t ^ 2))
noncomputable def cFun (t : ℝ) : ℝ := Real.cos ((1 / 2 : ℝ) * Real.log (1 + t ^ 2))
noncomputable def pFun (t : ℝ) : ℝ := 1 / (1 + t ^ 2)
noncomputable def qFun (t : ℝ) : ℝ := t / (1 + t ^ 2)

noncomputable def AFun (t : ℝ) : ℝ := 3 * t + t * sFun t
noncomputable def aFun (t : ℝ) : ℝ := 3 + sFun t + (1 - pFun t) * cFun t

lemma one_add_sq_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity
lemma one_add_sq_ne_zero (t : ℝ) : 1 + t ^ 2 ≠ 0 := (one_add_sq_pos t).ne'

lemma hasDerivAt_half_log (t : ℝ) :
    HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log (1 + x ^ 2)) (qFun t) t := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact hpow.const_add 1
  have h2 : HasDerivAt (fun x : ℝ => Real.log (1 + x ^ 2)) (2 * t / (1 + t ^ 2)) t :=
    h1.log (one_add_sq_ne_zero t)
  refine (h2.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  unfold qFun
  ring

lemma hasDerivAt_sFun (t : ℝ) : HasDerivAt sFun (cFun t * qFun t) t :=
  (hasDerivAt_half_log t).sin

lemma hasDerivAt_cFun (t : ℝ) : HasDerivAt cFun (-(sFun t * qFun t)) t := by
  refine ((hasDerivAt_half_log t).cos).congr_deriv ?_
  simp [sFun]

lemma hasDerivAt_pFun (t : ℝ) : HasDerivAt pFun (-2 * pFun t * qFun t) t := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact hpow.const_add 1
  refine ((hasDerivAt_const t (1 : ℝ)).div h1 (one_add_sq_ne_zero t)).congr_deriv ?_
  unfold pFun qFun
  have hne := one_add_sq_ne_zero t
  field_simp [hne]
  ring

lemma hasDerivAt_qFun (t : ℝ) : HasDerivAt qFun (2 * pFun t * pFun t - pFun t) t := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact hpow.const_add 1
  refine ((hasDerivAt_id t).div h1 (one_add_sq_ne_zero t)).congr_deriv ?_
  unfold pFun
  have hne := one_add_sq_ne_zero t
  simp only [id_eq]
  field_simp [hne]
  ring

lemma hasDerivAt_AFun (t : ℝ) : HasDerivAt AFun (aFun t) t := by
  have h1 : HasDerivAt (fun x : ℝ => 3 * x) 3 t := by
    simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => x * sFun x) (1 * sFun t + t * (cFun t * qFun t)) t :=
    (hasDerivAt_id t).mul (hasDerivAt_sFun t)
  refine (h1.add h2).congr_deriv ?_
  unfold aFun pFun qFun
  have hne := one_add_sq_ne_zero t
  field_simp [hne]
  ring

inductive InAlg : (ℝ → ℝ) → Prop where
  | const (r : ℝ) : InAlg (fun _ => r)
  | s : InAlg sFun
  | c : InAlg cFun
  | p : InAlg pFun
  | q : InAlg qFun
  | add {f g : ℝ → ℝ} : InAlg f → InAlg g → InAlg (fun t => f t + g t)
  | mul {f g : ℝ → ℝ} : InAlg f → InAlg g → InAlg (fun t => f t * g t)

lemma InAlg.neg {f : ℝ → ℝ} (hf : InAlg f) : InAlg (fun t => -f t) := by
  have h := InAlg.mul (InAlg.const (-1)) hf
  simpa using h

lemma InAlg.sub {f g : ℝ → ℝ} (hf : InAlg f) (hg : InAlg g) : InAlg (fun t => f t - g t) := by
  have h := InAlg.add hf hg.neg
  simpa [sub_eq_add_neg] using h

lemma abs_pFun_le_one (t : ℝ) : |pFun t| ≤ 1 := by
  unfold pFun
  have hpos : 0 < 1 + t ^ 2 := one_add_sq_pos t
  rw [abs_of_pos (div_pos one_pos hpos), div_le_one hpos]
  nlinarith

lemma abs_qFun_le_one (t : ℝ) : |qFun t| ≤ 1 := by
  unfold qFun
  have hpos : 0 < 1 + t ^ 2 := one_add_sq_pos t
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  nlinarith [sq_abs t]

lemma InAlg.bounded {f : ℝ → ℝ} (hf : InAlg f) : ∃ C : ℝ, ∀ t : ℝ, |f t| ≤ C := by
  induction hf with
  | const r => exact ⟨|r|, fun _ => le_rfl⟩
  | s => exact ⟨1, fun t => Real.abs_sin_le_one _⟩
  | c => exact ⟨1, fun t => Real.abs_cos_le_one _⟩
  | p => exact ⟨1, abs_pFun_le_one⟩
  | q => exact ⟨1, abs_qFun_le_one⟩
  | add _ _ ihf ihg =>
    rcases ihf with ⟨Cf, hCf⟩
    rcases ihg with ⟨Cg, hCg⟩
    exact ⟨Cf + Cg, fun t => (abs_add_le _ _).trans (add_le_add (hCf t) (hCg t))⟩
  | mul _ _ ihf ihg =>
    rcases ihf with ⟨Cf, hCf⟩
    rcases ihg with ⟨Cg, hCg⟩
    refine ⟨max Cf 0 * max Cg 0, fun t => ?_⟩
    rw [abs_mul]
    exact mul_le_mul ((hCf t).trans (le_max_left _ _)) ((hCg t).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)

lemma InAlg.diff_and_deriv {f : ℝ → ℝ} (hf : InAlg f) :
    Differentiable ℝ f ∧ InAlg (deriv f) := by
  induction hf with
  | const r =>
    refine ⟨differentiable_const r, ?_⟩
    simpa [deriv_const'] using InAlg.const 0
  | s =>
    refine ⟨fun t => (hasDerivAt_sFun t).differentiableAt, ?_⟩
    have h : deriv sFun = fun t => cFun t * qFun t := funext fun t => (hasDerivAt_sFun t).deriv
    rw [h]
    exact InAlg.mul InAlg.c InAlg.q
  | c =>
    refine ⟨fun t => (hasDerivAt_cFun t).differentiableAt, ?_⟩
    have h : deriv cFun = fun t => -(sFun t * qFun t) := funext fun t => (hasDerivAt_cFun t).deriv
    rw [h]
    exact (InAlg.mul InAlg.s InAlg.q).neg
  | p =>
    refine ⟨fun t => (hasDerivAt_pFun t).differentiableAt, ?_⟩
    have h : deriv pFun = fun t => -2 * pFun t * qFun t := funext fun t => (hasDerivAt_pFun t).deriv
    rw [h]
    exact InAlg.mul (InAlg.mul (InAlg.const (-2)) InAlg.p) InAlg.q
  | q =>
    refine ⟨fun t => (hasDerivAt_qFun t).differentiableAt, ?_⟩
    have h : deriv qFun = fun t => 2 * pFun t * pFun t - pFun t :=
      funext fun t => (hasDerivAt_qFun t).deriv
    rw [h]
    exact InAlg.sub (InAlg.mul (InAlg.mul (InAlg.const 2) InAlg.p) InAlg.p) InAlg.p
  | @add f g _ _ ihf ihg =>
    refine ⟨ihf.1.add ihg.1, ?_⟩
    have h : deriv (fun t => f t + g t) = fun t => deriv f t + deriv g t :=
      funext fun t => deriv_add (ihf.1 t) (ihg.1 t)
    rw [h]
    exact InAlg.add ihf.2 ihg.2
  | @mul f g _ _ ihf ihg =>
    refine ⟨ihf.1.mul ihg.1, ?_⟩
    have h : deriv (fun t => f t * g t) = fun t => deriv f t * g t + f t * deriv g t :=
      funext fun t => deriv_mul (ihf.1 t) (ihg.1 t)
    rw [h]
    exact InAlg.add (InAlg.mul ihf.2 ‹InAlg g›) (InAlg.mul ‹InAlg f› ihg.2)

lemma InAlg.iteratedDeriv {f : ℝ → ℝ} (hf : InAlg f) : ∀ k : ℕ, InAlg (iteratedDeriv k f)
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact (hf.iteratedDeriv k).diff_and_deriv.2

lemma aFun_inAlg : InAlg aFun := by
  unfold aFun
  exact InAlg.add (InAlg.add (InAlg.const 3) InAlg.s)
    (InAlg.mul (InAlg.sub (InAlg.const 1) InAlg.p) InAlg.c)

lemma aFun_contDiff : ContDiff ℝ ∞ aFun := by
  have hlog : ContDiff ℝ ∞ (fun t : ℝ => (1 / 2 : ℝ) * Real.log (1 + t ^ 2)) := by
    refine contDiff_const.mul (ContDiff.log ?_ one_add_sq_ne_zero)
    exact contDiff_const.add (contDiff_id.pow 2)
  have hs : ContDiff ℝ ∞ sFun := Real.contDiff_sin.comp hlog
  have hc : ContDiff ℝ ∞ cFun := Real.contDiff_cos.comp hlog
  have hp : ContDiff ℝ ∞ pFun :=
    contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) one_add_sq_ne_zero
  unfold aFun
  exact (contDiff_const.add hs).add ((contDiff_const.sub hp).mul hc)

lemma aFun_iteratedDeriv_bounded (k : ℕ) : ∃ C : ℝ, ∀ t : ℝ, |iteratedDeriv k aFun t| ≤ C :=
  (aFun_inAlg.iteratedDeriv k).bounded

lemma aFun_bounds (t : ℝ) : 1 ≤ aFun t ∧ aFun t ≤ 5 := by
  unfold aFun
  have hs : |sFun t| ≤ 1 := Real.abs_sin_le_one _
  have hc : |cFun t| ≤ 1 := Real.abs_cos_le_one _
  have hp0 : 0 ≤ pFun t := div_nonneg zero_le_one (one_add_sq_pos t).le
  have hp1 : pFun t ≤ 1 := by
    have := abs_pFun_le_one t
    rwa [abs_of_nonneg hp0] at this
  have h1p : |1 - pFun t| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hmul : |(1 - pFun t) * cFun t| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (1 - pFun t), abs_nonneg (cFun t)]
  rw [abs_le] at hs hmul
  constructor <;> linarith

-- Properties of AFun and its inverse BFun

lemma AFun_deriv (t : ℝ) : deriv AFun t = aFun t := (hasDerivAt_AFun t).deriv

lemma AFun_strictMono : StrictMono AFun := by
  refine strictMono_of_deriv_pos fun t => ?_
  rw [AFun_deriv]
  linarith [(aFun_bounds t).1]

lemma AFun_continuous : Continuous AFun :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_AFun t).continuousAt

lemma AFun_ge_two_mul {t : ℝ} (ht : 0 ≤ t) : 2 * t ≤ AFun t := by
  unfold AFun
  have hs : -1 ≤ sFun t := (abs_le.mp (Real.abs_sin_le_one _)).1
  nlinarith

lemma AFun_le_two_mul {t : ℝ} (ht : t ≤ 0) : AFun t ≤ 2 * t := by
  unfold AFun
  have hs : -1 ≤ sFun t := (abs_le.mp (Real.abs_sin_le_one _)).1
  nlinarith

lemma AFun_surjective : Function.Surjective AFun := by
  intro y
  have hle : AFun (-|y| - 1) ≤ y := by
    have h1 := AFun_le_two_mul (t := -|y| - 1) (by linarith [abs_nonneg y])
    linarith [neg_abs_le y, abs_nonneg y]
  have hge : y ≤ AFun (|y| + 1) := by
    have h1 := AFun_ge_two_mul (t := |y| + 1) (by linarith [abs_nonneg y])
    linarith [le_abs_self y, abs_nonneg y]
  have hmem : y ∈ Icc (AFun (-|y| - 1)) (AFun (|y| + 1)) := ⟨hle, hge⟩
  have hivt := intermediate_value_Icc (a := -|y| - 1) (b := |y| + 1)
    (by linarith [abs_nonneg y]) AFun_continuous.continuousOn hmem
  rcases hivt with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

noncomputable def BFun : ℝ → ℝ := Function.surjInv AFun_surjective

lemma AFun_BFun (s : ℝ) : AFun (BFun s) = s :=
  Function.surjInv_eq AFun_surjective s

lemma BFun_AFun (t : ℝ) : BFun (AFun t) = t :=
  AFun_strictMono.injective (AFun_BFun (AFun t))

lemma BFun_strictMono : StrictMono BFun := by
  intro s₁ s₂ hlt
  by_contra h
  push_neg at h
  have h1 : AFun (BFun s₂) ≤ AFun (BFun s₁) := AFun_strictMono.monotone h
  rw [AFun_BFun, AFun_BFun] at h1
  linarith

lemma abs_AFun_sub_ge (t₁ t₂ : ℝ) : |t₁ - t₂| ≤ |AFun t₁ - AFun t₂| := by
  rcases eq_or_ne t₁ t₂ with rfl | hne
  · simp
  · wlog hlt : t₁ < t₂ generalizing t₁ t₂
    · have hlt' : t₂ < t₁ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      simpa [abs_sub_comm] using this t₂ t₁ hne.symm hlt'
    have hmvt := exists_hasDerivAt_eq_slope AFun (fun t => aFun t) hlt
      AFun_continuous.continuousOn (fun t _ => hasDerivAt_AFun t)
    rcases hmvt with ⟨c, _, hc⟩
    have hpos : 0 < t₂ - t₁ := sub_pos.mpr hlt
    have hdiff : AFun t₂ - AFun t₁ = aFun c * (t₂ - t₁) := by
      have := (eq_div_iff hpos.ne').mp hc
      linarith
    rw [abs_sub_comm t₁ t₂, abs_sub_comm (AFun t₁) (AFun t₂),
      abs_of_pos hpos, hdiff, abs_of_pos (mul_pos (by linarith [(aFun_bounds c).1]) hpos)]
    nlinarith [(aFun_bounds c).1]

lemma BFun_lipschitz : LipschitzWith 1 BFun := by
  refine LipschitzWith.of_dist_le_mul fun s₁ s₂ => ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have h := abs_AFun_sub_ge (BFun s₁) (BFun s₂)
  rwa [AFun_BFun, AFun_BFun] at h

lemma BFun_continuous : Continuous BFun := BFun_lipschitz.continuous

lemma hasDerivAt_BFun (s : ℝ) : HasDerivAt BFun (1 / aFun (BFun s)) s := by
  have h := (hasDerivAt_AFun (BFun s)).of_local_left_inverse
    (BFun_continuous.continuousAt) (by linarith [(aFun_bounds (BFun s)).1])
    (Filter.Eventually.of_forall AFun_BFun)
  simpa [one_div] using h

lemma AFun_zero : AFun 0 = 0 := by simp [AFun]

lemma BFun_zero : BFun 0 = 0 := by
  calc BFun 0 = BFun (AFun 0) := by rw [AFun_zero]
    _ = 0 := BFun_AFun 0

lemma BFun_nonneg_le {s : ℝ} (hs : 0 ≤ s) : 0 ≤ BFun s ∧ BFun s ≤ s := by
  constructor
  · rw [← BFun_zero]
    exact BFun_strictMono.monotone hs
  · have h1 : s ≤ AFun s := by linarith [AFun_ge_two_mul hs]
    have h2 := BFun_strictMono.monotone h1
    rwa [BFun_AFun] at h2

-- uFun and gFun

noncomputable def uFun (x : ℝ × ℝ) : ℝ := BFun (logProfile (radius x))

noncomputable def gFun (x : ℝ × ℝ) : ℝ × ℝ :=
  (-(x.1) / (aFun (uFun x) * (x.1 ^ 2 + x.2 ^ 2)),
   -(x.2) / (aFun (uFun x) * (x.1 ^ 2 + x.2 ^ 2)))

lemma radius_nonneg (x : ℝ × ℝ) : 0 ≤ radius x := Real.sqrt_nonneg _

lemma radius_sq (x : ℝ × ℝ) : (radius x) ^ 2 = x.1 ^ 2 + x.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma radius_polarCoord_symm {r θ : ℝ} (hr : 0 < r) :
    radius (polarCoord.symm (r, θ)) = r := by
  unfold radius
  simp only [polarCoord_symm_apply]
  have h : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = r ^ 2 := mul_one _
  rw [h, Real.sqrt_sq hr.le]

lemma measurable_radius : Measurable radius := by
  unfold radius
  fun_prop

lemma measurable_uFun : Measurable uFun := by
  unfold uFun logProfile
  exact BFun_continuous.measurable.comp (Real.measurable_log.comp measurable_radius).neg

lemma measurable_gFun : Measurable gFun := by
  unfold gFun
  have ha : Measurable (fun x : ℝ × ℝ => aFun (uFun x)) :=
    aFun_contDiff.continuous.measurable.comp measurable_uFun
  have hden : Measurable (fun x : ℝ × ℝ => aFun (uFun x) * (x.1 ^ 2 + x.2 ^ 2)) :=
    ha.mul ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  exact (measurable_fst.neg.div hden).prodMk (measurable_snd.neg.div hden)

lemma measurableSet_disk : MeasurableSet disk :=
  measurableSet_lt measurable_radius measurable_const

lemma mul_neg_log_le_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : r * (-Real.log r) ≤ 1 := by
  have h1 : -Real.log r = Real.log (r⁻¹) := by rw [Real.log_inv]
  have h2 : Real.log (r⁻¹) ≤ r⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)
  have h3 : r * (-Real.log r) ≤ r * r⁻¹ := by
    rw [h1]
    nlinarith [hr0]
  rwa [mul_inv_cancel₀ hr0.ne'] at h3

lemma integrableOn_uFun : IntegrableOn uFun disk := by
  refine ⟨measurable_uFun.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_indicator measurableSet_disk]
  rw [← lintegral_comp_polarCoord_symm]
  have hle :
      (∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 • disk.indicator (fun x => (‖uFun x‖₊ : ℝ≥0∞)) (polarCoord.symm p)) ≤
      ∫⁻ _ in (Ioo (0 : ℝ) 1) ×ˢ (Ioo (-Real.pi) Real.pi), (1 : ℝ≥0∞) := by
    have hsub : (Ioo (0 : ℝ) 1) ×ˢ (Ioo (-Real.pi) Real.pi) ⊆ polarCoord.target := by
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      exact ⟨hr.1, hθ⟩
    calc
      (∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • disk.indicator (fun x => (‖uFun x‖₊ : ℝ≥0∞)) (polarCoord.symm p))
        ≤ ∫⁻ p in polarCoord.target,
            ((Ioo (0 : ℝ) 1) ×ˢ (Ioo (-Real.pi) Real.pi)).indicator (fun _ => (1 : ℝ≥0∞)) p := by
          refine setLIntegral_mono' polarCoord.open_target.measurableSet fun p hp => ?_
          rcases p with ⟨r, θ⟩
          have hr : 0 < r := hp.1
          have hrad : radius (polarCoord.symm (r, θ)) = r := radius_polarCoord_symm hr
          by_cases hr1 : r < 1
          · have hmem : (r, θ) ∈ (Ioo (0 : ℝ) 1) ×ˢ (Ioo (-Real.pi) Real.pi) := ⟨⟨hr, hr1⟩, hp.2⟩
            rw [indicator_of_mem hmem]
            have hdisk : polarCoord.symm (r, θ) ∈ disk := by
              change radius (polarCoord.symm (r, θ)) < 1
              rwa [hrad]
            rw [indicator_of_mem hdisk]
            have hlp : 0 ≤ logProfile r := by
              unfold logProfile
              linarith [Real.log_neg hr hr1]
            have hu : 0 ≤ uFun (polarCoord.symm (r, θ)) ∧
                uFun (polarCoord.symm (r, θ)) ≤ logProfile r := by
              unfold uFun
              rw [hrad]
              exact BFun_nonneg_le hlp
            have hnorm : ‖uFun (polarCoord.symm (r, θ))‖ ≤ -Real.log r := by
              rw [Real.norm_eq_abs, abs_of_nonneg hu.1]
              exact hu.2
            have hprod : r * ‖uFun (polarCoord.symm (r, θ))‖ ≤ 1 :=
              (mul_le_mul_of_nonneg_left hnorm hr.le).trans (mul_neg_log_le_one hr hr1)
            calc
              ENNReal.ofReal r • (‖uFun (polarCoord.symm (r, θ))‖₊ : ℝ≥0∞)
                = ENNReal.ofReal (r * ‖uFun (polarCoord.symm (r, θ))‖) := by
                  rw [smul_eq_mul, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm,
                    ← ENNReal.ofReal_mul hr.le]
              _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hprod
              _ = 1 := ENNReal.ofReal_one
          · have hndisk : polarCoord.symm (r, θ) ∉ disk := by
              change ¬ radius (polarCoord.symm (r, θ)) < 1
              rwa [hrad]
            rw [indicator_of_notMem hndisk, smul_zero]
            exact zero_le
      _ = ∫⁻ _ in (Ioo (0 : ℝ) 1) ×ˢ (Ioo (-Real.pi) Real.pi), (1 : ℝ≥0∞) := by
          rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
            Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Ioo),
            inter_eq_self_of_subset_left hsub]
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_const, one_mul, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma norm_gFun_le {x : ℝ × ℝ} (hx : 0 < radius x) : ‖gFun x‖ ≤ 1 / radius x := by
  have hsq : x.1 ^ 2 + x.2 ^ 2 = (radius x) ^ 2 := (radius_sq x).symm
  have ha : 1 ≤ aFun (uFun x) := (aFun_bounds (uFun x)).1
  have hden_pos : 0 < aFun (uFun x) * (x.1 ^ 2 + x.2 ^ 2) := by
    rw [hsq]
    exact mul_pos (by linarith) (sq_pos_of_pos hx)
  have hx1 : |x.1| ≤ radius x := by
    unfold radius
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hx2 : |x.2| ≤ radius x := by
    unfold radius
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rw [Prod.norm_def, max_le_iff]
  constructor
  · change |-(x.1) / (aFun (uFun x) * (x.1 ^ 2 + x.2 ^ 2))| ≤ 1 / radius x
    rw [abs_div, abs_neg, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos hx, hsq]
    nlinarith [abs_nonneg x.1, sq_nonneg (radius x)]
  · change |-(x.2) / (aFun (uFun x) * (x.1 ^ 2 + x.2 ^ 2))| ≤ 1 / radius x
    rw [abs_div, abs_neg, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos hx, hsq]
    nlinarith [abs_nonneg x.2, sq_nonneg (radius x)]

lemma integrableOn_gFun : IntegrableOn gFun disk := by
  refine ⟨measurable_gFun.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_indicator measurableSet_disk]
  rw [← lintegral_comp_polarCoord_symm]
  have hle :
      (∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 • disk.indicator (fun x => (‖gFun x‖₊ : ℝ≥0∞)) (polarCoord.symm p)) ≤
      ∫⁻ _ in (Ioo (0 : ℝ) 1) ×ˢ (Ioo (-Real.pi) Real.pi), (1 : ℝ≥0∞) := by
    have hsub : (Ioo (0 : ℝ) 1) ×ˢ (Ioo (-Real.pi) Real.pi) ⊆ polarCoord.target := by
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      exact ⟨hr.1, hθ⟩
    calc
      (∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • disk.indicator (fun x => (‖gFun x‖₊ : ℝ≥0∞)) (polarCoord.symm p))
        ≤ ∫⁻ p in polarCoord.target,
            ((Ioo (0 : ℝ) 1) ×ˢ (Ioo (-Real.pi) Real.pi)).indicator (fun _ => (1 : ℝ≥0∞)) p := by
          refine setLIntegral_mono' polarCoord.open_target.measurableSet fun p hp => ?_
          rcases p with ⟨r, θ⟩
          have hr : 0 < r := hp.1
          have hrad : radius (polarCoord.symm (r, θ)) = r := radius_polarCoord_symm hr
          by_cases hr1 : r < 1
          · have hmem : (r, θ) ∈ (Ioo (0 : ℝ) 1) ×ˢ (Ioo (-Real.pi) Real.pi) := ⟨⟨hr, hr1⟩, hp.2⟩
            rw [indicator_of_mem hmem]
            have hdisk : polarCoord.symm (r, θ) ∈ disk := by
              change radius (polarCoord.symm (r, θ)) < 1
              rwa [hrad]
            rw [indicator_of_mem hdisk]
            have hnorm : ‖gFun (polarCoord.symm (r, θ))‖ ≤ 1 / r := by
              have := norm_gFun_le (x := polarCoord.symm (r, θ)) (by rwa [hrad])
              rwa [hrad] at this
            have hprod : r * ‖gFun (polarCoord.symm (r, θ))‖ ≤ 1 := by
              calc r * ‖gFun (polarCoord.symm (r, θ))‖
                  ≤ r * (1 / r) := mul_le_mul_of_nonneg_left hnorm hr.le
                _ = 1 := by field_simp [hr.ne']
            calc
              ENNReal.ofReal r • (‖gFun (polarCoord.symm (r, θ))‖₊ : ℝ≥0∞)
                = ENNReal.ofReal (r * ‖gFun (polarCoord.symm (r, θ))‖) := by
                  rw [smul_eq_mul, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm,
                    ← ENNReal.ofReal_mul hr.le]
              _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hprod
              _ = 1 := ENNReal.ofReal_one
          · have hndisk : polarCoord.symm (r, θ) ∉ disk := by
              change ¬ radius (polarCoord.symm (r, θ)) < 1
              rwa [hrad]
            rw [indicator_of_notMem hndisk, smul_zero]
            exact zero_le
      _ = ∫⁻ _ in (Ioo (0 : ℝ) 1) ×ˢ (Ioo (-Real.pi) Real.pi), (1 : ℝ≥0∞) := by
          rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
            Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Ioo),
            inter_eq_self_of_subset_left hsub]
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_const, one_mul, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

-- Support helpers for test functions φ

lemma phi_eq_zero_of_notMem_disk {φ : ℝ × ℝ → ℝ} (hsupp : tsupport φ ⊆ disk)
    {x : ℝ × ℝ} (hx : x ∉ disk) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)

lemma fderiv_phi_eq_zero_of_notMem_disk {φ : ℝ × ℝ → ℝ} (hsupp : tsupport φ ⊆ disk)
    {x : ℝ × ℝ} (hx : x ∉ disk) : fderiv ℝ φ x = 0 := by
  have hmem : x ∈ (tsupport φ)ᶜ := fun h => hx (hsupp h)
  have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
  have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hmem] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [hev.fderiv_eq, fderiv_const_apply]

-- Partial derivatives of uFun along lines missing the origin

lemma hasDerivAt_uFun_fst {y : ℝ} (hy : y ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ => uFun (t, y)) (component false (gFun (x, y))) x := by
  have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * x) x := by
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact hpow.add_const (y ^ 2)
  have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + y ^ 2))
      ((2 * x) / (2 * Real.sqrt (x ^ 2 + y ^ 2))) x :=
    h1.sqrt hpos.ne'
  have h3 : HasDerivAt (fun t : ℝ => -Real.log (Real.sqrt (t ^ 2 + y ^ 2)))
      (-(x / (x ^ 2 + y ^ 2))) x := by
    refine ((h2.log (Real.sqrt_pos.mpr hpos).ne').neg).congr_deriv ?_
    have hsq : Real.sqrt (x ^ 2 + y ^ 2) * Real.sqrt (x ^ 2 + y ^ 2) = x ^ 2 + y ^ 2 :=
      Real.mul_self_sqrt hpos.le
    rw [div_div, mul_assoc (2 : ℝ), hsq]
    field_simp [hpos.ne']
  have h4 := (hasDerivAt_BFun (logProfile (radius (x, y)))).comp x h3
  refine h4.congr_deriv ?_
  have ha_ne : aFun (uFun (x, y)) ≠ 0 := by linarith [(aFun_bounds (uFun (x, y))).1]
  unfold uFun logProfile radius at ha_ne
  unfold component gFun uFun logProfile radius
  simp only [Bool.false_eq_true, ↓reduceIte]
  field_simp [ha_ne, hpos.ne']

lemma hasDerivAt_uFun_snd {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    HasDerivAt (fun t : ℝ => uFun (x, t)) (component true (gFun (x, y))) y := by
  have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * y) y := by
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    exact hpow.const_add (x ^ 2)
  have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (x ^ 2 + t ^ 2))
      ((2 * y) / (2 * Real.sqrt (x ^ 2 + y ^ 2))) y :=
    h1.sqrt hpos.ne'
  have h3 : HasDerivAt (fun t : ℝ => -Real.log (Real.sqrt (x ^ 2 + t ^ 2)))
      (-(y / (x ^ 2 + y ^ 2))) y := by
    refine ((h2.log (Real.sqrt_pos.mpr hpos).ne').neg).congr_deriv ?_
    have hsq : Real.sqrt (x ^ 2 + y ^ 2) * Real.sqrt (x ^ 2 + y ^ 2) = x ^ 2 + y ^ 2 :=
      Real.mul_self_sqrt hpos.le
    rw [div_div, mul_assoc (2 : ℝ), hsq]
    field_simp [hpos.ne']
  have h4 := (hasDerivAt_BFun (logProfile (radius (x, y)))).comp y h3
  refine h4.congr_deriv ?_
  have ha_ne : aFun (uFun (x, y)) ≠ 0 := by linarith [(aFun_bounds (uFun (x, y))).1]
  unfold uFun logProfile radius at ha_ne
  unfold component gFun uFun logProfile radius
  simp only [↓reduceIte]
  field_simp [ha_ne, hpos.ne']

lemma hasDerivAt_phi_fst {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => φ (t, y)) (fderiv ℝ φ (x, y) (axis false)) x := by
  have h1 : HasDerivAt (fun t : ℝ => (t, y)) (1, (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have h2 : HasFDerivAt φ (fderiv ℝ φ (x, y)) (x, y) :=
    (hφ.differentiable one_ne_zero (x, y)).hasFDerivAt
  rw [axis, if_neg Bool.false_ne_true]
  exact h2.comp_hasDerivAt x h1

lemma hasDerivAt_phi_snd {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => φ (x, t)) (fderiv ℝ φ (x, y) (axis true)) y := by
  have h1 : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have h2 : HasFDerivAt φ (fderiv ℝ φ (x, y)) (x, y) :=
    (hφ.differentiable one_ne_zero (x, y)).hasFDerivAt
  rw [axis, if_pos rfl]
  exact h2.comp_hasDerivAt y h1

lemma weak_grad (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hcomp : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ disk) (b : Bool) :
    (∫ x in disk, uFun x * fderiv ℝ φ x (axis b) + component b (gFun x) * φ x) = 0 := by
  set H : ℝ × ℝ → ℝ := fun x => uFun x * fderiv ℝ φ x (axis b) + component b (gFun x) * φ x
  have hH_zero : ∀ x ∉ disk, H x = 0 := fun x hx => by
    simp [H, phi_eq_zero_of_notMem_disk hsupp hx, fderiv_phi_eq_zero_of_notMem_disk hsupp hx]
  have hcont_phi : Continuous φ := hφ.continuous
  have hcont_dphi : Continuous (fun x => fderiv ℝ φ x (axis b)) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hbd_phi : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C := hcont_phi.bounded_above_of_compact_support hcomp
  have hcomp_dphi : HasCompactSupport (fun x => fderiv ℝ φ x (axis b)) := by
    refine HasCompactSupport.of_support_subset_isCompact hcomp fun x hx => ?_
    by_contra hnot
    have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
    have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hfd : fderiv ℝ φ x = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    exact hx (by simp [hfd])
  have hbd_dphi : ∃ C : ℝ, ∀ x, ‖fderiv ℝ φ x (axis b)‖ ≤ C :=
    hcont_dphi.bounded_above_of_compact_support hcomp_dphi
  have hIntOn : IntegrableOn H disk := by
    rcases hbd_dphi with ⟨C1, hC1⟩
    rcases hbd_phi with ⟨C2, hC2⟩
    have h1 : IntegrableOn (fun x => uFun x * fderiv ℝ φ x (axis b)) disk :=
      (integrableOn_uFun.bdd_mul hcont_dphi.aestronglyMeasurable
        (ae_of_all _ fun x => hC1 x)).congr (ae_of_all _ fun x => mul_comm _ _)
    have hg_comp : IntegrableOn (fun x => component b (gFun x)) disk := by
      cases b
      · exact integrableOn_gFun.fst
      · exact integrableOn_gFun.snd
    have h2 : IntegrableOn (fun x => component b (gFun x) * φ x) disk :=
      (hg_comp.bdd_mul hcont_phi.aestronglyMeasurable
        (ae_of_all _ fun x => hC2 x)).congr (ae_of_all _ fun x => mul_comm _ _)
    exact h1.add h2
  have hInt : Integrable H := by
    rw [← integrable_indicator_iff measurableSet_disk] at hIntOn
    refine hIntOn.congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ disk
    · exact indicator_of_mem hx H
    · rw [indicator_of_notMem hx, hH_zero x hx]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hH_zero]
  cases b
  · rw [Measure.volume_eq_prod, integral_prod_symm H hInt]
    refine integral_eq_zero_of_ae ?_
    have hae : ∀ᵐ y : ℝ, y ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hae] with y hy
    have hzero_out : ∀ x ∉ Ioc (-1 : ℝ) 1, H (x, y) = 0 := by
      intro x hx
      refine hH_zero (x, y) ?_
      change ¬ radius (x, y) < 1
      rw [not_lt]
      have hx1 : 1 ≤ |x| := by
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
        rcases hx with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      unfold radius
      have : (1 : ℝ) ^ 2 ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_abs x, sq_nonneg y]
      simpa using Real.sqrt_le_sqrt this
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t => uFun (t, y) * φ (t, y)) (H (x, y)) x := by
      intro x _
      have hd := (hasDerivAt_uFun_fst hy x).mul (hasDerivAt_phi_fst hφ x y)
      refine hd.congr_deriv ?_
      dsimp only [H]
      ring
    have hcont_line : Continuous (fun t => H (t, y)) := by
      have hu_cont : Continuous (fun t => uFun (t, y)) :=
        continuous_iff_continuousAt.mpr fun t => (hasDerivAt_uFun_fst hy t).continuousAt
      have hg_cont : Continuous (fun t => component false (gFun (t, y))) := by
        unfold component gFun
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ha_cont : Continuous (fun t => aFun (uFun (t, y))) :=
          aFun_contDiff.continuous.comp hu_cont
        refine continuous_id.neg.div (ha_cont.mul ((continuous_pow 2).add continuous_const)) ?_
        intro t
        have hpos : 0 < t ^ 2 + y ^ 2 := by positivity
        exact (mul_pos (by linarith [(aFun_bounds (uFun (t, y))).1]) hpos).ne'
      exact (hu_cont.mul (hcont_dphi.comp (continuous_id.prodMk continuous_const))).add
        (hg_cont.mul (hcont_phi.comp (continuous_id.prodMk continuous_const)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_line.intervalIntegrable (-1) 1)]
    have h1 : φ (1, y) = 0 := phi_eq_zero_of_notMem_disk hsupp (by
      change ¬ radius (1, y) < 1
      rw [not_lt]; unfold radius
      have : (1 : ℝ) ^ 2 ≤ 1 ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
      simpa using Real.sqrt_le_sqrt this)
    have h2 : φ (-1, y) = 0 := phi_eq_zero_of_notMem_disk hsupp (by
      change ¬ radius (-1, y) < 1
      rw [not_lt]; unfold radius
      have : (1 : ℝ) ^ 2 ≤ (-1 : ℝ) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
      simpa using Real.sqrt_le_sqrt this)
    simp [h1, h2]
  · rw [Measure.volume_eq_prod, integral_prod H hInt]
    refine integral_eq_zero_of_ae ?_
    have hae : ∀ᵐ x : ℝ, x ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hae] with x hx
    have hzero_out : ∀ y ∉ Ioc (-1 : ℝ) 1, H (x, y) = 0 := by
      intro y hy
      refine hH_zero (x, y) ?_
      change ¬ radius (x, y) < 1
      rw [not_lt]
      have hy1 : 1 ≤ |y| := by
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hy
        rcases hy with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      unfold radius
      have : (1 : ℝ) ^ 2 ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_abs y, sq_nonneg x]
      simpa using Real.sqrt_le_sqrt this
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hderiv : ∀ y ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t => uFun (x, t) * φ (x, t)) (H (x, y)) y := by
      intro y _
      have hd := (hasDerivAt_uFun_snd hx y).mul (hasDerivAt_phi_snd hφ x y)
      refine hd.congr_deriv ?_
      dsimp only [H]
      ring
    have hcont_line : Continuous (fun t => H (x, t)) := by
      have hu_cont : Continuous (fun t => uFun (x, t)) :=
        continuous_iff_continuousAt.mpr fun t => (hasDerivAt_uFun_snd hx t).continuousAt
      have hg_cont : Continuous (fun t => component true (gFun (x, t))) := by
        unfold component gFun
        simp only [↓reduceIte]
        have ha_cont : Continuous (fun t => aFun (uFun (x, t))) :=
          aFun_contDiff.continuous.comp hu_cont
        refine continuous_id.neg.div (ha_cont.mul (continuous_const.add (continuous_pow 2))) ?_
        intro t
        have hpos : 0 < x ^ 2 + t ^ 2 := by positivity
        exact (mul_pos (by linarith [(aFun_bounds (uFun (x, t))).1]) hpos).ne'
      exact (hu_cont.mul (hcont_dphi.comp (continuous_const.prodMk continuous_id))).add
        (hg_cont.mul (hcont_phi.comp (continuous_const.prodMk continuous_id)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_line.intervalIntegrable (-1) 1)]
    have h1 : φ (x, 1) = 0 := phi_eq_zero_of_notMem_disk hsupp (by
      change ¬ radius (x, 1) < 1
      rw [not_lt]; unfold radius
      have : (1 : ℝ) ^ 2 ≤ x ^ 2 + 1 ^ 2 := by nlinarith [sq_nonneg x]
      simpa using Real.sqrt_le_sqrt this)
    have h2 : φ (x, -1) = 0 := phi_eq_zero_of_notMem_disk hsupp (by
      change ¬ radius (x, -1) < 1
      rw [not_lt]; unfold radius
      have : (1 : ℝ) ^ 2 ≤ x ^ 2 + (-1 : ℝ) ^ 2 := by nlinarith [sq_nonneg x]
      simpa using Real.sqrt_le_sqrt this)
    simp [h1, h2]

-- Divergence equation via polar coordinates

lemma div_eq (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ disk) :
    (∫ x in disk, -aFun (uFun x) * fderiv ℝ φ x (gFun x)) = (-2 * Real.pi) * φ (0, 0) := by
  set F : ℝ × ℝ → ℝ := fun x => -aFun (uFun x) * fderiv ℝ φ x (gFun x)
  have hF_zero : ∀ x ∉ disk, F x = 0 := fun x hx => by
    simp [F, fderiv_phi_eq_zero_of_notMem_disk hsupp hx]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hF_zero,
    ← integral_comp_polarCoord_symm]
  set G : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
    (Real.cos p.2, Real.sin p.2)
  have hcongr : ∀ p ∈ polarCoord.target, p.1 • F (polarCoord.symm p) = G p := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    have hr' : 0 < r := hr
    simp only [smul_eq_mul, F, G, polarCoord_symm_apply]
    set x : ℝ × ℝ := (r * Real.cos θ, r * Real.sin θ)
    have ha_ne : aFun (uFun x) ≠ 0 := by linarith [(aFun_bounds (uFun x)).1]
    have hsq : x.1 ^ 2 + x.2 ^ 2 = r ^ 2 := by
      change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hg : gFun x = (-1 / (aFun (uFun x) * r)) • (Real.cos θ, Real.sin θ) := by
      unfold gFun
      rw [hsq]
      ext
      · simp only [Prod.smul_fst, smul_eq_mul]
        change -(r * Real.cos θ) / (aFun (uFun x) * r ^ 2) = (-1 / (aFun (uFun x) * r)) * Real.cos θ
        field_simp [ha_ne, hr'.ne']
      · simp only [Prod.smul_snd, smul_eq_mul]
        change -(r * Real.sin θ) / (aFun (uFun x) * r ^ 2) = (-1 / (aFun (uFun x) * r)) * Real.sin θ
        field_simp [ha_ne, hr'.ne']
    rw [hg, map_smul, smul_eq_mul]
    field_simp [ha_ne, hr'.ne']
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr]
  have hG_zero : ∀ p ∈ polarCoord.target \ ((Ioc (0 : ℝ) 1) ×ˢ (Ioo (-Real.pi) Real.pi)),
      G p = 0 := by
    rintro ⟨r, θ⟩ ⟨⟨hr, hθ⟩, hnot⟩
    have hr1 : ¬ r ≤ 1 := fun h => hnot ⟨⟨hr, h⟩, hθ⟩
    have hndisk : (r * Real.cos θ, r * Real.sin θ) ∉ disk := by
      change ¬ radius (polarCoord.symm (r, θ)) < 1
      rw [radius_polarCoord_symm hr]
      linarith
    simp [G, fderiv_phi_eq_zero_of_notMem_disk hsupp hndisk]
  have hsub : (Ioc (0 : ℝ) 1) ×ˢ (Ioo (-Real.pi) Real.pi) ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨hr.1, hθ⟩
  rw [setIntegral_eq_of_subset_of_ae_diff_eq_zero
    polarCoord.open_target.measurableSet.nullMeasurableSet hsub (ae_of_all _ hG_zero)]
  have hG_cont : Continuous G := by
    have h1 : Continuous (fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) := by
      fun_prop
    have h2 : Continuous (fun p : ℝ × ℝ => (Real.cos p.2, Real.sin p.2)) := by
      fun_prop
    exact ((hφ.continuous_fderiv one_ne_zero).comp h1).clm_apply h2
  have hG_int : IntegrableOn G ((Ioc (0 : ℝ) 1) ×ˢ (Ioo (-Real.pi) Real.pi)) := by
    have hcomp_box : IsCompact ((Icc (0 : ℝ) 1) ×ˢ (Icc (-Real.pi) Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    exact (hG_cont.continuousOn.integrableOn_compact hcomp_box).mono_set
      (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm G (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])]
  have hinner : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
      (∫ r in Ioc (0 : ℝ) 1, G (r, θ)) = -φ (0, 0) := by
    intro θ _
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => φ (t * Real.cos θ, t * Real.sin θ)) (G (r, θ)) r := by
      intro r _
      have h1 : HasDerivAt (fun t : ℝ => (t * Real.cos θ, t * Real.sin θ))
          (Real.cos θ, Real.sin θ) r := by
        simpa using ((hasDerivAt_id r).mul_const (Real.cos θ)).prodMk
          ((hasDerivAt_id r).mul_const (Real.sin θ))
      have h2 : HasFDerivAt φ (fderiv ℝ φ (r * Real.cos θ, r * Real.sin θ))
          (r * Real.cos θ, r * Real.sin θ) :=
        (hφ.differentiable one_ne_zero _).hasFDerivAt
      exact h2.comp_hasDerivAt r h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hG_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1)]
    have h1 : φ (1 * Real.cos θ, 1 * Real.sin θ) = 0 := phi_eq_zero_of_notMem_disk hsupp (by
      change ¬ radius (polarCoord.symm (1, θ)) < 1
      rw [radius_polarCoord_symm zero_lt_one]
      exact lt_irrefl 1)
    rw [h1]
    simp
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, setIntegral_const, smul_eq_mul,
    Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

-- Oscillation property

lemma oscillation (c M ε : ℝ) (hε : 0 < ε) :
    ∃ x : ℝ × ℝ,
      0 < radius x ∧ radius x < min ε 1 ∧
      logProfile (radius x) / 8 ≤ |uFun x - c * logProfile (radius x)| ∧
      M < |uFun x - c * logProfile (radius x)| := by
  have hmin_pos : 0 < min ε 1 := lt_min hε zero_lt_one
  set B : ℝ := max (max (-Real.log (min ε 1)) (4 * M)) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.log (B ^ 2 + 1) / (4 * Real.pi) + 1)
  by_cases hc : c ≤ 3 / 8
  · set θ : ℝ := 3 * Real.pi / 2 + 2 * Real.pi * n
    have hθ_pos : 0 < θ := by positivity
    have hexp_gt : B ^ 2 + 1 < Real.exp (2 * θ) := by
      have h1 : Real.log (B ^ 2 + 1) < 2 * θ := by
        have hpi : 0 < Real.pi := Real.pi_pos
        have h2 : Real.log (B ^ 2 + 1) < 4 * Real.pi * n := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi)).mp (by linarith : Real.log (B ^ 2 + 1) / (4 * Real.pi) < n)
          linarith
        dsimp [θ]
        linarith
      calc B ^ 2 + 1 = Real.exp (Real.log (B ^ 2 + 1)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp (2 * θ) := Real.exp_lt_exp.mpr h1
    set t : ℝ := Real.sqrt (Real.exp (2 * θ) - 1)
    have ht_gt_B : B < t := by
      have h1 : B ^ 2 < Real.exp (2 * θ) - 1 := by linarith
      calc B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB_pos.le).symm
        _ < Real.sqrt (Real.exp (2 * θ) - 1) := Real.sqrt_lt_sqrt (sq_nonneg B) h1
    have ht_pos : 0 < t := lt_trans hB_pos ht_gt_B
    have hs_eq : sFun t = -1 := by
      unfold sFun
      have hsq : 1 + t ^ 2 = Real.exp (2 * θ) := by
        have hnn : 0 ≤ Real.exp (2 * θ) - 1 := by nlinarith
        rw [Real.sq_sqrt hnn]
        ring
      rw [hsq, Real.log_exp]
      have harg : (1 / 2 : ℝ) * (2 * θ) = (Real.pi / 2 + Real.pi) + (n : ℕ) * (2 * Real.pi) := by
        dsimp [θ]; ring
      rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
    have hA_eq : AFun t = 2 * t := by
      unfold AFun
      rw [hs_eq]
      ring
    set r : ℝ := Real.exp (-AFun t)
    refine ⟨(r, 0), ?_, ?_, ?_, ?_⟩
    · have hrad : radius (r, 0) = r := by
        unfold radius
        simpa using Real.sqrt_sq (Real.exp_pos _).le
      rw [hrad]
      exact Real.exp_pos _
    · have hrad : radius (r, 0) = r := by
        unfold radius
        simpa using Real.sqrt_sq (Real.exp_pos _).le
      rw [hrad]
      have hgt : -Real.log (min ε 1) < AFun t := by
        rw [hA_eq]
        have hB1 : -Real.log (min ε 1) ≤ B := (le_max_left _ _).trans (le_max_left _ _)
        linarith
      calc Real.exp (-AFun t) < Real.exp (Real.log (min ε 1)) := Real.exp_lt_exp.mpr (by linarith)
        _ = min ε 1 := Real.exp_log hmin_pos
    · have hrad : radius (r, 0) = r := by
        unfold radius
        simpa using Real.sqrt_sq (Real.exp_pos _).le
      have hlp : logProfile (radius (r, 0)) = AFun t := by
        rw [hrad]; unfold logProfile; simp [r]
      have hu : uFun (r, 0) = t := by
        unfold uFun; rw [hlp, BFun_AFun]
      rw [hu, hlp, hA_eq]
      have hnn : 0 ≤ t - c * (2 * t) := by nlinarith
      rw [abs_of_nonneg hnn]
      nlinarith
    · have hrad : radius (r, 0) = r := by
        unfold radius
        simpa using Real.sqrt_sq (Real.exp_pos _).le
      have hlp : logProfile (radius (r, 0)) = AFun t := by
        rw [hrad]; unfold logProfile; simp [r]
      have hu : uFun (r, 0) = t := by
        unfold uFun; rw [hlp, BFun_AFun]
      rw [hu, hlp, hA_eq]
      have hnn : 0 ≤ t - c * (2 * t) := by nlinarith
      rw [abs_of_nonneg hnn]
      have hB2 : 4 * M ≤ B := (le_max_right _ _).trans (le_max_left _ _)
      nlinarith
  · push_neg at hc
    set θ : ℝ := Real.pi / 2 + 2 * Real.pi * n
    have hθ_pos : 0 < θ := by positivity
    have hexp_gt : B ^ 2 + 1 < Real.exp (2 * θ) := by
      have h1 : Real.log (B ^ 2 + 1) < 2 * θ := by
        have hpi : 0 < Real.pi := Real.pi_pos
        have h2 : Real.log (B ^ 2 + 1) < 4 * Real.pi * n := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi)).mp (by linarith : Real.log (B ^ 2 + 1) / (4 * Real.pi) < n)
          linarith
        dsimp [θ]
        linarith
      calc B ^ 2 + 1 = Real.exp (Real.log (B ^ 2 + 1)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp (2 * θ) := Real.exp_lt_exp.mpr h1
    set t : ℝ := Real.sqrt (Real.exp (2 * θ) - 1)
    have ht_gt_B : B < t := by
      have h1 : B ^ 2 < Real.exp (2 * θ) - 1 := by linarith
      calc B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB_pos.le).symm
        _ < Real.sqrt (Real.exp (2 * θ) - 1) := Real.sqrt_lt_sqrt (sq_nonneg B) h1
    have ht_pos : 0 < t := lt_trans hB_pos ht_gt_B
    have hs_eq : sFun t = 1 := by
      unfold sFun
      have hsq : 1 + t ^ 2 = Real.exp (2 * θ) := by
        have hnn : 0 ≤ Real.exp (2 * θ) - 1 := by nlinarith
        rw [Real.sq_sqrt hnn]
        ring
      rw [hsq, Real.log_exp]
      have harg : (1 / 2 : ℝ) * (2 * θ) = Real.pi / 2 + (n : ℕ) * (2 * Real.pi) := by
        dsimp [θ]; ring
      rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have hA_eq : AFun t = 4 * t := by
      unfold AFun
      rw [hs_eq]
      ring
    set r : ℝ := Real.exp (-AFun t)
    refine ⟨(r, 0), ?_, ?_, ?_, ?_⟩
    · have hrad : radius (r, 0) = r := by
        unfold radius
        simpa using Real.sqrt_sq (Real.exp_pos _).le
      rw [hrad]
      exact Real.exp_pos _
    · have hrad : radius (r, 0) = r := by
        unfold radius
        simpa using Real.sqrt_sq (Real.exp_pos _).le
      rw [hrad]
      have hgt : -Real.log (min ε 1) < AFun t := by
        rw [hA_eq]
        have hB1 : -Real.log (min ε 1) ≤ B := (le_max_left _ _).trans (le_max_left _ _)
        linarith
      calc Real.exp (-AFun t) < Real.exp (Real.log (min ε 1)) := Real.exp_lt_exp.mpr (by linarith)
        _ = min ε 1 := Real.exp_log hmin_pos
    · have hrad : radius (r, 0) = r := by
        unfold radius
        simpa using Real.sqrt_sq (Real.exp_pos _).le
      have hlp : logProfile (radius (r, 0)) = AFun t := by
        rw [hrad]; unfold logProfile; simp [r]
      have hu : uFun (r, 0) = t := by
        unfold uFun; rw [hlp, BFun_AFun]
      rw [hu, hlp, hA_eq]
      have hnp : t - c * (4 * t) ≤ 0 := by nlinarith
      rw [abs_of_nonpos hnp]
      nlinarith
    · have hrad : radius (r, 0) = r := by
        unfold radius
        simpa using Real.sqrt_sq (Real.exp_pos _).le
      have hlp : logProfile (radius (r, 0)) = AFun t := by
        rw [hrad]; unfold logProfile; simp [r]
      have hu : uFun (r, 0) = t := by
        unfold uFun; rw [hlp, BFun_AFun]
      rw [hu, hlp, hA_eq]
      have hnp : t - c * (4 * t) ≤ 0 := by nlinarith
      rw [abs_of_nonpos hnp]
      have hB2 : 4 * M ≤ B := (le_max_right _ _).trans (le_max_left _ _)
      nlinarith

end OMA.P_mo_89292

theorem OMA.solution : type_of% @OMA.S_mo_89292.main := by
  refine ⟨OMA.P_mo_89292.aFun, OMA.P_mo_89292.uFun, OMA.P_mo_89292.gFun,
    OMA.P_mo_89292.aFun_contDiff,
    OMA.P_mo_89292.aFun_iteratedDeriv_bounded,
    OMA.P_mo_89292.aFun_bounds,
    OMA.P_mo_89292.integrableOn_uFun,
    OMA.P_mo_89292.integrableOn_gFun,
    OMA.P_mo_89292.weak_grad,
    fun φ hφ _ hsupp => OMA.P_mo_89292.div_eq φ hφ hsupp,
    OMA.P_mo_89292.oscillation⟩
