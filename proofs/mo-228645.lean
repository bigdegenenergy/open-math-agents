import OMAStatements.S_mo_228645

open OMA.S_mo_228645
open MeasureTheory Set
open scoped unitInterval InnerProductSpace ContDiff
open Topology

namespace OMA.P_mo_228645

noncomputable section

variable {n : ℕ}

def scaleCurve (f : C(I, ℝ)) : E n →L[ℝ] C(I, E n) :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun t => f t • x, by fun_prop⟩
      map_add' := fun x y => ContinuousMap.ext fun t => smul_add (f t) x y
      map_smul' := fun s x => ContinuousMap.ext fun t => smul_comm (f t) s x }
    ‖f‖ fun x => (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
      fun t => by
        change ‖f t • x‖ ≤ ‖f‖ * ‖x‖
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f t) (norm_nonneg _)

def cosine : C(I, ℝ) := ⟨fun t => Real.cos (angle t), by unfold angle; fun_prop⟩
def sine : C(I, ℝ) := ⟨fun t => Real.sin (angle t), by unfold angle; fun_prop⟩
def dCosine : C(I, ℝ) :=
  ⟨fun t => -(2 * Real.pi) * Real.sin (angle t), by unfold angle; fun_prop⟩
def dSine : C(I, ℝ) :=
  ⟨fun t => (2 * Real.pi) * Real.cos (angle t), by unfold angle; fun_prop⟩

lemma harmonic_eq (p : Triple n) : harmonic p.1 p.2.1 p.2.2 =
    (scaleCurve (ContinuousMap.const I 1) p.1 + scaleCurve cosine p.2.1 +
        scaleCurve sine p.2.2,
      ContinuousMap.toLp 2 (volume : Measure I) ℝ
        (scaleCurve dCosine p.2.1 + scaleCurve dSine p.2.2)) := by
  apply Prod.ext
  · apply ContinuousMap.ext
    intro t
    change wave p.1 p.2.1 p.2.2 t = (1 : ℝ) • p.1 +
      Real.cos (angle t) • p.2.1 + Real.sin (angle t) • p.2.2
    rw [one_smul, wave]
  · rfl

lemma smooth_harmonic : ContDiff ℝ ∞ (fun p : Triple n => harmonic p.1 p.2.1 p.2.2) := by
  simp_rw [harmonic_eq]
  fun_prop

def regular (n : ℕ) : Set (Triple n) := {p | halfDiff p.1 p.2.2 ≠ 0}

lemma open_regular : IsOpen (regular n) := by
  have h : Continuous (fun p : Triple n => halfDiff p.1 p.2.2) := by unfold halfDiff; fun_prop
  exact isOpen_compl_singleton.preimage h

lemma smooth_circle : ContDiffOn ℝ ∞ (circle : Triple n → Graph n) (regular n) := by
  have hm : ContDiff ℝ ∞ (fun p : Triple n => OMA.S_mo_228645.midpoint p.1 p.2.2) := by
    unfold OMA.S_mo_228645.midpoint
    fun_prop
  have hd : ContDiff ℝ ∞ (fun p : Triple n => halfDiff p.1 p.2.2) := by
    unfold halfDiff
    fun_prop
  have hr := hd.contDiffOn.norm (𝕜 := ℝ) (s := regular n) (fun _ h => h)
  have hv : ContDiff ℝ ∞ (fun p : Triple n => p.2.1) := by fun_prop
  exact smooth_harmonic.comp_contDiffOn
    (hm.contDiffOn.prodMk (hd.contDiffOn.prodMk (hr.smul hv.contDiffOn)))

def half : I := ⟨1 / 2, by constructor <;> norm_num⟩
def quarter : I := ⟨1 / 4, by constructor <;> norm_num⟩

lemma eval_zero (c a b : E n) : (harmonic c a b).1 0 = c + a := by
  change wave c a b 0 = _
  simp [wave, angle]

lemma eval_one (c a b : E n) : (harmonic c a b).1 1 = c + a := by
  change wave c a b 1 = _
  simp [wave, angle]

lemma eval_half (c a b : E n) : (harmonic c a b).1 half = c - a := by
  have ht : angle (half : ℝ) = Real.pi := by change (2 * Real.pi) * (1 / 2) = _; ring
  change wave c a b half = _
  simp [wave, ht, sub_eq_add_neg]

lemma eval_quarter (c a b : E n) : (harmonic c a b).1 quarter = c + b := by
  have ht : angle (quarter : ℝ) = Real.pi / 2 := by change (2 * Real.pi) * (1 / 4) = _; ring
  change wave c a b quarter = _
  simp [wave, ht]

lemma circle_zero (p : Triple n) : (circle p).1 0 = p.1 := by
  rw [circle, eval_zero, OMA.S_mo_228645.midpoint, halfDiff]
  module

lemma circle_half (p : Triple n) : (circle p).1 half = p.2.2 := by
  rw [circle, eval_half, OMA.S_mo_228645.midpoint, halfDiff]
  module

def sample (t : I) (z : Graph n) : E n := ContinuousMap.evalCLM ℝ t z.1

lemma smooth_sample (t : I) : ContDiff ℝ ∞ (sample t : Graph n → E n) :=
  (ContinuousMap.evalCLM ℝ t : C(I, E n) →L[ℝ] E n).contDiff.comp contDiff_fst

def sampleRegular (n : ℕ) : Set (Graph n) :=
  {z | halfDiff (sample 0 z) (sample half z) ≠ 0}

def recover (z : Graph n) : Triple n :=
  (sample 0 z,
    ‖halfDiff (sample 0 z) (sample half z)‖⁻¹ •
      (sample quarter z - OMA.S_mo_228645.midpoint (sample 0 z) (sample half z)), sample half z)

lemma open_sampleRegular : IsOpen (sampleRegular n) := by
  have h0 := (smooth_sample (n := n) 0).continuous
  have h1 := (smooth_sample (n := n) half).continuous
  have hc : Continuous (fun _ : Graph n => (1 / 2 : ℝ)) := continuous_const
  exact isOpen_compl_singleton.preimage (hc.smul (h0.sub h1))

lemma smooth_recover : ContDiffOn ℝ ∞ (recover : Graph n → Triple n) (sampleRegular n) := by
  have h0 := smooth_sample (n := n) 0
  have h1 := smooth_sample (n := n) half
  have hd := (h0.sub h1).const_smul (1 / 2 : ℝ)
  have hm := (h0.add h1).const_smul (1 / 2 : ℝ)
  have hr : ContDiffOn ℝ ∞ (fun z : Graph n => ‖halfDiff (sample 0 z) (sample half z)‖)
      (sampleRegular n) := hd.contDiffOn.norm (𝕜 := ℝ) (fun _ h => h)
  have hi := hr.inv (fun _ h => norm_ne_zero_iff.mpr h)
  exact h0.contDiffOn.prodMk ((hi.smul ((smooth_sample quarter).sub hm).contDiffOn).prodMk
    h1.contDiffOn)

lemma samples_regular (p : Triple n) (hp : p ∈ regular n) : circle p ∈ sampleRegular n := by
  change halfDiff ((circle p).1 0) ((circle p).1 half) ≠ 0
  rwa [circle_zero, circle_half]

lemma recover_circle (p : Triple n) (hp : p ∈ regular n) : recover (circle p) = p := by
  unfold recover
  change ((circle p).1 0, ‖halfDiff ((circle p).1 0) ((circle p).1 half)‖⁻¹ •
    ((circle p).1 quarter - OMA.S_mo_228645.midpoint ((circle p).1 0) ((circle p).1 half)),
    (circle p).1 half) = p
  rw [circle_zero, circle_half]
  have hq := eval_quarter (OMA.S_mo_228645.midpoint p.1 p.2.2) (halfDiff p.1 p.2.2)
    (‖halfDiff p.1 p.2.2‖ • p.2.1)
  change (circle p).1 quarter = _ at hq
  rw [hq, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp), one_smul]

lemma embedding_circle : IsEmbedding (fun p : (domain n ∩ regular n : Set (Triple n)) =>
    circle p.val) := by
  let f : (domain n ∩ regular n : Set (Triple n)) → sampleRegular n :=
    fun p => ⟨circle p.val, samples_regular p.val p.property.2⟩
  have hf : Continuous f := Continuous.subtype_mk
    (smooth_circle.continuousOn.comp_continuous continuous_subtype_val (fun p => p.property.2)) _
  have hg : Continuous (fun z : sampleRegular n => recover z.val) :=
    smooth_recover.continuousOn.domRestrict
  have hgf : (fun z : sampleRegular n => recover z.val) ∘ f = Subtype.val := by
    funext p
    exact recover_circle p.val p.property.2
  have he : IsEmbedding f := IsEmbedding.of_comp hf hg (by
    rw [hgf]
    exact IsEmbedding.subtypeVal)
  exact IsEmbedding.subtypeVal.comp he

lemma wave_derivative (c a b : E n) (t : ℝ) :
    HasDerivAt (wave c a b) (velocity a b t) t := by
  have h : HasDerivAt angle (2 * Real.pi) t := by
    exact hasDerivAt_const_mul (x := t) (2 * Real.pi)
  rw [velocity, show -(2 * Real.pi) * Real.sin (angle t) =
      -Real.sin (angle t) * (2 * Real.pi) by ring,
    mul_comm (2 * Real.pi) (Real.cos (angle t))]
  exact ((h.cos.smul_const a).const_add c).add (h.sin.smul_const b)

lemma harmonic_primitive (c a b : E n) (t : I) :
    (harmonic c a b).1 t - (harmonic c a b).1 0 =
      ∫ u in {u : I | (u : ℝ) ∈ Ioc 0 (t : ℝ)}, (harmonic c a b).2 u := by
  let D : C(I, E n) := ⟨fun u => velocity a b u, by unfold velocity angle; fun_prop⟩
  let A := Ioc (0 : ℝ) (t : ℝ)
  have hA : MeasurableSet A := measurableSet_Ioc
  have hsub : A ⊆ unitInterval := fun y hy => ⟨hy.1.le, hy.2.trans t.property.2⟩
  change wave c a b t - wave c a b 0 =
    ∫ u in ((↑) : I → ℝ) ⁻¹' A, (ContinuousMap.toLp 2 (volume : Measure I) ℝ D) u
  rw [setIntegral_congr_ae (hA.preimage measurable_subtype_coe)
    ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (volume : Measure I) D).mono fun _ h _ => h)]
  rw [← integral_indicator (hA.preimage measurable_subtype_coe)]
  change wave c a b t - wave c a b 0 = ∫ u : I, A.indicator (velocity a b) u
  rw [unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe,
    integral_indicator hA, Measure.restrict_restrict hA, inter_eq_left.mpr hsub]
  have hcont : Continuous (velocity a b) := by unfold velocity angle; fun_prop
  rw [← intervalIntegral.integral_of_le t.property.1]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => wave_derivative c a b u)
    (hcont.intervalIntegrable _ _)).symm

lemma wave_unit (c a b : E n) (hca : ⟪c, a⟫_ℝ = 0) (hcb : ⟪c, b⟫_ℝ = 0)
    (hab : ⟪a, b⟫_ℝ = 0) (hb : ‖b‖ = ‖a‖) (hr : ‖c‖ ^ 2 + ‖a‖ ^ 2 = 1) (t : ℝ) :
    ‖wave c a b t‖ = 1 := by
  have hsq : ‖wave c a b t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [wave, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm c a, real_inner_comm c b, real_inner_comm a b, hca, hcb, hab, mul_zero,
      add_zero, zero_add, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hb]
    linear_combination hr + ‖a‖ ^ 2 * (Real.sin_sq_add_cos_sq (angle t))
  nlinarith [norm_nonneg (wave c a b t)]

lemma circle_loops : MapsTo circle (domain n) (freeLoops n) := by
  intro p hp
  rcases p with ⟨x, v, y⟩
  change ‖x‖ = 1 ∧ ‖v‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, v⟫_ℝ = 0 ∧ ⟪y, v⟫_ℝ = 0 at hp
  rcases hp with ⟨hx, hv, hy, hxv, hyv⟩
  let c := OMA.S_mo_228645.midpoint x y
  let a := halfDiff x y
  let b := ‖a‖ • v
  change harmonic c a b ∈ freeLoops n
  refine ⟨(eval_zero c a b).trans (eval_one c a b).symm, ?_, harmonic_primitive c a b⟩
  have hca : ⟪c, a⟫_ℝ = 0 := by
    simp [c, a, OMA.S_mo_228645.midpoint, halfDiff, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_sub_right, real_inner_comm x y, hx, hy]
    ring
  have hcb : ⟪c, b⟫_ℝ = 0 := by
    simp [b, c, OMA.S_mo_228645.midpoint, inner_add_left, real_inner_smul_right, real_inner_smul_left, hxv, hyv]
  have hab : ⟪a, b⟫_ℝ = 0 := by
    simp [b, a, halfDiff, inner_sub_left, real_inner_smul_right, real_inner_smul_left, hxv, hyv]
  have hb : ‖b‖ = ‖a‖ := by simp [b, norm_smul, hv]
  have hr : ‖c‖ ^ 2 + ‖a‖ ^ 2 = 1 := by
    simp only [c, a, OMA.S_mo_228645.midpoint, halfDiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg
      (show (0 : ℝ) ≤ 1 / 2 by norm_num), mul_pow, norm_add_sq_real, norm_sub_sq_real, hx, hy]
    ring
  exact fun t => wave_unit c a b hca hcb hab hb hr t

lemma halfDiff_antipodal (x : E n) : halfDiff x (-x) = x := by
  unfold halfDiff
  module

lemma midpoint_antipodal (x : E n) : OMA.S_mo_228645.midpoint x (-x) = 0 := by simp [OMA.S_mo_228645.midpoint]

lemma regular_of_critical {p : Triple n} (hp : circle p ∈ critical n) : p ∈ regular n := by
  obtain ⟨x, v, hx, _, _, h⟩ := hp
  have hx' := congrArg (fun z : Graph n => z.1 0) h
  have hy' := congrArg (fun z : Graph n => z.1 half) h
  simp only [circle_zero, eval_zero, zero_add] at hx'
  simp only [circle_half, eval_half, zero_sub] at hy'
  change halfDiff p.1 p.2.2 ≠ 0
  rw [hx', hy', halfDiff_antipodal]
  exact norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)

lemma circle_critical_bijOn :
    BijOn circle (domain n ∩ circle ⁻¹' critical n) (critical n) := by
  refine ⟨fun _ hp => hp.2, ?_, ?_⟩
  · intro p hp q hq h
    rw [← recover_circle p (regular_of_critical hp.2), h,
      recover_circle q (regular_of_critical hq.2)]
  · rintro z ⟨x, v, hx, hv, hxv, rfl⟩
    have heq : circle (x, v, -x) = harmonic 0 x v := by
      change harmonic (OMA.S_mo_228645.midpoint x (-x)) (halfDiff x (-x))
        (‖halfDiff x (-x)‖ • v) = _
      rw [midpoint_antipodal, halfDiff_antipodal, hx, one_smul]
    refine ⟨(x, v, -x), ⟨?_, ?_⟩, heq⟩
    · exact ⟨hx, hv, by simpa using hx, hxv, by simp [hxv]⟩
    · exact ⟨x, v, hx, hv, hxv, heq⟩

end

end OMA.P_mo_228645

open OMA.P_mo_228645 in
theorem OMA.solution : type_of% @OMA.S_mo_228645.main := by
  intro n _
  exact ⟨circle_loops, regular n, sampleRegular n, recover, open_regular, open_sampleRegular,
    fun _ h => regular_of_critical h.2, fun p h => samples_regular p h.2, smooth_circle,
    smooth_recover, fun p h => recover_circle p h.2, embedding_circle, circle_critical_bijOn⟩
