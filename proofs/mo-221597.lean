import OMAStatements.S_mo_221597

open MeasureTheory Set OMA.S_mo_221597

namespace OMA.P_mo_221597

lemma segment_lower (x : ℝ) : 1 / 2 ≤ segmentComplement (Real.arcsin x) := by
  unfold segmentComplement
  linarith [Real.arcsin_le_pi_div_two x, Real.neg_one_le_sin (2 * Real.arcsin x),
    Real.pi_gt_three]

lemma segment_lt_reflected {a : ℝ} (ha : 0 < a) :
    segmentComplement a < segmentComplement (-a) := by
  have h := Real.sin_lt (show 0 < 2 * a by positivity)
  simp only [segmentComplement, mul_neg, Real.sin_neg]
  linarith

lemma ratio_bound {a b t : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) (ht : 0 ≤ t) :
    |t / (a + t ^ 2 * b) ^ 2| ≤ 4 * (1 + t ^ 2)⁻¹ := by
  have hs : 0 < 1 + t ^ 2 := by positivity
  have hk : (1 + t ^ 2) / 2 ≤ a + t ^ 2 * b := by
    linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg t)]
  have hkpos : 0 < a + t ^ 2 * b := by linarith
  have ht' : t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hsq := pow_le_pow_left₀ (show 0 ≤ (1 + t ^ 2) / 2 by positivity) hk 2
  rw [abs_of_nonneg (div_nonneg ht (sq_nonneg _)), ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (sq_pos_of_pos hkpos) hs).2
  calc
    t * (1 + t ^ 2) ≤ (1 + t ^ 2) * (1 + t ^ 2) :=
      mul_le_mul_of_nonneg_right ht' hs.le
    _ = 4 * ((1 + t ^ 2) / 2) ^ 2 := by ring
    _ ≤ 4 * (a + t ^ 2 * b) ^ 2 := by gcongr

lemma kernel_measurable (corrected : Bool) : Measurable (kernel corrected) := by
  cases corrected <;> unfold kernel separation segmentComplement <;> dsimp <;> fun_prop

lemma kernel_integrable_wide (corrected : Bool) :
    IntegrableOn (kernel corrected) wideRegion := by
  have hang : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (Real.pi / 2) (3 * Real.pi / 2)) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hrad : IntegrableOn (fun t : ℝ => 4 * (1 + t ^ 2)⁻¹) (Ioi (0 : ℝ)) :=
    (integrable_inv_one_add_sq.const_mul 4).integrableOn
  have hprod := Integrable.mul_prod hang hrad
  rw [Measure.prod_restrict] at hprod
  have hdom : IntegrableOn (fun p : ℝ × ℝ => 4 * (1 + p.2 ^ 2)⁻¹) wideRegion := by
    change Integrable (fun p : ℝ × ℝ => 4 * (1 + p.2 ^ 2)⁻¹)
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict wideRegion)
    simpa only [wideRegion, one_mul] using hprod
  apply Integrable.mono hdom (kernel_measurable corrected).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi :
      MeasurableSet wideRegion)] with p hp
  have ht : 0 < p.2 := hp.2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 4 * (1 + p.2 ^ 2)⁻¹)]
  unfold kernel
  exact ratio_bound (segment_lower _) (segment_lower _) ht.le

lemma kernel_eq_of_sin_nonneg {p : ℝ × ℝ} (ht : 0 ≤ p.2) (hs : 0 ≤ Real.sin p.1) :
    kernel false p = kernel true p := by
  have hsep : 0 ≤ separation p.1 p.2 := Real.sqrt_nonneg _
  have hu : 0 ≤ p.2 * Real.sin p.1 / separation p.1 p.2 :=
    div_nonneg (mul_nonneg ht hs) hsep
  have hv : 0 ≤ Real.sin p.1 / separation p.1 p.2 := div_nonneg hs hsep
  simp [kernel, abs_of_nonneg hu, abs_of_nonneg hv]

lemma kernel_lt_of_pi_lt {p : ℝ × ℝ} (hp : p ∈ wideRegion) (hθ : Real.pi < p.1) :
    kernel false p < kernel true p := by
  have ht : 0 < p.2 := hp.2
  have hupper : p.1 < 3 * Real.pi / 2 := hp.1.2
  have hcos : Real.cos p.1 ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
  have hsep : 0 < separation p.1 p.2 := by
    apply Real.sqrt_pos.2
    have hmul := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * p.2 by positivity) hcos
    linarith [sq_nonneg p.2]
  have hsin : Real.sin p.1 < 0 := by
    have hpos : 0 < Real.sin (p.1 - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    rw [show p.1 = (p.1 - Real.pi) + Real.pi by ring, Real.sin_add_pi]
    exact neg_neg_of_pos hpos
  let u := p.2 * Real.sin p.1 / separation p.1 p.2
  let v := Real.sin p.1 / separation p.1 p.2
  have hu : u < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht hsin) hsep
  have hv : v < 0 := div_neg_of_neg_of_pos hsin hsep
  have hf (x : ℝ) (hx : x < 0) :
      segmentComplement (Real.arcsin |x|) < segmentComplement (Real.arcsin x) := by
    have hx' : 0 < Real.arcsin (-x) := Real.arcsin_pos.mpr (neg_pos.mpr hx)
    simpa only [abs_of_neg hx, Real.arcsin_neg, neg_neg] using segment_lt_reflected hx'
  change p.2 / (segmentComplement (Real.arcsin u) + p.2 ^ 2 *
    segmentComplement (Real.arcsin v)) ^ 2 <
    p.2 / (segmentComplement (Real.arcsin |u|) + p.2 ^ 2 *
      segmentComplement (Real.arcsin |v|)) ^ 2
  have hleft : 0 < segmentComplement (Real.arcsin |u|) + p.2 ^ 2 *
      segmentComplement (Real.arcsin |v|) := by
    have hb : 0 ≤ segmentComplement (Real.arcsin |v|) := by linarith [segment_lower |v|]
    linarith [segment_lower |u|, mul_nonneg (sq_nonneg p.2) hb]
  apply div_lt_div_of_pos_left ht (sq_pos_of_pos hleft)
  apply pow_lt_pow_left₀ _ hleft.le (by decide : (2 : ℕ) ≠ 0)
  exact add_lt_add_of_lt_of_le (hf u hu)
    (mul_le_mul_of_nonneg_left (hf v hv).le (sq_nonneg _))

lemma acute_integrals_eq :
    (∫ p in acuteRegion, kernel false p) = (∫ p in acuteRegion, kernel true p) := by
  have hm : MeasurableSet acuteRegion :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_lt (by fun_prop) measurable_snd).inter
        (measurableSet_lt measurable_snd (by fun_prop)))
  apply setIntegral_congr_fun hm
  intro p hp
  have hθ0 : 0 ≤ p.1 := by linarith [Real.pi_pos, hp.1.1]
  have hθπ : p.1 ≤ Real.pi := by linarith [Real.pi_pos, hp.1.2]
  have hc := Real.cos_pos_of_mem_Ioo (x := p.1) ⟨by linarith [Real.pi_pos], hp.1.2⟩
  have ht : 0 ≤ p.2 := by linarith [hp.2.1]
  exact kernel_eq_of_sin_nonneg ht (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ)

lemma wide_integrals_lt :
    (∫ p in wideRegion, kernel false p) < (∫ p in wideRegion, kernel true p) := by
  have hdiff := (kernel_integrable_wide true).sub (kernel_integrable_wide false)
  have hnon : 0 ≤ᵐ[volume.restrict wideRegion] fun p => kernel true p - kernel false p := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi :
        MeasurableSet wideRegion)] with p hp
    by_cases hθ : Real.pi < p.1
    · exact sub_nonneg.mpr (kernel_lt_of_pi_lt hp hθ).le
    · have hθ0 : 0 ≤ p.1 := by linarith [hp.1.1, Real.pi_pos]
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (le_of_not_gt hθ)
      exact sub_nonneg.mpr (kernel_eq_of_sin_nonneg hp.2.le hs).le
  let lowerHalf := Ioo Real.pi (3 * Real.pi / 2) ×ˢ Ioi (0 : ℝ)
  have hopen : IsOpen lowerHalf := isOpen_Ioo.prod isOpen_Ioi
  have hsub : lowerHalf ⊆ wideRegion := by
    intro p hp
    refine ⟨⟨?_, hp.1.2⟩, hp.2⟩
    linarith [hp.1.1, Real.pi_pos]
  have hmeas : 0 < volume lowerHalf := by
    apply hopen.measure_pos (volume : Measure (ℝ × ℝ))
    exact ⟨(5 * Real.pi / 4, 1), ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      by norm_num⟩
  have hsupp : lowerHalf ⊆ Function.support (fun p => kernel true p - kernel false p) := by
    intro p hp
    exact (sub_pos.mpr (kernel_lt_of_pi_lt (hsub hp) hp.1.1)).ne'
  have hpos : 0 < ∫ p in wideRegion, (kernel true p - kernel false p) := by
    apply (integral_pos_iff_support_of_nonneg_ae hnon hdiff).2
    refine lt_of_lt_of_le ?_ (measure_mono hsupp)
    rwa [Measure.restrict_apply hopen.measurableSet, inter_eq_left.mpr hsub]
  rw [integral_sub (kernel_integrable_wide true) (kernel_integrable_wide false)] at hpos
  exact sub_pos.mp hpos

end OMA.P_mo_221597

theorem OMA.solution : type_of% @OMA.S_mo_221597.main := by
  refine ⟨OMA.P_mo_221597.acute_integrals_eq, ?_, ?_⟩
  · unfold twoPoint
    rw [OMA.P_mo_221597.acute_integrals_eq]
    exact add_lt_add_left
      (mul_lt_mul_of_pos_left OMA.P_mo_221597.wide_integrals_lt Real.pi_pos) _
  · intro a b c d ha hb hc hd
    exact lt_of_le_of_lt
      (show a + 3 * b + 3 * c ≤ 0.031580173 by
        linarith [(abs_le.mp ha).2, (abs_le.mp hb).2, (abs_le.mp hc).2])
      (show 0.031580173 < d by linarith [(abs_le.mp hd).1])
