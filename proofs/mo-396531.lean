import OMAStatements.S_mo_396531

open OMA.S_mo_396531
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_396531

lemma line_mem_strip (t : ℝ) : line t ∈ strip := by
  simp only [strip, line, mem_setOf_eq]
  norm_num

lemma strip_ne_one {z : ℂ} (hz : z ∈ strip) : z ≠ 1 := by
  intro h
  rw [h] at hz
  simp [strip] at hz

lemma line_ne_one (t : ℝ) : line t ≠ 1 :=
  strip_ne_one (line_mem_strip t)

lemma isOpen_strip : IsOpen strip := by
  have h : strip = Complex.re ⁻¹' Ioo 0 1 := by
    ext z
    simp [strip]
  rw [h]
  exact isOpen_Ioo.preimage Complex.continuous_re

lemma convex_strip : Convex ℝ strip := by
  intro x hx y hy a b ha hb hab
  simp only [strip, mem_setOf_eq] at hx hy ⊢
  simp only [Complex.add_re, Complex.real_smul, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  constructor <;> rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith

lemma isPreconnected_strip : IsPreconnected strip :=
  convex_strip.isPreconnected

lemma isOpen_window (T θ y : ℝ) : IsOpen (window T θ y) :=
  isOpen_Ioo

lemma window_nonempty {T θ y : ℝ} (hT : 1 < T) : (window T θ y).Nonempty := by
  have hlog : 0 < Real.log T := Real.log_pos hT
  have hpow : 0 < (Real.log T) ^ θ := Real.rpow_pos_of_pos hlog θ
  refine ⟨y, ?_⟩
  simp only [window, mem_Ioo]
  constructor <;> linarith

lemma continuous_line : Continuous line := by
  have h : line = fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I := by
    ext t
    apply Complex.ext <;> simp [line]
  rw [h]
  fun_prop

lemma continuous_riemannZeta_line : Continuous (fun t : ℝ => riemannZeta (line t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hd : DifferentiableAt ℂ riemannZeta (line t) :=
    differentiableAt_riemannZeta (line_ne_one t)
  exact hd.continuousAt.comp continuous_line.continuousAt

lemma mem_high_iff (b t : ℝ) :
    t ∈ high b ↔ Real.exp (2 * b) < ‖riemannZeta (line t)‖ ^ 2 := by
  simp only [high, mem_setOf_eq]
  constructor
  · rintro ⟨hne, hlog⟩
    have hpos : 0 < ‖riemannZeta (line t)‖ := norm_pos_iff.mpr hne
    have hexp : Real.exp b < ‖riemannZeta (line t)‖ := (Real.lt_log_iff_exp_lt hpos).mp hlog
    have hexp_pos : 0 < Real.exp b := Real.exp_pos b
    have hsq : Real.exp b ^ 2 < ‖riemannZeta (line t)‖ ^ 2 := by nlinarith
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat] at hsq
  · intro hsq
    have hexp2 : 0 < Real.exp (2 * b) := Real.exp_pos (2 * b)
    have hnorm_sq : 0 < ‖riemannZeta (line t)‖ ^ 2 := hexp2.trans hsq
    have hnorm : 0 < ‖riemannZeta (line t)‖ := (norm_nonneg _).lt_of_ne' (sq_pos_iff.mp hnorm_sq)
    have hne : riemannZeta (line t) ≠ 0 := norm_pos_iff.mp hnorm
    refine ⟨hne, ?_⟩
    rw [Real.lt_log_iff_exp_lt hnorm]
    have hsq' : Real.exp b ^ 2 < ‖riemannZeta (line t)‖ ^ 2 := by
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat]
    nlinarith [Real.exp_pos b]

lemma isOpen_high (b : ℝ) : IsOpen (high b) := by
  have h : high b = {t | Real.exp (2 * b) < ‖riemannZeta (line t)‖ ^ 2} := by
    ext t
    exact mem_high_iff b t
  rw [h]
  exact isOpen_lt continuous_const (continuous_riemannZeta_line.norm.pow 2)

lemma one_sub_star_line (t : ℝ) : 1 - starRingEnd ℂ (line t) = line t := by
  apply Complex.ext
  · simp [line]; norm_num
  · simp [line]

lemma one_sub_star_mem_strip {z : ℂ} (hz : z ∈ strip) : 1 - starRingEnd ℂ z ∈ strip := by
  simp only [strip, mem_setOf_eq] at hz ⊢
  simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
  constructor <;> linarith

lemma volume_tube_inter (x y r d : ℝ) :
    volume (tube r x ∩ (fun t => t + d) ⁻¹' tube r y) = ENNReal.ofReal (2 * r - |(y - x) - d|) := by
  have hpre : (fun t => t + d) ⁻¹' tube r y = tube r (y - d) := by
    ext t
    simp only [mem_preimage, tube, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hpre, tube, tube, Set.Ioo_inter_Ioo, Real.volume_Ioo]
  congr 1
  rcases le_total x (y - d) with hxy | hxy
  · have h1 : max (x - r) (y - d - r) = y - d - r := max_eq_right (by linarith)
    have h2 : min (x + r) (y - d + r) = x + r := min_eq_left (by linarith)
    have h3 : |(y - x) - d| = (y - x) - d := abs_of_nonneg (by linarith)
    linarith
  · have h1 : max (x - r) (y - d - r) = x - r := max_eq_left (by linarith)
    have h2 : min (x + r) (y - d + r) = y - d + r := min_eq_right (by linarith)
    have h3 : |(y - x) - d| = -((y - x) - d) := abs_of_nonpos (by linarith)
    linarith

lemma tents_eq_sum_volume (S : Finset ℝ) (r d : ℝ) :
    tents S r d = ∑ x ∈ S, ∑ y ∈ S, volume (tube r x ∩ (fun t => t + d) ⁻¹' tube r y) := by
  simp only [tents, volume_tube_inter]

lemma isOpen_domain {W : Set ℝ} (hW : IsOpen W) (d : ℝ) : IsOpen (domain W d) :=
  hW.inter (hW.preimage (continuous_id.add continuous_const))

lemma isOpen_tubes (S : Finset ℝ) (r : ℝ) : IsOpen (tubes S r) :=
  isOpen_biUnion fun _ _ => isOpen_Ioo

lemma overlap_add_volume_domain (W : Set ℝ) (hW : IsOpen W) (h d : ℝ) :
    overlap (high h) W d + volume (domain W d) =
      margins W h d + volume ((W \ high h) ∩ (fun t => t + d) ⁻¹' (W \ high h)) := by
  let D := domain W d
  let H := high h
  let A := D ∩ H
  let B := D ∩ (fun t => t + d) ⁻¹' H
  have hD : MeasurableSet D := (isOpen_domain hW d).measurableSet
  have hH : MeasurableSet H := (isOpen_high h).measurableSet
  have hH' : MeasurableSet ((fun t => t + d) ⁻¹' H) :=
    ((isOpen_high h).preimage (continuous_id.add continuous_const)).measurableSet
  have hA : MeasurableSet A := hD.inter hH
  have hB : MeasurableSet B := hD.inter hH'
  have hAB_inter : A ∩ B = {t | t ∈ W ∧ t + d ∈ W ∧ t ∈ H ∧ t + d ∈ H} := by
    ext t
    simp only [A, B, D, domain, mem_inter_iff, mem_preimage, mem_setOf_eq]
    tauto
  have hD_inter : D ∩ (A ∪ B) = A ∪ B := by
    ext t
    simp only [A, B, D, mem_inter_iff, mem_union]
    tauto
  have hD_sdiff : D \ (A ∪ B) = (W \ H) ∩ (fun t => t + d) ⁻¹' (W \ H) := by
    ext t
    simp only [A, B, D, domain, mem_diff, mem_union, mem_inter_iff, mem_preimage, mem_setOf_eq]
    tauto
  have h1 : volume (A ∪ B) + volume (D \ (A ∪ B)) = volume D := by
    have := measure_inter_add_sdiff D (hA.union hB) (μ := volume)
    rwa [hD_inter] at this
  have h2 : volume (A ∪ B) + volume (A ∩ B) = volume A + volume B :=
    measure_union_add_inter A hB (μ := volume)
  have hov : overlap H W d = volume (A ∩ B) := by
    rw [hAB_inter]
    rfl
  have hmar : margins W h d = volume A + volume B := rfl
  rw [hov, hmar, ← hD_sdiff, ← h1, ← h2]
  abel

lemma measure_preimage_shift (s : Set ℝ) (d : ℝ) :
    volume ((fun t => t + d) ⁻¹' s) = volume s :=
  measure_preimage_add_right volume d s

lemma comparison_of_finset (W : Set ℝ) (hW : IsOpen W) (h : ℝ) (S : Finset ℝ) :
    comparison W h S := by
  constructor
  · intro r _ d
    rw [overlap_add_volume_domain W hW h d, add_assoc]
    gcongr
    let L := W \ high h
    let T := tubes S r
    have hsub : L ∩ (fun t => t + d) ⁻¹' L ⊆
        (T ∩ (fun t => t + d) ⁻¹' T) ∪ ((L \ T) ∪ ((fun t => t + d) ⁻¹' (L \ T))) := by
      intro t ⟨ht1, ht2⟩
      by_cases hT1 : t ∈ T
      · by_cases hT2 : t + d ∈ T
        · exact Or.inl ⟨hT1, hT2⟩
        · exact Or.inr (Or.inr ⟨ht2, hT2⟩)
      · exact Or.inr (Or.inl ⟨ht1, hT1⟩)
    have hT_eq : T ∩ (fun t => t + d) ⁻¹' T =
        ⋃ x ∈ S, ⋃ y ∈ S, (tube r x ∩ (fun t => t + d) ⁻¹' tube r y) := by
      ext t
      simp only [T, tubes, mem_inter_iff, mem_preimage, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨⟨x, hx, htx⟩, ⟨y, hy, hty⟩⟩
        exact ⟨x, hx, y, hy, htx, hty⟩
      · rintro ⟨x, hx, y, hy, htx, hty⟩
        exact ⟨⟨x, hx, htx⟩, ⟨y, hy, hty⟩⟩
    have hT_le : volume (T ∩ (fun t => t + d) ⁻¹' T) ≤ tents S r d := by
      rw [hT_eq, tents_eq_sum_volume]
      refine (measure_biUnion_finset_le S _).trans (Finset.sum_le_sum fun x _ => ?_)
      exact measure_biUnion_finset_le S _
    calc volume (L ∩ (fun t => t + d) ⁻¹' L)
        ≤ volume ((T ∩ (fun t => t + d) ⁻¹' T) ∪ ((L \ T) ∪ ((fun t => t + d) ⁻¹' (L \ T)))) :=
          measure_mono hsub
      _ ≤ volume (T ∩ (fun t => t + d) ⁻¹' T) + volume ((L \ T) ∪ ((fun t => t + d) ⁻¹' (L \ T))) :=
          measure_union_le _ _
      _ ≤ tents S r d + (volume (L \ T) + volume ((fun t => t + d) ⁻¹' (L \ T))) :=
          add_le_add hT_le (measure_union_le _ _)
      _ = tents S r d + 2 * volume (L \ T) := by
          rw [measure_preimage_shift, two_mul]
  · intro r _ hdisj d
    rw [overlap_add_volume_domain W hW h d, add_assoc]
    gcongr
    let L := W \ high h
    let T := tubes S r
    have hT_sub : T ∩ (fun t => t + d) ⁻¹' T ⊆
        (L ∩ (fun t => t + d) ⁻¹' L) ∪ ((T \ L) ∪ ((fun t => t + d) ⁻¹' (T \ L))) := by
      intro t ⟨ht1, ht2⟩
      by_cases hL1 : t ∈ L
      · by_cases hL2 : t + d ∈ L
        · exact Or.inl ⟨hL1, hL2⟩
        · exact Or.inr (Or.inr ⟨ht2, hL2⟩)
      · exact Or.inr (Or.inl ⟨ht1, hL1⟩)
    have hT_vol : tents S r d = volume (T ∩ (fun t => t + d) ⁻¹' T) := by
      rw [tents_eq_sum_volume]
      have h1 : T ∩ (fun t => t + d) ⁻¹' T =
          ⋃ x ∈ S, (tube r x ∩ (fun t => t + d) ⁻¹' T) := by
        ext t
        simp only [T, tubes, mem_inter_iff, mem_preimage, mem_iUnion, exists_prop]
        constructor
        · rintro ⟨⟨x, hx, htx⟩, hty⟩
          exact ⟨x, hx, htx, hty⟩
        · rintro ⟨x, hx, htx, hty⟩
          exact ⟨⟨x, hx, htx⟩, hty⟩
      rw [h1, measure_biUnion_finset]
      · refine Finset.sum_congr rfl fun x _ => ?_
        have h2 : tube r x ∩ (fun t => t + d) ⁻¹' T =
            ⋃ y ∈ S, (tube r x ∩ (fun t => t + d) ⁻¹' tube r y) := by
          ext t
          simp only [T, tubes, mem_inter_iff, mem_preimage, mem_iUnion, exists_prop]
          constructor
          · rintro ⟨htx, ⟨y, hy, hty⟩⟩
            exact ⟨y, hy, htx, hty⟩
          · rintro ⟨y, hy, htx, hty⟩
            exact ⟨htx, ⟨y, hy, hty⟩⟩
        rw [h2, measure_biUnion_finset]
        · intro y1 hy1 y2 hy2 hy12
          exact ((hdisj hy1 hy2 hy12).preimage _).mono inf_le_right inf_le_right
        · intro y _
          exact (isOpen_Ioo.inter (isOpen_Ioo.preimage (continuous_id.add continuous_const))).measurableSet
      · intro x1 hx1 x2 hx2 hx12
        exact (hdisj hx1 hx2 hx12).mono inf_le_left inf_le_left
      · intro x _
        exact (isOpen_Ioo.inter ((isOpen_tubes S r).preimage (continuous_id.add continuous_const))).measurableSet
    calc tents S r d
        = volume (T ∩ (fun t => t + d) ⁻¹' T) := hT_vol
      _ ≤ volume ((L ∩ (fun t => t + d) ⁻¹' L) ∪ ((T \ L) ∪ ((fun t => t + d) ⁻¹' (T \ L)))) :=
          measure_mono hT_sub
      _ ≤ volume (L ∩ (fun t => t + d) ⁻¹' L) + volume ((T \ L) ∪ ((fun t => t + d) ⁻¹' (T \ L))) :=
          measure_union_le _ _
      _ ≤ volume (L ∩ (fun t => t + d) ⁻¹' L) + (volume (T \ L) + volume ((fun t => t + d) ⁻¹' (T \ L))) := by
          gcongr
          exact measure_union_le _ _
      _ = volume (L ∩ (fun t => t + d) ⁻¹' L) + 2 * volume (T \ L) := by
          rw [measure_preimage_shift, two_mul]

lemma zeros_strip_Icc_finite (a b : ℝ) :
    {z ∈ strip | z.im ∈ Icc a b ∧ riemannZeta z = 0}.Finite := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc a b) := isCompact_Icc.reProdIm isCompact_Icc
  have hfin : ((Icc (0 : ℝ) 1 ×ℂ Icc a b) ∩ riemannZetaZeros).Finite :=
    hK.inter_riemannZetaZeros_finite
  refine hfin.subset ?_
  intro z hz
  simp only [mem_setOf_eq, strip, mem_inter_iff, Complex.mem_reProdIm, mem_Icc,
    mem_riemannZetaZeros] at hz ⊢
  exact ⟨⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2.1⟩, hz.2.2⟩

lemma riemannZeta_analyticAt_of_ne_one {z : ℂ} (hz : z ≠ 1) :
    AnalyticAt ℂ riemannZeta z :=
  analyticOn_riemannZeta z hz

lemma riemannZeta_analyticOrderAt_ne_top {z : ℂ} (hz : z ≠ 1) :
    analyticOrderAt riemannZeta z ≠ ⊤ := by
  intro htop
  have hev : ∀ᶠ w in 𝓝 z, riemannZeta w = 0 := analyticOrderAt_eq_top.mp htop
  have hpre : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
  have heq : EqOn riemannZeta 0 ({1}ᶜ : Set ℂ) :=
    analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_frequently_eq_zero
      hpre hz (hev.filter_mono nhdsWithin_le_nhds).frequently
  have h2 : riemannZeta 2 = 0 := heq (by norm_num)
  exact riemannZeta_ne_zero_of_one_lt_re (by norm_num : (1 : ℝ) < (2 : ℂ).re) h2

lemma support_weight_riemannZeta_finite (t : ℝ) :
    (Function.support (weight riemannZeta t)).Finite := by
  have hfin : {z ∈ strip | z.im ∈ Icc t t ∧ riemannZeta z = 0}.Finite :=
    zeros_strip_Icc_finite t t
  have him : (Complex.re '' {z ∈ strip | z.im ∈ Icc t t ∧ riemannZeta z = 0}).Finite :=
    hfin.image Complex.re
  refine him.subset ?_
  intro x hx
  rw [Function.mem_support] at hx
  by_cases h01 : 0 < x ∧ x < 1
  · have hord : analyticOrderNatAt riemannZeta (⟨x, t⟩ : ℂ) ≠ 0 := by
      simpa [weight, h01] using hx
    have hzero : riemannZeta (⟨x, t⟩ : ℂ) = 0 :=
      apply_eq_zero_of_analyticOrderNatAt_ne_zero hord
    exact ⟨⟨x, t⟩, ⟨⟨h01.1, h01.2⟩, ⟨le_rfl, le_rfl⟩, hzero⟩, rfl⟩
  · simp [weight, h01] at hx

lemma one_le_countAt_of_exists_zero {t : ℝ} (ht : ∃ z ∈ strip, z.im = t ∧ riemannZeta z = 0) :
    1 ≤ countAt riemannZeta t := by
  rcases ht with ⟨z, hz_strip, rfl, hz_zero⟩
  have hne1 : z ≠ 1 := strip_ne_one hz_strip
  have hana : AnalyticAt ℂ riemannZeta z := riemannZeta_analyticAt_of_ne_one hne1
  have hne0 : analyticOrderAt riemannZeta z ≠ 0 := hana.analyticOrderAt_ne_zero.mpr hz_zero
  have hntop : analyticOrderAt riemannZeta z ≠ ⊤ := riemannZeta_analyticOrderAt_ne_top hne1
  have hpos : 0 < analyticOrderNatAt riemannZeta z :=
    Nat.pos_of_ne_zero fun h0 => hne0 (by rw [← Nat.cast_analyticOrderNatAt hntop, h0, Nat.cast_zero])
  have hw : 1 ≤ weight riemannZeta z.im z.re := by
    have hz_eq : (⟨z.re, z.im⟩ : ℂ) = z := Complex.eta z
    simp only [weight, strip, mem_setOf_eq] at hz_strip ⊢
    rw [if_pos hz_strip, hz_eq]
    exact hpos
  exact hw.trans (single_le_finsum z.re (support_weight_riemannZeta_finite z.im) (fun _ => Nat.zero_le _))

lemma weightedComparison_of_Z (W : Set ℝ) (hW : IsOpen W) (h : ℝ) (Z : Finset ℝ)
    (hZ : ∀ t ∈ Z, ∃ z ∈ strip, z.im = t ∧ riemannZeta z = 0) :
    weightedComparison W h Z := by
  have hcomp := comparison_of_finset W hW h Z
  let M : ℝ≥0∞ := ↑(Z.sup (countAt riemannZeta) ^ 2)
  constructor
  · intro r hr d
    have htents : tents Z r d ≤ weightedTents Z r d := by
      simp only [tents, weightedTents]
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
      have hx1 : 1 ≤ countAt riemannZeta x := one_le_countAt_of_exists_zero (hZ x hx)
      have hy1 : 1 ≤ countAt riemannZeta y := one_le_countAt_of_exists_zero (hZ y hy)
      have hxy : (1 : ℝ≥0∞) ≤ ↑(countAt riemannZeta x * countAt riemannZeta y) := by
        exact_mod_cast Nat.mul_pos hx1 hy1
      calc ENNReal.ofReal (2 * r - |(y - x) - d|)
          = 1 * ENNReal.ofReal (2 * r - |(y - x) - d|) := (one_mul _).symm
        _ ≤ ↑(countAt riemannZeta x * countAt riemannZeta y) *
              ENNReal.ofReal (2 * r - |(y - x) - d|) := by gcongr
    exact (hcomp.1 r hr d).trans (by gcongr)
  · intro r hr hdisj d
    have hwt : weightedTents Z r d ≤ M * tents Z r d := by
      simp only [weightedTents, tents, Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
      have hle : countAt riemannZeta x * countAt riemannZeta y ≤ Z.sup (countAt riemannZeta) ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul (Finset.le_sup hx) (Finset.le_sup hy)
      have hle' : (↑(countAt riemannZeta x * countAt riemannZeta y) : ℝ≥0∞) ≤ M :=
        Nat.cast_le.mpr hle
      gcongr
    calc M * margins W h d + weightedTents Z r d
        ≤ M * margins W h d + M * tents Z r d := by gcongr
      _ = M * (margins W h d + tents Z r d) := (mul_add _ _ _).symm
      _ ≤ M * (overlap (high h) W d + volume (domain W d) + 2 * volume (tubes Z r \ (W \ high h))) :=
          mul_le_mul_of_nonneg_left (hcomp.2 r hr hdisj d) (by simp)

lemma differentiableAt_conj_one_sub_conj {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : DifferentiableAt ℂ f (1 - starRingEnd ℂ z₀)) :
    DifferentiableAt ℂ (fun z => starRingEnd ℂ (f (1 - starRingEnd ℂ z))) z₀ := by
  have hd := hf.hasDerivAt
  rw [hasDerivAt_iff_tendsto] at hd
  refine HasDerivAt.differentiableAt (hasDerivAt_iff_tendsto (f' := -starRingEnd ℂ (deriv f (1 - starRingEnd ℂ z₀))).mpr ?_)
  have hcont : Continuous (fun z : ℂ => 1 - starRingEnd ℂ z) :=
    continuous_const.sub Complex.continuous_conj
  have htend : Tendsto (fun z : ℂ => 1 - starRingEnd ℂ z) (𝓝 z₀) (𝓝 (1 - starRingEnd ℂ z₀)) :=
    hcont.continuousAt
  have hcomp := hd.comp htend
  refine hcomp.congr' (Eventually.of_forall fun z => ?_)
  have h1 : (1 - starRingEnd ℂ z) - (1 - starRingEnd ℂ z₀) = -starRingEnd ℂ (z - z₀) := by
    simp [map_sub]
  have hnorm : ‖(1 - starRingEnd ℂ z) - (1 - starRingEnd ℂ z₀)‖ = ‖z - z₀‖ := by
    rw [h1, norm_neg, Complex.norm_conj]
  have hdiff : starRingEnd ℂ (f (1 - starRingEnd ℂ z)) - starRingEnd ℂ (f (1 - starRingEnd ℂ z₀)) -
      (z - z₀) • (-starRingEnd ℂ (deriv f (1 - starRingEnd ℂ z₀))) =
      starRingEnd ℂ (f (1 - starRingEnd ℂ z) - f (1 - starRingEnd ℂ z₀) -
        ((1 - starRingEnd ℂ z) - (1 - starRingEnd ℂ z₀)) • deriv f (1 - starRingEnd ℂ z₀)) := by
    simp only [smul_eq_mul, map_sub, map_mul, h1, map_neg, RingHom.id_apply, starRingEnd_self_apply]
    ring
  dsimp only [Function.comp_apply]
  rw [hnorm, hdiff, Complex.norm_conj]

lemma analyticOnNhd_reflectedZeta :
    AnalyticOnNhd ℂ (fun z => starRingEnd ℂ (riemannZeta (1 - starRingEnd ℂ z))) strip := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_strip
  have hmem : 1 - starRingEnd ℂ z ∈ strip := one_sub_star_mem_strip hz
  have hd : DifferentiableAt ℂ riemannZeta (1 - starRingEnd ℂ z) :=
    differentiableAt_riemannZeta (strip_ne_one hmem)
  exact (differentiableAt_conj_one_sub_conj hd).differentiableWithinAt

lemma analyticOnNhd_canonicalF :
    AnalyticOnNhd ℂ (fun z => riemannZeta z * starRingEnd ℂ (riemannZeta (1 - starRingEnd ℂ z))) strip :=
  (analyticOn_riemannZeta.mono (fun _ hz => strip_ne_one hz)).mul analyticOnNhd_reflectedZeta

lemma canonicalF_line (t : ℝ) :
    riemannZeta (line t) * starRingEnd ℂ (riemannZeta (1 - starRingEnd ℂ (line t))) =
      ((‖riemannZeta (line t)‖ ^ 2 : ℝ) : ℂ) := by
  rw [one_sub_star_line, Complex.mul_conj', ← Complex.ofReal_pow]

lemma fits_canonicalF (W : Set ℝ) (h : ℝ) :
    fits W h (fun z => riemannZeta z * starRingEnd ℂ (riemannZeta (1 - starRingEnd ℂ z))) := by
  refine ⟨analyticOnNhd_canonicalF, fun t => ?_, fun b _ U _ _ d _ => ?_⟩
  · dsimp only
    rw [canonicalF_line, Complex.ofReal_im]
  · congr 1
    ext t
    simp only [mem_setOf_eq, mem_high_iff]
    rw [canonicalF_line, Complex.ofReal_re]

lemma analyticAt_conj_one_sub_conj {g : ℂ → ℂ} {z₀ : ℂ}
    (hg : AnalyticAt ℂ g (1 - starRingEnd ℂ z₀)) :
    AnalyticAt ℂ (fun z => starRingEnd ℂ (g (1 - starRingEnd ℂ z))) z₀ := by
  have h_ev := hg.eventually_analyticAt
  have hcont : Continuous (fun z : ℂ => 1 - starRingEnd ℂ z) :=
    continuous_const.sub Complex.continuous_conj
  have hev : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ g (1 - starRingEnd ℂ z) := hcont.continuousAt.eventually h_ev
  rcases eventually_nhds_iff.mp hev with ⟨U, hU_sub, hU_open, hz₀U⟩
  have hdiff : DifferentiableOn ℂ (fun z => starRingEnd ℂ (g (1 - starRingEnd ℂ z))) U := fun z hz =>
    (differentiableAt_conj_one_sub_conj (hU_sub z hz).differentiableAt).differentiableWithinAt
  exact (hdiff.analyticOnNhd hU_open) z₀ hz₀U

lemma analyticOrderAt_reflectedZeta {z₀ : ℂ} (hz₀ : z₀ ∈ strip) :
    analyticOrderAt (fun z => starRingEnd ℂ (riemannZeta (1 - starRingEnd ℂ z))) z₀ =
      analyticOrderAt riemannZeta (1 - starRingEnd ℂ z₀) := by
  let w₀ := 1 - starRingEnd ℂ z₀
  have hw₀ : w₀ ∈ strip := one_sub_star_mem_strip hz₀
  have hana : AnalyticAt ℂ riemannZeta w₀ := riemannZeta_analyticAt_of_ne_one (strip_ne_one hw₀)
  have hntop : analyticOrderAt riemannZeta w₀ ≠ ⊤ :=
    riemannZeta_analyticOrderAt_ne_top (strip_ne_one hw₀)
  rcases hana.analyticOrderAt_ne_top.mp hntop with ⟨g, hg_ana, hg_ne, hg_eq⟩
  let n := analyticOrderNatAt riemannZeta w₀
  let g' : ℂ → ℂ := fun z => (-1 : ℂ) ^ n * starRingEnd ℂ (g (1 - starRingEnd ℂ z))
  have hg'_ana : AnalyticAt ℂ g' z₀ :=
    analyticAt_const.mul (analyticAt_conj_one_sub_conj hg_ana)
  have hg'_ne : g' z₀ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (by simpa using hg_ne)
  have hcont : Continuous (fun z : ℂ => 1 - starRingEnd ℂ z) :=
    continuous_const.sub Complex.continuous_conj
  have h_eq : ∀ᶠ z in 𝓝 z₀,
      starRingEnd ℂ (riemannZeta (1 - starRingEnd ℂ z)) = (z - z₀) ^ n • g' z := by
    filter_upwards [hcont.continuousAt.eventually hg_eq] with z hz
    simp only [hz, smul_eq_mul, map_mul, map_pow, g']
    have hsub : 1 - starRingEnd ℂ z - w₀ = (-1 : ℂ) * starRingEnd ℂ (z - z₀) := by
      simp only [w₀, map_sub]
      ring
    rw [hsub, map_mul, map_neg, map_one, starRingEnd_self_apply, mul_pow]
    ring
  have href_ana : AnalyticAt ℂ (fun z => starRingEnd ℂ (riemannZeta (1 - starRingEnd ℂ z))) z₀ :=
    analyticOnNhd_reflectedZeta z₀ hz₀
  have hord := href_ana.analyticOrderAt_eq_natCast.mpr ⟨g', hg'_ana, hg'_ne, h_eq⟩
  rw [hord, Nat.cast_analyticOrderNatAt hntop]

lemma active_iff_nonempty (W : Set ℝ) (hW : IsOpen W) (h : ℝ) :
    active W h ↔ (W ∩ high h).Nonempty := by
  constructor
  · rintro ⟨d, _, hd⟩
    have hne : {t | t ∈ W ∧ t + d ∈ W ∧ t ∈ high h ∧ t + d ∈ high h}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp only [overlap, hempty, measure_empty, lt_self_iff_false] at hd
    rcases hne with ⟨t, htW, _, hth, _⟩
    exact ⟨t, htW, hth⟩
  · rintro ⟨t₀, ht₀W, ht₀h⟩
    have hopen : IsOpen (W ∩ high h) := hW.inter (isOpen_high h)
    rcases Metric.isOpen_iff.mp hopen t₀ ⟨ht₀W, ht₀h⟩ with ⟨ε, hε, hball⟩
    refine ⟨ε / 2, by positivity, ?_⟩
    have hsub : Ioo (t₀ - ε / 2) (t₀ + ε / 2) ⊆
        {t | t ∈ W ∧ t + ε / 2 ∈ W ∧ t ∈ high h ∧ t + ε / 2 ∈ high h} := by
      intro t ht
      have ht1 : t ∈ Metric.ball t₀ ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      have ht2 : t + ε / 2 ∈ Metric.ball t₀ ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      have h1 := hball ht1
      have h2 := hball ht2
      exact ⟨h1.1, h2.1, h1.2, h2.2⟩
    have hvol : 0 < volume (Ioo (t₀ - ε / 2) (t₀ + ε / 2)) := by
      rw [Real.volume_Ioo]
      simp only [ENNReal.ofReal_pos]
      linarith
    exact hvol.trans_le (measure_mono hsub)

lemma exists_active {W : Set ℝ} (hW : IsOpen W) (hWne : W.Nonempty) :
    ∃ h : ℝ, active W h := by
  rcases hWne with ⟨t₀, ht₀W⟩
  have hpre : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
  have hne_all : ∃ t₁ ∈ W, riemannZeta (line t₁) ≠ 0 := by
    by_contra hzero
    push_neg at hzero
    rcases Metric.isOpen_iff.mp hW t₀ ht₀W with ⟨ε, hε, hball⟩
    have hfreq : ∃ᶠ z in 𝓝[≠] (line t₀), riemannZeta z = 0 := by
      have htend : Tendsto line (𝓝[≠] t₀) (𝓝[≠] (line t₀)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuous_line.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht heq
        apply ht
        have := congr_arg Complex.im heq
        simpa [line] using this
      refine htend.frequently (Eventually.frequently ?_)
      have hmem : Metric.ball t₀ ε ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ hε
      filter_upwards [nhdsWithin_le_nhds hmem] with t ht
      exact hzero t (hball ht)
    have heq : EqOn riemannZeta 0 ({1}ᶜ : Set ℂ) :=
      analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_frequently_eq_zero
        hpre (line_ne_one t₀) hfreq
    have h2 : riemannZeta 2 = 0 := heq (by norm_num)
    exact riemannZeta_ne_zero_of_one_lt_re (by norm_num : (1 : ℝ) < (2 : ℂ).re) h2
  rcases hne_all with ⟨t₁, ht₁W, ht₁ne⟩
  refine ⟨Real.log ‖riemannZeta (line t₁)‖ - 1, ?_⟩
  rw [active_iff_nonempty W hW]
  exact ⟨t₁, ht₁W, ht₁ne, by linarith⟩

lemma fits_eqOn_canonicalF {W : Set ℝ} (hW : IsOpen W) {h : ℝ} (hact : active W h)
    {F : ℂ → ℂ} (hF : fits W h F) :
    EqOn F (fun z => riemannZeta z * starRingEnd ℂ (riemannZeta (1 - starRingEnd ℂ z))) strip := by
  rcases hF with ⟨hF_ana, hF_im, hF_ov⟩
  rcases (active_iff_nonempty W hW h).mp hact with ⟨t₀, ht₀W, ht₀h⟩
  let g : ℝ → ℝ := fun t => ‖riemannZeta (line t)‖ ^ 2
  let f : ℝ → ℝ := fun t => (F (line t)).re
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro t
    have hFa : ContinuousAt F (line t) := (hF_ana (line t) (line_mem_strip t)).continuousAt
    exact Complex.continuous_re.continuousAt.comp (hFa.comp continuous_line.continuousAt)
  have hg_cont : Continuous g := continuous_riemannZeta_line.norm.pow 2
  have hagree : ∀ t ∈ W ∩ high h, f t = g t := by
    intro t ⟨htW, hth⟩
    have hgt : Real.exp (2 * h) < g t := (mem_high_iff h t).mp hth
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · let c := (max (f t) (Real.exp (2 * h)) + g t) / 2
      have hmax : max (f t) (Real.exp (2 * h)) < g t := max_lt hlt hgt
      have hc1 : max (f t) (Real.exp (2 * h)) < c := by dsimp [c]; linarith
      have hc2 : c < g t := by dsimp [c]; linarith
      have hc_pos : 0 < c := (Real.exp_pos (2 * h)).trans ((le_max_right _ _).trans_lt hc1)
      let b := Real.log c / 2
      have hexp_b : Real.exp (2 * b) = c := by
        dsimp [b]
        rw [mul_div_cancel₀ _ (by norm_num), Real.exp_log hc_pos]
      have hb_ge : h ≤ b := by
        have h1 : Real.exp (2 * h) < Real.exp (2 * b) := by
          rw [hexp_b]
          exact (le_max_right _ _).trans_lt hc1
        linarith [Real.exp_lt_exp.mp h1]
      have hft_lt : f t < Real.exp (2 * b) := by
        rw [hexp_b]
        exact (le_max_left _ _).trans_lt hc1
      have hgt_gt : Real.exp (2 * b) < g t := by rw [hexp_b]; exact hc2
      have hf_nhds : ∀ᶠ s in 𝓝 t, f s < Real.exp (2 * b) :=
        hf_cont.continuousAt.eventually (Iio_mem_nhds hft_lt)
      have hg_nhds : ∀ᶠ s in 𝓝 t, Real.exp (2 * b) < g s :=
        hg_cont.continuousAt.eventually (Ioi_mem_nhds hgt_gt)
      have hW_nhds : W ∈ 𝓝 t := hW.mem_nhds htW
      have hall : ∀ᶠ s in 𝓝 t, s ∈ W ∧ f s < Real.exp (2 * b) ∧ Real.exp (2 * b) < g s := by
        filter_upwards [hW_nhds, hf_nhds, hg_nhds] with s h1 h2 h3
        exact ⟨h1, h2, h3⟩
      rcases Metric.eventually_nhds_iff.mp hall with ⟨δ, hδ, hball⟩
      let U := Ioo (t - δ) (t + δ)
      have hUW : U ⊆ W := fun s hs => (hball (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.1, hs.2])).1
      have hov_eq := hF_ov b hb_ge U isOpen_Ioo hUW (δ / 2) (by positivity)
      have hov_left : overlap {s | Real.exp (2 * b) < f s} U (δ / 2) = 0 := by
        have hempty : {s | s ∈ U ∧ s + δ / 2 ∈ U ∧ Real.exp (2 * b) < f s ∧
            Real.exp (2 * b) < f (s + δ / 2)} = ∅ := by
          ext s
          simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          intro hsU _ hlt' _
          have hs_ball : dist s t < δ := by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [hsU.1, hsU.2]
          exact not_lt_of_gt (hball hs_ball).2.1 hlt'
        simp [overlap, hempty]
      have hov_right : 0 < overlap (high b) U (δ / 2) := by
        have hsub : Ioo (t - δ) (t + δ / 2) ⊆
            {s | s ∈ U ∧ s + δ / 2 ∈ U ∧ s ∈ high b ∧ s + δ / 2 ∈ high b} := by
          intro s hs
          have hs1 : s ∈ U := ⟨hs.1, by linarith [hs.2]⟩
          have hs2 : s + δ / 2 ∈ U := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hb1 : dist s t < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs1.1, hs1.2]
          have hb2 : dist (s + δ / 2) t < δ := by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs2.1, hs2.2]
          exact ⟨hs1, hs2, (mem_high_iff b s).mpr (hball hb1).2.2,
            (mem_high_iff b (s + δ / 2)).mpr (hball hb2).2.2⟩
        have hpos : 0 < volume (Ioo (t - δ) (t + δ / 2)) := by
          rw [Real.volume_Ioo, ENNReal.ofReal_pos]
          linarith
        exact hpos.trans_le (measure_mono hsub)
      rw [hov_left] at hov_eq
      exact hov_right.ne hov_eq
    · let c := (g t + f t) / 2
      have hc1 : g t < c := by dsimp [c]; linarith
      have hc2 : c < f t := by dsimp [c]; linarith
      have hc_pos : 0 < c := (Real.exp_pos (2 * h)).trans (hgt.trans hc1)
      let b := Real.log c / 2
      have hexp_b : Real.exp (2 * b) = c := by
        dsimp [b]
        rw [mul_div_cancel₀ _ (by norm_num), Real.exp_log hc_pos]
      have hb_ge : h ≤ b := by
        have h1 : Real.exp (2 * h) < Real.exp (2 * b) := by rw [hexp_b]; exact hgt.trans hc1
        linarith [Real.exp_lt_exp.mp h1]
      have hgt_lt : g t < Real.exp (2 * b) := by rw [hexp_b]; exact hc1
      have hft_gt : Real.exp (2 * b) < f t := by rw [hexp_b]; exact hc2
      have hf_nhds : ∀ᶠ s in 𝓝 t, Real.exp (2 * b) < f s :=
        hf_cont.continuousAt.eventually (Ioi_mem_nhds hft_gt)
      have hg_nhds : ∀ᶠ s in 𝓝 t, g s < Real.exp (2 * b) :=
        hg_cont.continuousAt.eventually (Iio_mem_nhds hgt_lt)
      have hW_nhds : W ∈ 𝓝 t := hW.mem_nhds htW
      have hall : ∀ᶠ s in 𝓝 t, s ∈ W ∧ Real.exp (2 * b) < f s ∧ g s < Real.exp (2 * b) := by
        filter_upwards [hW_nhds, hf_nhds, hg_nhds] with s h1 h2 h3
        exact ⟨h1, h2, h3⟩
      rcases Metric.eventually_nhds_iff.mp hall with ⟨δ, hδ, hball⟩
      let U := Ioo (t - δ) (t + δ)
      have hUW : U ⊆ W := fun s hs => (hball (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.1, hs.2])).1
      have hov_eq := hF_ov b hb_ge U isOpen_Ioo hUW (δ / 2) (by positivity)
      have hov_right : overlap (high b) U (δ / 2) = 0 := by
        have hempty : {s | s ∈ U ∧ s + δ / 2 ∈ U ∧ s ∈ high b ∧ s + δ / 2 ∈ high b} = ∅ := by
          ext s
          simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          intro hsU _ hsb _
          have hs_ball : dist s t < δ := by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [hsU.1, hsU.2]
          exact not_lt_of_gt (hball hs_ball).2.2 ((mem_high_iff b s).mp hsb)
        simp [overlap, hempty]
      have hov_left : 0 < overlap {s | Real.exp (2 * b) < f s} U (δ / 2) := by
        have hsub : Ioo (t - δ) (t + δ / 2) ⊆
            {s | s ∈ U ∧ s + δ / 2 ∈ U ∧ Real.exp (2 * b) < f s ∧
              Real.exp (2 * b) < f (s + δ / 2)} := by
          intro s hs
          have hs1 : s ∈ U := ⟨hs.1, by linarith [hs.2]⟩
          have hs2 : s + δ / 2 ∈ U := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hb1 : dist s t < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs1.1, hs1.2]
          have hb2 : dist (s + δ / 2) t < δ := by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs2.1, hs2.2]
          exact ⟨hs1, hs2, (hball hb1).2.1, (hball hb2).2.1⟩
        have hpos : 0 < volume (Ioo (t - δ) (t + δ / 2)) := by
          rw [Real.volume_Ioo, ENNReal.ofReal_pos]
          linarith
        exact hpos.trans_le (measure_mono hsub)
      rw [hov_right] at hov_eq
      exact hov_left.ne' hov_eq
  have hfreq : ∃ᶠ z in 𝓝[≠] (line t₀),
      F z = riemannZeta z * starRingEnd ℂ (riemannZeta (1 - starRingEnd ℂ z)) := by
    have htend : Tendsto line (𝓝[≠] t₀) (𝓝[≠] (line t₀)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_line.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht heq
      apply ht
      have := congr_arg Complex.im heq
      simpa [line] using this
    refine htend.frequently (Eventually.frequently ?_)
    have hmem : W ∩ high h ∈ 𝓝 t₀ := (hW.inter (isOpen_high h)).mem_nhds ⟨ht₀W, ht₀h⟩
    filter_upwards [nhdsWithin_le_nhds hmem] with t ht
    have hre := hagree t ht
    rw [canonicalF_line]
    apply Complex.ext
    · rw [Complex.ofReal_re]
      exact hre
    · rw [Complex.ofReal_im]
      exact hF_im t
  exact hF_ana.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_canonicalF
    isPreconnected_strip (line_mem_strip t₀) hfreq

lemma countAt_eq_of_eqOn {F : ℂ → ℂ}
    (heq : EqOn F (fun z => riemannZeta z * starRingEnd ℂ (riemannZeta (1 - starRingEnd ℂ z))) strip)
    (t : ℝ) :
    countAt F t = 2 * countAt riemannZeta t := by
  have hweight : ∀ x : ℝ, weight F t x = weight riemannZeta t x + weight riemannZeta t (1 - x) := by
    intro x
    by_cases hx : 0 < x ∧ x < 1
    · have h1x : 0 < 1 - x ∧ 1 - x < 1 := ⟨by linarith, by linarith⟩
      have hz : (⟨x, t⟩ : ℂ) ∈ strip := hx
      have hnhds : F =ᶠ[𝓝 (⟨x, t⟩ : ℂ)]
          (fun z => riemannZeta z * starRingEnd ℂ (riemannZeta (1 - starRingEnd ℂ z))) :=
        eventually_of_mem (isOpen_strip.mem_nhds hz) heq
      have hord_eq : analyticOrderNatAt F (⟨x, t⟩ : ℂ) =
          analyticOrderNatAt (fun z => riemannZeta z * starRingEnd ℂ (riemannZeta (1 - starRingEnd ℂ z)))
            (⟨x, t⟩ : ℂ) := by
        simp only [analyticOrderNatAt, analyticOrderAt_congr hnhds]
      have hana1 : AnalyticAt ℂ riemannZeta (⟨x, t⟩ : ℂ) :=
        riemannZeta_analyticAt_of_ne_one (strip_ne_one hz)
      have hana2 : AnalyticAt ℂ (fun z => starRingEnd ℂ (riemannZeta (1 - starRingEnd ℂ z)))
          (⟨x, t⟩ : ℂ) := analyticOnNhd_reflectedZeta _ hz
      have hntop1 : analyticOrderAt riemannZeta (⟨x, t⟩ : ℂ) ≠ ⊤ :=
        riemannZeta_analyticOrderAt_ne_top (strip_ne_one hz)
      have hw_mem : 1 - starRingEnd ℂ (⟨x, t⟩ : ℂ) ∈ strip := one_sub_star_mem_strip hz
      have hntop2 : analyticOrderAt (fun z => starRingEnd ℂ (riemannZeta (1 - starRingEnd ℂ z)))
          (⟨x, t⟩ : ℂ) ≠ ⊤ := by
        rw [analyticOrderAt_reflectedZeta hz]
        exact riemannZeta_analyticOrderAt_ne_top (strip_ne_one hw_mem)
      have hmul := analyticOrderNatAt_mul hana1 hana2 hntop1 hntop2
      have href : analyticOrderNatAt (fun z => starRingEnd ℂ (riemannZeta (1 - starRingEnd ℂ z)))
          (⟨x, t⟩ : ℂ) = analyticOrderNatAt riemannZeta (⟨1 - x, t⟩ : ℂ) := by
        have h1 : 1 - starRingEnd ℂ (⟨x, t⟩ : ℂ) = (⟨1 - x, t⟩ : ℂ) := by
          apply Complex.ext <;> simp
        simp only [analyticOrderNatAt, analyticOrderAt_reflectedZeta hz, h1]
      simp only [weight, if_pos hx, if_pos h1x]
      rw [hord_eq]
      change analyticOrderNatAt (riemannZeta * fun z => starRingEnd ℂ (riemannZeta (1 - starRingEnd ℂ z)))
        (⟨x, t⟩ : ℂ) = _
      rw [hmul, href]
    · have h1x : ¬ (0 < 1 - x ∧ 1 - x < 1) := by
        intro h1
        exact hx ⟨by linarith, by linarith⟩
      simp only [weight, if_neg hx, if_neg h1x, add_zero]
  have hfin1 : (Function.support (weight riemannZeta t)).Finite := support_weight_riemannZeta_finite t
  have hfin2 : (Function.support (fun x => weight riemannZeta t (1 - x))).Finite := by
    have hsub : Function.support (fun x => weight riemannZeta t (1 - x)) =
        (Equiv.subLeft (1 : ℝ)) ⁻¹' Function.support (weight riemannZeta t) := by
      ext x
      simp [Function.mem_support, Equiv.subLeft_apply]
    rw [hsub]
    exact hfin1.preimage (Equiv.subLeft (1 : ℝ)).injective.injOn
  calc countAt F t
      = ∑ᶠ x, weight F t x := rfl
    _ = ∑ᶠ x, (weight riemannZeta t x + weight riemannZeta t (1 - x)) := by
        congr 1; ext x; exact hweight x
    _ = (∑ᶠ x, weight riemannZeta t x) + (∑ᶠ x, weight riemannZeta t (1 - x)) :=
        finsum_add_distrib hfin1 hfin2
    _ = countAt riemannZeta t + countAt riemannZeta t := by
        congr 1
        exact finsum_comp_equiv (Equiv.subLeft (1 : ℝ))
    _ = 2 * countAt riemannZeta t := (two_mul _).symm

end OMA.P_mo_396531

theorem OMA.solution : type_of% @OMA.S_mo_396531.main := by
  intro T θ y hT _ _
  dsimp only
  let W := window T θ y
  have hW : IsOpen W := OMA.P_mo_396531.isOpen_window T θ y
  have hWne : W.Nonempty := OMA.P_mo_396531.window_nonempty hT
  have hact_iff : ∀ h, active W h ↔ (W ∩ high h).Nonempty :=
    fun h => OMA.P_mo_396531.active_iff_nonempty W hW h
  have hex_act : ∃ h, active W h := OMA.P_mo_396531.exists_active hW hWne
  have hrec_canon : recovered (fun z => riemannZeta z * starRingEnd ℂ (riemannZeta (1 - starRingEnd ℂ z))) =
      countAt riemannZeta := by
    ext t
    simp only [recovered, OMA.P_mo_396531.countAt_eq_of_eqOn (fun _ _ => rfl) t]
    omega
  refine ⟨?_, hact_iff, hex_act, ?_, OMA.P_mo_396531.zeros_strip_Icc_finite, ?_⟩
  · let a := y - (Real.log T) ^ θ / 2
    let b := y + (Real.log T) ^ θ / 2
    have hS0 : ({z ∈ strip | z.im ∈ Icc a b ∧ riemannZeta z = 0}).Finite :=
      OMA.P_mo_396531.zeros_strip_Icc_finite a b
    let SZ : Set ℝ := {t | t ∈ W ∧ ∃ z ∈ strip, z.im = t ∧ riemannZeta z = 0}
    have hSZ : SZ.Finite := by
      refine (hS0.image Complex.im).subset ?_
      rintro t ⟨htW, z, hzs, rfl, hzz⟩
      exact ⟨z, ⟨hzs, ⟨htW.1.le, htW.2.le⟩, hzz⟩, rfl⟩
    let Z := hSZ.toFinset
    let SC : Set ℝ := {t | t ∈ W ∧ riemannZeta (line t) = 0}
    have hSC : SC.Finite := by
      refine hSZ.subset ?_
      rintro t ⟨htW, hzt⟩
      exact ⟨htW, line t, OMA.P_mo_396531.line_mem_strip t, rfl, hzt⟩
    let C := hSC.toFinset
    have hZ_iff : ∀ t, t ∈ Z ↔ t ∈ W ∧ ∃ z ∈ strip, z.im = t ∧ riemannZeta z = 0 :=
      fun t => hSZ.mem_toFinset
    have hC_iff : ∀ t, t ∈ C ↔ t ∈ W ∧ riemannZeta (line t) = 0 :=
      fun t => hSC.mem_toFinset
    have hCZ : C ⊆ Z := by
      intro t ht
      rw [hC_iff] at ht
      rw [hZ_iff]
      exact ⟨ht.1, line t, OMA.P_mo_396531.line_mem_strip t, rfl, ht.2⟩
    refine ⟨Z, C, hZ_iff, hC_iff, fun h => ?_⟩
    refine ⟨OMA.P_mo_396531.comparison_of_finset W hW h Z,
      OMA.P_mo_396531.weightedComparison_of_Z W hW h Z (fun t ht => (hZ_iff t).mp ht |>.2),
      OMA.P_mo_396531.comparison_of_finset W hW h C, ?_⟩
    have hdisj_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (↑Z : Set ℝ).PairwiseDisjoint (tube r) := by
      have hpair : ∀ p ∈ Z.offDiag, ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (|p.1 - p.2| / 2) := by
        intro p hp
        have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
        have hpos : 0 < |p.1 - p.2| / 2 := by positivity [abs_sub_pos.mpr hne]
        exact Ioo_mem_nhdsGT hpos
      rw [← Filter.eventually_all_finset] at hpair
      filter_upwards [hpair] with r hr
      intro x hx y hy hxy
      have hrp := hr (x, y) (Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩)
      change Disjoint (tube r x) (tube r y)
      rw [Set.disjoint_left]
      intro t htx hty
      simp only [tube, mem_Ioo] at htx hty
      have h1 : |x - t| < r := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      have h2 : |t - y| < r := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      have h3 : |x - y| ≤ |x - t| + |t - y| := abs_sub_le x t y
      linarith [hrp.2]
    have hcov_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ C, tube r x ⊆ W \ high h := by
      have hx_ev : ∀ x ∈ C, ∀ᶠ r in 𝓝[>] (0 : ℝ), tube r x ⊆ W \ high h := by
        intro x hx
        rcases (hC_iff x).mp hx with ⟨hxW, hxz⟩
        have hcont : ContinuousAt (fun t => ‖riemannZeta (line t)‖) x :=
          OMA.P_mo_396531.continuous_riemannZeta_line.continuousAt.norm
        have hlt : ‖riemannZeta (line x)‖ < Real.exp h := by
          rw [hxz, norm_zero]
          exact Real.exp_pos h
        have hev_lt : ∀ᶠ t in 𝓝 x, ‖riemannZeta (line t)‖ < Real.exp h :=
          hcont.eventually (Iio_mem_nhds hlt)
        have hW_mem : W ∈ 𝓝 x := hW.mem_nhds hxW
        have hmem : W \ high h ∈ 𝓝 x := by
          filter_upwards [hW_mem, hev_lt] with t htW htlt
          refine ⟨htW, ?_⟩
          rw [OMA.P_mo_396531.mem_high_iff]
          have hsq : ‖riemannZeta (line t)‖ ^ 2 < Real.exp h ^ 2 := by
            nlinarith [norm_nonneg (riemannZeta (line t)), Real.exp_pos h]
          rw [← Real.exp_nat_mul, Nat.cast_ofNat] at hsq
          exact not_lt_of_gt hsq
        rcases Metric.mem_nhds_iff.mp hmem with ⟨δ, hδ, hball⟩
        filter_upwards [Ioo_mem_nhdsGT hδ] with r hr t ht
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        simp only [tube, mem_Ioo] at ht
        constructor <;> linarith [hr.1, hr.2, ht.1, ht.2]
      rwa [← Filter.eventually_all_finset] at hx_ev
    filter_upwards [hdisj_ev, hcov_ev, self_mem_nhdsWithin] with r hr_disj hr_cov hr_pos
    refine ⟨hr_disj, fun d => ?_⟩
    have hdisjC : (↑C : Set ℝ).PairwiseDisjoint (tube r) :=
      hr_disj.subset (Finset.coe_subset.mpr hCZ)
    have hlow := (OMA.P_mo_396531.comparison_of_finset W hW h C).2 r hr_pos hdisjC d
    have hempty : tubes C r \ (W \ high h) = ∅ := by
      rw [Set.diff_eq_empty]
      intro t ht
      simp only [tubes, mem_iUnion, exists_prop] at ht
      rcases ht with ⟨x, hx, htx⟩
      exact hr_cov x hx htx
    simpa [hempty] using hlow
  · constructor
    · intro hmont
      rcases hex_act with ⟨h, hact⟩
      refine ⟨h, _, hact, OMA.P_mo_396531.fits_canonicalF W h, ?_⟩
      rwa [hrec_canon]
    · rintro ⟨h, F, hact, hF, hmont⟩
      have hrecF : recovered F = countAt riemannZeta := by
        ext t
        have heq := OMA.P_mo_396531.fits_eqOn_canonicalF hW hact hF
        simp only [recovered, OMA.P_mo_396531.countAt_eq_of_eqOn heq t]
        omega
      rwa [← hrecF]
  · intro h hact
    refine ⟨⟨_, OMA.P_mo_396531.fits_canonicalF W h⟩, fun F hF => ?_, ?_⟩
    · have heq := OMA.P_mo_396531.fits_eqOn_canonicalF hW hact hF
      have hrecF : recovered F = countAt riemannZeta := by
        ext t
        simp only [recovered, OMA.P_mo_396531.countAt_eq_of_eqOn heq t]
        omega
      refine ⟨fun b => ?_, OMA.P_mo_396531.countAt_eq_of_eqOn heq, fun K => by rw [hrecF]⟩
      ext t
      have hFt := heq (OMA.P_mo_396531.line_mem_strip t)
      simp only [mem_setOf_eq, OMA.P_mo_396531.mem_high_iff]
      rw [hFt]
      dsimp only
      rw [OMA.P_mo_396531.canonicalF_line, Complex.ofReal_re]
    · constructor
      · intro hmont
        refine ⟨_, OMA.P_mo_396531.fits_canonicalF W h, ?_⟩
        rwa [hrec_canon]
      · rintro ⟨F, hF, hmont⟩
        have heq := OMA.P_mo_396531.fits_eqOn_canonicalF hW hact hF
        have hrecF : recovered F = countAt riemannZeta := by
          ext t
          simp only [recovered, OMA.P_mo_396531.countAt_eq_of_eqOn heq t]
          omega
        rwa [← hrecF]
