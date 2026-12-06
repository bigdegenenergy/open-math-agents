import OMAStatements.S_mo_79168

open MeasureTheory Set Filter
open scoped Topology
open OMA.S_mo_79168

namespace OMA.P_mo_79168

noncomputable section

def bump (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then x ^ 2 * (1 - x) ^ 2 else 0

def bump' (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then 2 * x * (1 - x) * (1 - 2 * x) else 0

lemma bump_eq_zero_of_le_zero {x : ℝ} (hx : x ≤ 0) : bump x = 0 := by
  unfold bump
  rw [if_neg]
  intro h
  linarith

lemma bump_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : bump x = 0 := by
  unfold bump
  rw [if_neg]
  intro h
  linarith

lemma bump_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    bump x = x ^ 2 * (1 - x) ^ 2 := by
  unfold bump
  exact if_pos hx

lemma bump'_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    bump' x = 2 * x * (1 - x) * (1 - 2 * x) := by
  unfold bump'
  exact if_pos hx

lemma hasDerivAt_bump (x : ℝ) : HasDerivAt bump (bump' x) x := by
  by_cases h1 : 0 < x ∧ x < 1
  · have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝 x := Ioo_mem_nhds h1.1 h1.2
    have heq : bump =ᶠ[𝓝 x] (fun y => y ^ 2 * (1 - y) ^ 2) := by
      filter_upwards [hmem] with y hy
      exact bump_of_mem_Ioo hy
    have hd : HasDerivAt (fun y : ℝ => y ^ 2 * (1 - y) ^ 2)
        (2 * x * (1 - x) * (1 - 2 * x)) x := by
      have h_id : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
      have h_sub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub h_id).congr_deriv (by norm_num)
      have h_sq1 : HasDerivAt (fun y : ℝ => y ^ 2) ((2 : ℕ) * x ^ (2 - 1) * 1) x :=
        h_id.pow 2
      have h_sq2 : HasDerivAt (fun y : ℝ => (1 - y) ^ 2) ((2 : ℕ) * (1 - x) ^ (2 - 1) * (-1)) x :=
        h_sub.pow 2
      exact (h_sq1.mul h_sq2).congr_deriv (by norm_num; ring)
    rw [bump'_of_mem_Ioo h1]
    exact hd.congr_of_eventuallyEq heq
  · by_cases h2 : x < 0
    · have heq : bump =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [Iio_mem_nhds h2] with y hy
        exact bump_eq_zero_of_le_zero hy.le
      have h0 : bump' x = 0 := by
        unfold bump'
        rw [if_neg h1]
      rw [h0]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq
    · by_cases h3 : 1 < x
      · have heq : bump =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
          filter_upwards [Ioi_mem_nhds h3] with y hy
          exact bump_eq_zero_of_one_le hy.le
        have h0 : bump' x = 0 := by
          unfold bump'
          rw [if_neg h1]
        rw [h0]
        exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq
      · have hx01 : x = 0 ∨ x = 1 := by
          push_neg at h1 h2 h3
          by_cases hx0 : x = 0
          · exact Or.inl hx0
          · have hxpos : 0 < x := lt_of_le_of_ne h2 (Ne.symm hx0)
            have hxge1 : 1 ≤ x := h1 hxpos
            exact Or.inr (le_antisymm h3 hxge1)
        have h0 : bump' x = 0 := by
          unfold bump'
          rw [if_neg h1]
        rw [h0, hasDerivAt_iff_tendsto_slope_zero]
        rcases hx01 with rfl | rfl
        · have hb0 : bump 0 = 0 := bump_eq_zero_of_le_zero le_rfl
          simp only [zero_add, hb0, sub_zero, smul_eq_mul]
          refine squeeze_zero_norm' (a := fun t : ℝ => |t|) ?_ ?_
          · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with t ht
            rw [Real.norm_eq_abs]
            by_cases ht0 : 0 < t ∧ t < 1
            · rw [bump_of_mem_Ioo ht0, abs_mul, abs_inv, abs_of_pos ht0.1]
              have h1t : 0 ≤ 1 - t := by linarith
              rw [abs_of_nonneg (by positivity)]
              have hsq : (1 - t) ^ 2 ≤ 1 := by nlinarith
              calc
                t⁻¹ * (t ^ 2 * (1 - t) ^ 2) = t * (1 - t) ^ 2 := by field_simp
                _ ≤ t * 1 := by nlinarith
                _ = t := by ring
            · unfold bump
              rw [if_neg ht0, mul_zero, abs_zero]
              exact abs_nonneg t
          · have : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 |0|) := continuous_abs.continuousAt
            simpa using this.mono_left nhdsWithin_le_nhds
        · have hb1 : bump 1 = 0 := bump_eq_zero_of_one_le le_rfl
          simp only [hb1, sub_zero, smul_eq_mul]
          refine squeeze_zero_norm' (a := fun t : ℝ => |t|) ?_ ?_
          · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with t ht
            rw [Real.norm_eq_abs]
            by_cases ht0 : 0 < 1 + t ∧ 1 + t < 1
            · rw [bump_of_mem_Ioo ht0, abs_mul, abs_inv]
              have htneg : t < 0 := by linarith
              have habs : |t| = -t := abs_of_neg htneg
              rw [habs, abs_of_nonneg (by positivity : 0 ≤ (1 + t) ^ 2 * (1 - (1 + t)) ^ 2)]
              have h1t : (1 + t) ^ 2 ≤ 1 := by nlinarith
              have hsimp : (1 - (1 + t)) ^ 2 = (-t) ^ 2 := by ring
              rw [hsimp]
              calc
                (-t)⁻¹ * ((1 + t) ^ 2 * (-t) ^ 2) = (-t) * (1 + t) ^ 2 := by
                  have hne : (-t) ≠ 0 := by linarith
                  field_simp
                _ ≤ (-t) * 1 := by nlinarith
                _ = -t := by ring
            · unfold bump
              rw [if_neg ht0, mul_zero, abs_zero]
              exact abs_nonneg t
          · have : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 |0|) := continuous_abs.continuousAt
            simpa using this.mono_left nhdsWithin_le_nhds

lemma continuous_bump' : Continuous bump' := by
  unfold bump'
  refine Continuous.if ?_ (by fun_prop) continuous_const
  intro a ha
  have hfr : frontier (Ioo (0 : ℝ) 1) = ({0, 1} : Set ℝ) := by
    rw [frontier_Ioo (by norm_num : (0 : ℝ) < 1)]
  have ha' : a ∈ frontier (Ioo (0 : ℝ) 1) := ha
  rw [hfr] at ha'
  rcases ha' with rfl | rfl <;> ring

lemma deriv_bump_eq : deriv bump = bump' := by
  ext x
  exact (hasDerivAt_bump x).deriv

lemma contDiff_bump : ContDiff ℝ 1 bump := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_bump x).differentiableAt, ?_⟩
  rw [deriv_bump_eq]
  exact continuous_bump'

lemma hasCompactSupport_bump : HasCompactSupport bump := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hnot
  apply hx
  by_cases h0 : x ≤ 0
  · exact bump_eq_zero_of_le_zero h0
  · push_neg at h0
    have h1 : 1 ≤ x := by
      by_contra hlt
      push_neg at hlt
      exact hnot ⟨h0.le, hlt.le⟩
    exact bump_eq_zero_of_one_le h1

lemma integral_sq_bump_pos : 0 < ∫ x, (bump x) ^ 2 := by
  have hcompl : ∀ x, x ∉ Ioc (0 : ℝ) 1 → (bump x) ^ 2 = 0 := by
    intro x hx
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hle | hgt
    · rw [bump_eq_zero_of_le_zero hle, zero_pow two_ne_zero]
    · rw [bump_eq_zero_of_one_le hgt.le, zero_pow two_ne_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) ?_ ?_ ?_
  · exact (contDiff_bump.continuous.pow 2).continuousOn
  · intro x _
    exact sq_nonneg _
  · refine ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [bump_of_mem_Ioo ⟨by norm_num, by norm_num⟩]
    norm_num

lemma integral_sq_deriv_bump_pos : 0 < ∫ x, (deriv bump x) ^ 2 := by
  rw [deriv_bump_eq]
  have hcompl : ∀ x, x ∉ Ioc (0 : ℝ) 1 → (bump' x) ^ 2 = 0 := by
    intro x hx
    unfold bump'
    rw [if_neg]
    · norm_num
    · rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
      intro h
      rcases hx with hle | hgt <;> linarith
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) ?_ ?_ ?_
  · exact (continuous_bump'.pow 2).continuousOn
  · intro x _
    exact sq_nonneg _
  · refine ⟨(1 / 4 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [bump'_of_mem_Ioo ⟨by norm_num, by norm_num⟩]
    norm_num

def scaledBump (a lam : ℝ) (x : ℝ) : ℝ := bump (lam * (x - a))

lemma contDiff_scaledBump (a lam : ℝ) : ContDiff ℝ 1 (scaledBump a lam) := by
  unfold scaledBump
  exact contDiff_bump.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

lemma scaledBump_eq_zero_of_not_mem {a lam x : ℝ} (hlam : 0 < lam)
    (hx : x ∉ Ioo a (a + lam⁻¹)) : scaledBump a lam x = 0 := by
  unfold scaledBump
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
  rcases hx with hle | hge
  · apply bump_eq_zero_of_le_zero
    nlinarith
  · apply bump_eq_zero_of_one_le
    have : lam * (x - a) ≥ lam * lam⁻¹ := by nlinarith
    rw [mul_inv_cancel₀ hlam.ne'] at this
    exact this

lemma hasCompactSupport_scaledBump (a lam : ℝ) (hlam : 0 < lam) :
    HasCompactSupport (scaledBump a lam) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := a + lam⁻¹)) ?_
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hnot
  apply hx
  apply scaledBump_eq_zero_of_not_mem hlam
  intro hmem
  exact hnot ⟨hmem.1.le, hmem.2.le⟩

lemma deriv_scaledBump (a lam x : ℝ) :
    deriv (scaledBump a lam) x = lam * deriv bump (lam * (x - a)) := by
  have h1 : HasDerivAt (fun y : ℝ => lam * (y - a)) lam x := by
    simpa using (hasDerivAt_id x |>.sub_const a).const_mul lam
  have h2 : HasDerivAt bump (deriv bump (lam * (x - a))) (lam * (x - a)) := by
    rw [deriv_bump_eq]
    exact hasDerivAt_bump (lam * (x - a))
  have hcomp := (h2.comp x h1).deriv
  change deriv (scaledBump a lam) x = deriv bump (lam * (x - a)) * lam at hcomp
  rw [hcomp, mul_comm]

lemma integral_sq_scaledBump (a lam : ℝ) (hlam : 0 < lam) :
    ∫ x, (scaledBump a lam x) ^ 2 = lam⁻¹ * (∫ y, (bump y) ^ 2) := by
  unfold scaledBump
  have h1 : (∫ x, (bump (lam * (x - a))) ^ 2) = ∫ x, (bump (lam * x)) ^ 2 := by
    simpa using MeasureTheory.integral_sub_right_eq_self (fun x => (bump (lam * x)) ^ 2) a
  rw [h1]
  have h2 := MeasureTheory.Measure.integral_comp_mul_left (fun y => (bump y) ^ 2) lam
  rw [h2, abs_of_pos (inv_pos.mpr hlam), smul_eq_mul]

lemma integral_sq_deriv_scaledBump (a lam : ℝ) (hlam : 0 < lam) :
    ∫ x, (deriv (scaledBump a lam) x) ^ 2 = lam * (∫ y, (deriv bump y) ^ 2) := by
  have hfun : (fun x => (deriv (scaledBump a lam) x) ^ 2) =
      fun x => lam ^ 2 * (deriv bump (lam * (x - a))) ^ 2 := by
    ext x
    rw [deriv_scaledBump, mul_pow]
  rw [hfun, integral_const_mul]
  have h1 : (∫ x, (deriv bump (lam * (x - a))) ^ 2) = ∫ x, (deriv bump (lam * x)) ^ 2 := by
    simpa using MeasureTheory.integral_sub_right_eq_self (fun x => (deriv bump (lam * x)) ^ 2) a
  rw [h1]
  have h2 := MeasureTheory.Measure.integral_comp_mul_left (fun y => (deriv bump y) ^ 2) lam
  rw [h2, abs_of_pos (inv_pos.mpr hlam), smul_eq_mul]
  have hne : lam ≠ 0 := hlam.ne'
  field_simp

lemma exists_support_bound {u : ℝ → ℝ} (hu : HasCompactSupport u) (B : ℝ) :
    ∃ R : ℝ, max B 1 < R ∧ ∀ x : ℝ, R ≤ |x| → u x = 0 ∧ deriv u x = 0 := by
  obtain ⟨R0, hR0⟩ := hu.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max (max B 1) R0 + 1, ?_, ?_⟩
  · linarith [le_max_left (max B 1) R0]
  · intro x hx
    have hnot : x ∉ tsupport u := by
      intro hmem
      have hcb := hR0 hmem
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hcb
      linarith [le_max_right (max B 1) R0]
    have hzero : u =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    refine ⟨hzero.eq_of_nhds, ?_⟩
    rw [hzero.deriv_eq]
    simp

lemma integrable_deriv_sq {u : ℝ → ℝ} (hu1 : ContDiff ℝ 1 u) (hu2 : HasCompactSupport u) :
    Integrable (fun x => (deriv u x) ^ 2) := by
  have hc : Continuous (fun x => (deriv u x) ^ 2) :=
    ((contDiff_one_iff_deriv.mp hu1).2).pow 2
  have hcs : HasCompactSupport (fun x => (deriv u x) ^ 2) :=
    HasCompactSupport.comp_left (g := fun y : ℝ => y ^ 2) hu2.deriv (by norm_num)
  exact hc.integrable_of_hasCompactSupport hcs

lemma integrable_sq {u : ℝ → ℝ} (hu1 : ContDiff ℝ 1 u) (hu2 : HasCompactSupport u) :
    Integrable (fun x => (u x) ^ 2) := by
  have hc : Continuous (fun x => (u x) ^ 2) := hu1.continuous.pow 2
  have hcs : HasCompactSupport (fun x => (u x) ^ 2) :=
    HasCompactSupport.comp_left (g := fun y : ℝ => y ^ 2) hu2 (by norm_num)
  exact hc.integrable_of_hasCompactSupport hcs

lemma integrable_mul_deriv {u : ℝ → ℝ} (hu1 : ContDiff ℝ 1 u) (hu2 : HasCompactSupport u) :
    Integrable (fun x => 2 * u x * deriv u x) := by
  have hc : Continuous (fun x => 2 * u x * deriv u x) :=
    (continuous_const.mul hu1.continuous).mul (contDiff_one_iff_deriv.mp hu1).2
  have hcs : HasCompactSupport (fun x => 2 * u x * deriv u x) :=
    (hu2.mul_left).mul_right
  exact hc.integrable_of_hasCompactSupport hcs

lemma integral_mul_deriv_eq_zero {u : ℝ → ℝ} (hu1 : ContDiff ℝ 1 u) (hu2 : HasCompactSupport u) :
    ∫ x, 2 * u x * deriv u x = 0 := by
  obtain ⟨R, hR, hzero⟩ := exists_support_bound hu2 1
  have hRpos : 0 < R := by linarith [le_max_right (1 : ℝ) 1]
  have hcompl : ∀ x, x ∉ Ioc (-R) R → 2 * u x * deriv u x = 0 := by
    intro x hx
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
    have hge : R ≤ |x| := by
      rcases hx with hle | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [(hzero x hge).1, mul_zero, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  rw [← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have hderiv : ∀ x ∈ uIcc (-R) R, HasDerivAt (fun y => (u y) ^ 2) (2 * u x * deriv u x) x := by
    intro x _
    have hd : HasDerivAt u (deriv u x) x :=
      ((contDiff_one_iff_deriv.mp hu1).1 x).hasDerivAt
    have hsq : HasDerivAt (fun y => (u y) ^ 2) ((2 : ℕ) * u x ^ (2 - 1) * deriv u x) x := hd.pow 2
    exact hsq.congr_deriv (by norm_num)
  have hint : IntervalIntegrable (fun x => 2 * u x * deriv u x) volume (-R) R :=
    (integrable_mul_deriv hu1 hu2).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hR1 : u R = 0 := (hzero R (by rw [abs_of_pos hRpos])).1
  have hR2 : u (-R) = 0 := (hzero (-R) (by rw [abs_neg, abs_of_pos hRpos])).1
  rw [hR1, hR2]
  ring

lemma energy_scaledBump (a lam : ℝ) (hlam : 0 < lam) :
    energy (scaledBump a lam) =
      lam * (∫ y, (deriv bump y) ^ 2) + lam⁻¹ * (∫ y, (bump y) ^ 2) := by
  unfold energy
  rw [integral_add (integrable_deriv_sq (contDiff_scaledBump a lam) (hasCompactSupport_scaledBump a lam hlam))
    (integrable_sq (contDiff_scaledBump a lam) (hasCompactSupport_scaledBump a lam hlam))]
  rw [integral_sq_deriv_scaledBump a lam hlam, integral_sq_scaledBump a lam hlam]

lemma energy_scaledBump_pos (a lam : ℝ) (hlam : 0 < lam) :
    0 < energy (scaledBump a lam) := by
  rw [energy_scaledBump a lam hlam]
  have h1 : 0 < lam * (∫ y, (deriv bump y) ^ 2) := mul_pos hlam integral_sq_deriv_bump_pos
  have h2 : 0 < lam⁻¹ * (∫ y, (bump y) ^ 2) := mul_pos (inv_pos.mpr hlam) integral_sq_bump_pos
  linarith

lemma residual_scaledBump_of_const {g : ℝ → ℝ} {a lam c : ℝ} (hlam : 0 < lam)
    (hg : ∀ x ∈ Ioo a (a + lam⁻¹), g x = c) :
    OMA.S_mo_79168.residual g (scaledBump a lam) =
      lam * (∫ y, (deriv bump y) ^ 2) + c ^ 2 * (lam⁻¹ * (∫ y, (bump y) ^ 2)) := by
  unfold OMA.S_mo_79168.residual
  set u := scaledBump a lam
  have hu1 : ContDiff ℝ 1 u := contDiff_scaledBump a lam
  have hu2 : HasCompactSupport u := hasCompactSupport_scaledBump a lam hlam
  have hfun : (fun x => (deriv u x + g x * u x) ^ 2) =
      fun x => ((deriv u x) ^ 2 + c ^ 2 * (u x) ^ 2) + c * (2 * u x * deriv u x) := by
    ext x
    by_cases hx : x ∈ Ioo a (a + lam⁻¹)
    · rw [hg x hx]
      ring
    · have huz : u x = 0 := scaledBump_eq_zero_of_not_mem hlam hx
      rw [huz]
      ring
  rw [hfun]
  have hi1 := integrable_deriv_sq hu1 hu2
  have hi2 := (integrable_sq hu1 hu2).const_mul (c ^ 2)
  have hi3 := (integrable_mul_deriv hu1 hu2).const_mul c
  have hi12 : Integrable (fun x => (deriv u x) ^ 2 + c ^ 2 * (u x) ^ 2) := hi1.add hi2
  rw [integral_add hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_mul_deriv_eq_zero hu1 hu2, mul_zero, add_zero]
  rw [integral_sq_deriv_scaledBump a lam hlam, integral_sq_scaledBump a lam hlam]

lemma ratio_scaledBump_mem {g : ℝ → ℝ} {a lam c : ℝ} (hlam : 0 < lam)
    (hg : ∀ x ∈ Ioo a (a + lam⁻¹), g x = c) :
    (lam ^ 2 * (∫ y, (deriv bump y) ^ 2) + c ^ 2 * (∫ y, (bump y) ^ 2)) /
      (lam ^ 2 * (∫ y, (deriv bump y) ^ 2) + (∫ y, (bump y) ^ 2)) ∈ ratios g := by
  refine ⟨scaledBump a lam, contDiff_scaledBump a lam, hasCompactSupport_scaledBump a lam hlam,
    energy_scaledBump_pos a lam hlam, ?_⟩
  rw [residual_scaledBump_of_const hlam hg, energy_scaledBump a lam hlam]
  set A := ∫ y, (deriv bump y) ^ 2
  set B := ∫ y, (bump y) ^ 2
  have hne : lam ≠ 0 := hlam.ne'
  have hden : lam * A + lam⁻¹ * B ≠ 0 := by
    have hA := integral_sq_deriv_bump_pos
    have hB := integral_sq_bump_pos
    positivity
  have hden2 : lam ^ 2 * A + B ≠ 0 := by
    have hA := integral_sq_deriv_bump_pos
    have hB := integral_sq_bump_pos
    positivity
  field_simp

lemma ratios_bddBelow (g : ℝ → ℝ) : BddBelow (ratios g) := by
  refine ⟨0, ?_⟩
  rintro r ⟨u, _, _, he, rfl⟩
  exact div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) he.le

lemma coercivitySq_le_one_and_sq {g : ℝ → ℝ} {c : ℝ}
    (hray : ∀ lam > 0, ∃ a : ℝ, ∀ x ∈ Ioo a (a + lam⁻¹), g x = c) :
    coercivitySq g ≤ 1 ∧ coercivitySq g ≤ c ^ 2 := by
  set A := ∫ y, (deriv bump y) ^ 2
  set B := ∫ y, (bump y) ^ 2
  have hA : 0 < A := integral_sq_deriv_bump_pos
  have hB : 0 < B := integral_sq_bump_pos
  have hle : ∀ lam > 0, coercivitySq g ≤ (lam ^ 2 * A + c ^ 2 * B) / (lam ^ 2 * A + B) := by
    intro lam hlam
    obtain ⟨a, ha⟩ := hray lam hlam
    exact csInf_le (ratios_bddBelow g) (ratio_scaledBump_mem hlam ha)
  constructor
  · have htend : Tendsto (fun lam : ℝ => (lam ^ 2 * A + c ^ 2 * B) / (lam ^ 2 * A + B))
        atTop (𝓝 1) := by
      have heq : (fun lam : ℝ => (lam ^ 2 * A + c ^ 2 * B) / (lam ^ 2 * A + B)) =ᶠ[atTop]
          fun lam : ℝ => (A + c ^ 2 * B * (lam ^ 2)⁻¹) / (A + B * (lam ^ 2)⁻¹) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        have hne : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
        field_simp
      rw [tendsto_congr' heq]
      have hinv : Tendsto (fun lam : ℝ => (lam ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have hnum : Tendsto (fun lam : ℝ => A + c ^ 2 * B * (lam ^ 2)⁻¹) atTop (𝓝 (A + c ^ 2 * B * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
      have hden : Tendsto (fun lam : ℝ => A + B * (lam ^ 2)⁻¹) atTop (𝓝 (A + B * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
      have hdiv : Tendsto (fun lam : ℝ => (A + c ^ 2 * B * (lam ^ 2)⁻¹) / (A + B * (lam ^ 2)⁻¹))
          atTop (𝓝 ((A + c ^ 2 * B * 0) / (A + B * 0))) :=
        hnum.div hden (by simp [hA.ne'])
      simpa [div_self hA.ne'] using hdiv
    exact ge_of_tendsto htend (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam; exact hle lam hlam)
  · have htend : Tendsto (fun lam : ℝ => (lam ^ 2 * A + c ^ 2 * B) / (lam ^ 2 * A + B))
        (𝓝[>] (0 : ℝ)) (𝓝 (c ^ 2)) := by
      have hcont : ContinuousAt (fun lam : ℝ => (lam ^ 2 * A + c ^ 2 * B) / (lam ^ 2 * A + B)) 0 := by
        refine ContinuousAt.div ?_ ?_ ?_
        · fun_prop
        · fun_prop
        · simp [hB.ne']
      have hval : ((0 : ℝ) ^ 2 * A + c ^ 2 * B) / ((0 : ℝ) ^ 2 * A + B) = c ^ 2 := by
        simp [hB.ne']
      have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [hval] at ht
    exact ge_of_tendsto htend (by filter_upwards [self_mem_nhdsWithin] with lam hlam; exact hle lam hlam)

lemma coercivitySq_le_min {f : ℝ → ℝ} {T cMinus cPlus s : ℝ}
    (hT : 0 < T) (hs : T < s)
    (hminus : ∀ x < -T, f x = cMinus) (hplus : ∀ x > T, f x = cPlus) :
    coercivitySq (fun x => f (s * x)) ≤ min 1 (min (cMinus ^ 2) (cPlus ^ 2)) := by
  have hspos : 0 < s := lt_trans hT hs
  have h1 : coercivitySq (fun x => f (s * x)) ≤ 1 ∧ coercivitySq (fun x => f (s * x)) ≤ cPlus ^ 2 := by
    refine coercivitySq_le_one_and_sq ?_
    intro lam hlam
    refine ⟨1, ?_⟩
    intro x hx
    apply hplus
    nlinarith [hx.1]
  have h2 : coercivitySq (fun x => f (s * x)) ≤ 1 ∧ coercivitySq (fun x => f (s * x)) ≤ cMinus ^ 2 := by
    refine coercivitySq_le_one_and_sq ?_
    intro lam hlam
    refine ⟨-1 - lam⁻¹, ?_⟩
    intro x hx
    apply hminus
    have : x < -1 := by linarith [hx.2]
    nlinarith
  exact le_min h1.1 (le_min h2.2 h1.2)

lemma sq_le_energy {u : ℝ → ℝ} (hu1 : ContDiff ℝ 1 u) (hu2 : HasCompactSupport u) (y : ℝ) :
    (u y) ^ 2 ≤ energy u := by
  obtain ⟨R, hR, hzero⟩ := exists_support_bound hu2 |y|
  have hRy : -R ≤ y := by
    have : |y| < R := lt_of_le_of_lt (le_max_left |y| 1) hR
    linarith [neg_abs_le y]
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_trans (le_max_right |y| 1) hR.le)
  have hderiv : ∀ x ∈ uIcc (-R) y, HasDerivAt (fun t => (u t) ^ 2) (2 * u x * deriv u x) x := by
    intro x _
    have hd : HasDerivAt u (deriv u x) x :=
      ((contDiff_one_iff_deriv.mp hu1).1 x).hasDerivAt
    have hsq : HasDerivAt (fun t => (u t) ^ 2) ((2 : ℕ) * u x ^ (2 - 1) * deriv u x) x := hd.pow 2
    exact hsq.congr_deriv (by norm_num)
  have hint1 : IntervalIntegrable (fun x => 2 * u x * deriv u x) volume (-R) y :=
    (integrable_mul_deriv hu1 hu2).intervalIntegrable
  have hint2 : IntervalIntegrable (fun x => (deriv u x) ^ 2 + (u x) ^ 2) volume (-R) y :=
    ((integrable_deriv_sq hu1 hu2).add (integrable_sq hu1 hu2)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1
  have huR : u (-R) = 0 := (hzero (-R) (by rw [abs_neg, abs_of_pos hRpos])).1
  have hsqeq : (u y) ^ 2 = ∫ x in (-R)..y, 2 * u x * deriv u x := by
    rw [hftc, huR]
    ring
  rw [hsqeq]
  calc
    ∫ x in (-R)..y, 2 * u x * deriv u x
      ≤ ∫ x in (-R)..y, ((deriv u x) ^ 2 + (u x) ^ 2) := by
        refine intervalIntegral.integral_mono_on hRy hint1 hint2 ?_
        intro x _
        nlinarith [sq_nonneg (deriv u x - u x)]
    _ = ∫ x in Ioc (-R) y, ((deriv u x) ^ 2 + (u x) ^ 2) :=
        intervalIntegral.integral_of_le hRy
    _ ≤ ∫ x, ((deriv u x) ^ 2 + (u x) ^ 2) := by
        refine setIntegral_le_integral ((integrable_deriv_sq hu1 hu2).add (integrable_sq hu1 hu2)) ?_
        exact Eventually.of_forall (fun x => by positivity)

lemma eq_at_neg_T {f : ℝ → ℝ} {T cMinus : ℝ} (hcont : Continuous f)
    (hminus : ∀ x < -T, f x = cMinus) : f (-T) = cMinus := by
  have h1 : Tendsto f (𝓝[<] (-T)) (𝓝 (f (-T))) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto f (𝓝[<] (-T)) (𝓝 cMinus) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hminus x hx).symm
  exact tendsto_nhds_unique h1 h2

lemma eq_at_pos_T {f : ℝ → ℝ} {T cPlus : ℝ} (hcont : Continuous f)
    (hplus : ∀ x > T, f x = cPlus) : f T = cPlus := by
  have h1 : Tendsto f (𝓝[>] T) (𝓝 (f T)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto f (𝓝[>] T) (𝓝 cPlus) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hplus x hx).symm
  exact tendsto_nhds_unique h1 h2

set_option maxHeartbeats 800000 in
lemma residual_lower_bound {f : ℝ → ℝ} {T cMinus cPlus M s : ℝ}
    (hT : 0 < T) (hcMinus : 0 < cMinus) (hcPlus : cPlus < 0)
    (hcont : Continuous f)
    (hminus : ∀ x < -T, f x = cMinus) (hplus : ∀ x > T, f x = cPlus)
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ Icc (-T) T, |f x| ≤ M)
    (hs : 0 < s)
    {u : ℝ → ℝ} (hu1 : ContDiff ℝ 1 u) (hu2 : HasCompactSupport u) :
    (min 1 (min (cMinus ^ 2) (cPlus ^ 2)) * (1 - 2 * T / s) -
      2 * M * Real.sqrt (2 * T / s)) * energy u ≤
      residual (fun x => f (s * x)) u := by
  set a := T / s
  have ha : 0 < a := div_pos hT hs
  set g : ℝ → ℝ := fun x => f (s * x)
  set m := min 1 (min (cMinus ^ 2) (cPlus ^ 2))
  have hm0 : 0 ≤ m := by
    refine le_min zero_le_one (le_min (sq_nonneg _) (sq_nonneg _))
  have hm1 : m ≤ 1 := min_le_left _ _
  have hm_minus : m ≤ cMinus ^ 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm_plus : m ≤ cPlus ^ 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hg_cont : Continuous g := hcont.comp (continuous_const.mul continuous_id)
  have hg_minus : ∀ x ≤ -a, g x = cMinus := by
    intro x hx
    rcases lt_or_eq_of_le hx with hlt | rfl
    · apply hminus
      have : s * x < s * (-a) := mul_lt_mul_of_pos_left hlt hs
      have hmul : s * (-a) = -T := by
        dsimp [a]
        field_simp [hs.ne']
      linarith
    · have hmul : s * (-a) = -T := by
        dsimp [a]
        field_simp [hs.ne']
      dsimp [g]
      rw [hmul]
      exact eq_at_neg_T hcont hminus
  have hg_plus : ∀ x ≥ a, g x = cPlus := by
    intro x hx
    rcases lt_or_eq_of_le hx with hlt | rfl
    · apply hplus
      have : s * a < s * x := mul_lt_mul_of_pos_left hlt hs
      have hmul : s * a = T := by
        dsimp [a]
        field_simp [hs.ne']
      linarith
    · have hmul : s * a = T := by
        dsimp [a]
        field_simp [hs.ne']
      dsimp [g]
      rw [hmul]
      exact eq_at_pos_T hcont hplus
  obtain ⟨R, hR, hzero⟩ := exists_support_bound hu2 a
  have haR : a < R := lt_of_le_of_lt (le_max_left a 1) hR
  have hRpos : 0 < R := lt_trans ha haR
  have huR : u R = 0 := (hzero R (by rw [abs_of_pos hRpos])).1
  have huNegR : u (-R) = 0 := (hzero (-R) (by rw [abs_neg, abs_of_pos hRpos])).1
  have hc_u : Continuous u := hu1.continuous
  have hc_du : Continuous (deriv u) := (contDiff_one_iff_deriv.mp hu1).2
  have hres_eq : OMA.S_mo_79168.residual g u = ∫ x in (-R)..R, (deriv u x + g x * u x) ^ 2 := by
    unfold OMA.S_mo_79168.residual
    have hcompl : ∀ x, x ∉ Ioc (-R) R → (deriv u x + g x * u x) ^ 2 = 0 := by
      intro x hx
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
      have hge : R ≤ |x| := by
        rcases hx with hle | hgt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [(hzero x hge).1, (hzero x hge).2]
      ring
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have henergy_eq : energy u = ∫ x in (-R)..R, ((deriv u x) ^ 2 + (u x) ^ 2) := by
    unfold energy
    have hcompl : ∀ x, x ∉ Ioc (-R) R → (deriv u x) ^ 2 + (u x) ^ 2 = 0 := by
      intro x hx
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
      have hge : R ≤ |x| := by
        rcases hx with hle | hgt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [(hzero x hge).1, (hzero x hge).2]
      ring
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have hi_main : IntervalIntegrable (fun x => (deriv u x) ^ 2 + (g x) ^ 2 * (u x) ^ 2) volume (-R) R :=
    ((hc_du.pow 2).add ((hg_cont.pow 2).mul (hc_u.pow 2))).intervalIntegrable (-R) R
  have hi_cross : IntervalIntegrable (fun x => g x * (2 * u x * deriv u x)) volume (-R) R :=
    (hg_cont.mul ((continuous_const.mul hc_u).mul hc_du)).intervalIntegrable (-R) R
  have hsplit : residual g u =
      (∫ x in (-R)..R, ((deriv u x) ^ 2 + (g x) ^ 2 * (u x) ^ 2)) +
      (∫ x in (-R)..R, g x * (2 * u x * deriv u x)) := by
    rw [hres_eq, ← intervalIntegral.integral_add hi_main hi_cross]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    ring
  -- Bound on ∫_{-a}^a (u x)^2
  have hu2_mid : ∫ x in (-a)..a, (u x) ^ 2 ≤ (2 * a) * energy u := by
    have hle : ∫ x in (-a)..a, (u x) ^ 2 ≤ ∫ x in (-a)..a, energy u := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((hc_u.pow 2).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) ?_
      intro x _
      exact sq_le_energy hu1 hu2 x
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  -- Bound on ∫_{-a}^a (deriv u x)^2
  have hdu2_mid : ∫ x in (-a)..a, (deriv u x) ^ 2 ≤ energy u := by
    calc
      ∫ x in (-a)..a, (deriv u x) ^ 2
        = ∫ x in Ioc (-a) a, (deriv u x) ^ 2 := intervalIntegral.integral_of_le (by linarith)
      _ ≤ ∫ x in Ioc (-a) a, ((deriv u x) ^ 2 + (u x) ^ 2) := by
          refine setIntegral_mono_on (integrable_deriv_sq hu1 hu2).integrableOn
            ((integrable_deriv_sq hu1 hu2).add (integrable_sq hu1 hu2)).integrableOn
            measurableSet_Ioc (fun x _ => by linarith [sq_nonneg (u x)])
      _ ≤ ∫ x, ((deriv u x) ^ 2 + (u x) ^ 2) :=
          setIntegral_le_integral ((integrable_deriv_sq hu1 hu2).add (integrable_sq hu1 hu2))
            (Eventually.of_forall (fun x => by positivity))
  -- Part 1: lower bound on ∫_{-R}^R ((deriv u)^2 + g^2 u^2)
  have hpart1 : m * (1 - 2 * a) * energy u ≤
      ∫ x in (-R)..R, ((deriv u x) ^ 2 + (g x) ^ 2 * (u x) ^ 2) := by
    have h1a : ∫ x in (-R)..R, (g x) ^ 2 * (u x) ^ 2 =
        (∫ x in (-R)..(-a), (g x) ^ 2 * (u x) ^ 2) +
        (∫ x in (-a)..a, (g x) ^ 2 * (u x) ^ 2) +
        (∫ x in a..R, (g x) ^ 2 * (u x) ^ 2) := by
      have hi_g2u2 : ∀ p q : ℝ, IntervalIntegrable (fun x => (g x) ^ 2 * (u x) ^ 2) volume p q :=
        fun p q => ((hg_cont.pow 2).mul (hc_u.pow 2)).intervalIntegrable p q
      rw [intervalIntegral.integral_add_adjacent_intervals (hi_g2u2 (-R) (-a)) (hi_g2u2 (-a) a),
        intervalIntegral.integral_add_adjacent_intervals (hi_g2u2 (-R) a) (hi_g2u2 a R)]
    have hleft : m * ∫ x in (-R)..(-a), (u x) ^ 2 ≤ ∫ x in (-R)..(-a), (g x) ^ 2 * (u x) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuous_const.mul (hc_u.pow 2)).intervalIntegrable _ _)
        (((hg_cont.pow 2).mul (hc_u.pow 2)).intervalIntegrable _ _) ?_
      intro x hx
      rw [hg_minus x hx.2]
      exact mul_le_mul_of_nonneg_right hm_minus (sq_nonneg _)
    have hright : m * ∫ x in a..R, (u x) ^ 2 ≤ ∫ x in a..R, (g x) ^ 2 * (u x) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuous_const.mul (hc_u.pow 2)).intervalIntegrable _ _)
        (((hg_cont.pow 2).mul (hc_u.pow 2)).intervalIntegrable _ _) ?_
      intro x hx
      rw [hg_plus x hx.1]
      exact mul_le_mul_of_nonneg_right hm_plus (sq_nonneg _)
    have hmid_nn : 0 ≤ ∫ x in (-a)..a, (g x) ^ 2 * (u x) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) (fun x _ => by positivity)
    have hu2_split : ∫ x in (-R)..R, (u x) ^ 2 =
        (∫ x in (-R)..(-a), (u x) ^ 2) + (∫ x in (-a)..a, (u x) ^ 2) + (∫ x in a..R, (u x) ^ 2) := by
      have hi : ∀ p q : ℝ, IntervalIntegrable (fun x => (u x) ^ 2) volume p q :=
        fun p q => (hc_u.pow 2).intervalIntegrable p q
      rw [intervalIntegral.integral_add_adjacent_intervals (hi (-R) (-a)) (hi (-a) a),
        intervalIntegral.integral_add_adjacent_intervals (hi (-R) a) (hi a R)]
    have hg2_lb : m * (∫ x in (-R)..R, (u x) ^ 2) - m * (2 * a) * energy u ≤
        ∫ x in (-R)..R, (g x) ^ 2 * (u x) ^ 2 := by
      have hmu2 : m * ∫ x in (-a)..a, (u x) ^ 2 ≤ m * ((2 * a) * energy u) :=
        mul_le_mul_of_nonneg_left hu2_mid hm0
      rw [hu2_split, h1a, mul_add, mul_add]
      linarith
    have hdu_lb : m * (∫ x in (-R)..R, (deriv u x) ^ 2) ≤ ∫ x in (-R)..R, (deriv u x) ^ 2 := by
      have hnn : 0 ≤ ∫ x in (-R)..R, (deriv u x) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) (fun x _ => sq_nonneg _)
      nlinarith
    have hi_du2 : IntervalIntegrable (fun x => (deriv u x) ^ 2) volume (-R) R :=
      (hc_du.pow 2).intervalIntegrable _ _
    have hi_u2 : IntervalIntegrable (fun x => (u x) ^ 2) volume (-R) R :=
      (hc_u.pow 2).intervalIntegrable _ _
    have hi_g2u2 : IntervalIntegrable (fun x => (g x) ^ 2 * (u x) ^ 2) volume (-R) R :=
      ((hg_cont.pow 2).mul (hc_u.pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi_du2 hi_g2u2]
    have hmul_eq : m * (1 - 2 * a) * energy u =
        m * ((∫ x in (-R)..R, (deriv u x) ^ 2) + (∫ x in (-R)..R, (u x) ^ 2)) -
        m * (2 * a) * energy u := by
      have h1 : m * (1 - 2 * a) * energy u = m * energy u - m * (2 * a) * energy u := by ring
      rw [h1, henergy_eq, intervalIntegral.integral_add hi_du2 hi_u2]
    rw [hmul_eq, mul_add]
    linarith
  -- Part 2: lower bound on ∫_{-R}^R g(x) * (2 u(x) u'(x))
  have hpart2 : -(2 * M * Real.sqrt (2 * a) * energy u) ≤
      ∫ x in (-R)..R, g x * (2 * u x * deriv u x) := by
    have h2split : ∫ x in (-R)..R, g x * (2 * u x * deriv u x) =
        (∫ x in (-R)..(-a), g x * (2 * u x * deriv u x)) +
        (∫ x in (-a)..a, g x * (2 * u x * deriv u x)) +
        (∫ x in a..R, g x * (2 * u x * deriv u x)) := by
      have hi : ∀ p q : ℝ, IntervalIntegrable (fun x => g x * (2 * u x * deriv u x)) volume p q :=
        fun p q => (hg_cont.mul ((continuous_const.mul hc_u).mul hc_du)).intervalIntegrable p q
      rw [intervalIntegral.integral_add_adjacent_intervals (hi (-R) (-a)) (hi (-a) a),
        intervalIntegral.integral_add_adjacent_intervals (hi (-R) a) (hi a R)]
    have h2left : 0 ≤ ∫ x in (-R)..(-a), g x * (2 * u x * deriv u x) := by
      have hcongr : ∫ x in (-R)..(-a), g x * (2 * u x * deriv u x) =
          ∫ x in (-R)..(-a), cMinus * (2 * u x * deriv u x) := by
        refine intervalIntegral.integral_congr (fun x hx => ?_)
        rw [uIcc_of_le (by linarith)] at hx
        rw [hg_minus x hx.2]
      rw [hcongr, intervalIntegral.integral_const_mul]
      have hderiv : ∀ x ∈ uIcc (-R) (-a), HasDerivAt (fun y => (u y) ^ 2) (2 * u x * deriv u x) x := by
        intro x _
        have hd : HasDerivAt u (deriv u x) x := ((contDiff_one_iff_deriv.mp hu1).1 x).hasDerivAt
        have hsq : HasDerivAt (fun y => (u y) ^ 2) ((2 : ℕ) * u x ^ (2 - 1) * deriv u x) x := hd.pow 2
        exact hsq.congr_deriv (by norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((integrable_mul_deriv hu1 hu2).intervalIntegrable), huNegR]
      have : 0 ≤ (u (-a)) ^ 2 := sq_nonneg _
      nlinarith
    have h2right : 0 ≤ ∫ x in a..R, g x * (2 * u x * deriv u x) := by
      have hcongr : ∫ x in a..R, g x * (2 * u x * deriv u x) =
          ∫ x in a..R, cPlus * (2 * u x * deriv u x) := by
        refine intervalIntegral.integral_congr (fun x hx => ?_)
        rw [uIcc_of_le (by linarith)] at hx
        rw [hg_plus x hx.1]
      rw [hcongr, intervalIntegral.integral_const_mul]
      have hderiv : ∀ x ∈ uIcc a R, HasDerivAt (fun y => (u y) ^ 2) (2 * u x * deriv u x) x := by
        intro x _
        have hd : HasDerivAt u (deriv u x) x := ((contDiff_one_iff_deriv.mp hu1).1 x).hasDerivAt
        have hsq : HasDerivAt (fun y => (u y) ^ 2) ((2 : ℕ) * u x ^ (2 - 1) * deriv u x) x := hd.pow 2
        exact hsq.congr_deriv (by norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((integrable_mul_deriv hu1 hu2).intervalIntegrable), huR]
      have : 0 ≤ (u a) ^ 2 := sq_nonneg _
      nlinarith
    have h2mid : -(2 * M * Real.sqrt (2 * a) * energy u) ≤
        ∫ x in (-a)..a, g x * (2 * u x * deriv u x) := by
      set α := Real.sqrt (2 * a)
      have hα : 0 < α := Real.sqrt_pos.mpr (by linarith)
      have hpt : ∀ x ∈ Icc (-a) a,
          -(M * (α * (deriv u x) ^ 2 + α⁻¹ * (u x) ^ 2)) ≤ g x * (2 * u x * deriv u x) := by
        intro x hx
        have hsx : s * x ∈ Icc (-T) T := by
          have hmul : s * a = T := by
            dsimp [a]
            field_simp [hs.ne']
          constructor <;> nlinarith [hx.1, hx.2]
        have hgx : |g x| ≤ M := hM (s * x) hsx
        have habs_le : |g x * (2 * u x * deriv u x)| ≤ M * (α * (deriv u x) ^ 2 + α⁻¹ * (u x) ^ 2) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hyoung : 2 * |u x| * |deriv u x| ≤ α * (deriv u x) ^ 2 + α⁻¹ * (u x) ^ 2 := by
            have hsq : 0 ≤ (α * |deriv u x| - |u x|) ^ 2 := sq_nonneg _
            have h1 : 2 * α * |u x| * |deriv u x| ≤ α ^ 2 * (deriv u x) ^ 2 + (u x) ^ 2 := by
              nlinarith [sq_abs (deriv u x), sq_abs (u x)]
            have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα.le)
            have hne : α ≠ 0 := hα.ne'
            have hL : α⁻¹ * (2 * α * |u x| * |deriv u x|) = 2 * |u x| * |deriv u x| := by field_simp
            have hR : α⁻¹ * (α ^ 2 * (deriv u x) ^ 2 + (u x) ^ 2) =
                α * (deriv u x) ^ 2 + α⁻¹ * (u x) ^ 2 := by field_simp
            linarith
          calc
            |g x| * (2 * |u x| * |deriv u x|)
              ≤ M * (2 * |u x| * |deriv u x|) :=
                mul_le_mul_of_nonneg_right hgx (by positivity)
            _ ≤ M * (α * (deriv u x) ^ 2 + α⁻¹ * (u x) ^ 2) :=
                mul_le_mul_of_nonneg_left hyoung hM0
        linarith [neg_abs_le (g x * (2 * u x * deriv u x))]
      have hint_a : IntervalIntegrable (fun x => α * (deriv u x) ^ 2) volume (-a) a :=
        (continuous_const.mul (hc_du.pow 2)).intervalIntegrable _ _
      have hint_b : IntervalIntegrable (fun x => α⁻¹ * (u x) ^ 2) volume (-a) a :=
        (continuous_const.mul (hc_u.pow 2)).intervalIntegrable _ _
      have hint_lb : IntervalIntegrable
          (fun x => -(M * (α * (deriv u x) ^ 2 + α⁻¹ * (u x) ^ 2))) volume (-a) a :=
        (((continuous_const.mul (hc_du.pow 2)).add (continuous_const.mul (hc_u.pow 2))).const_mul M).neg.intervalIntegrable _ _
      have hint_rhs : IntervalIntegrable (fun x => g x * (2 * u x * deriv u x)) volume (-a) a :=
        (hg_cont.mul ((continuous_const.mul hc_u).mul hc_du)).intervalIntegrable _ _
      have hmono := intervalIntegral.integral_mono_on (by linarith) hint_lb hint_rhs hpt
      have hcalc : ∫ x in (-a)..a, -(M * (α * (deriv u x) ^ 2 + α⁻¹ * (u x) ^ 2)) =
          -(M * (α * (∫ x in (-a)..a, (deriv u x) ^ 2) + α⁻¹ * (∫ x in (-a)..a, (u x) ^ 2))) := by
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add hint_a hint_b,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hcalc] at hmono
      have hα_mul : α⁻¹ * (2 * a) = α := by
        have hsq : α ^ 2 = 2 * a := Real.sq_sqrt (by linarith)
        have hne : α ≠ 0 := hα.ne'
        rw [← hsq]
        field_simp
      have hbound : α * (∫ x in (-a)..a, (deriv u x) ^ 2) + α⁻¹ * (∫ x in (-a)..a, (u x) ^ 2) ≤
          2 * α * energy u := by
        have h1 : α * (∫ x in (-a)..a, (deriv u x) ^ 2) ≤ α * energy u :=
          mul_le_mul_of_nonneg_left hdu2_mid hα.le
        have h2 : α⁻¹ * (∫ x in (-a)..a, (u x) ^ 2) ≤ α⁻¹ * ((2 * a) * energy u) :=
          mul_le_mul_of_nonneg_left hu2_mid (inv_nonneg.mpr hα.le)
        have h3 : α⁻¹ * ((2 * a) * energy u) = α * energy u := by
          rw [← mul_assoc, hα_mul]
        linarith
      have hMbound : M * (α * (∫ x in (-a)..a, (deriv u x) ^ 2) + α⁻¹ * (∫ x in (-a)..a, (u x) ^ 2)) ≤
          2 * M * α * energy u := by
        have := mul_le_mul_of_nonneg_left hbound hM0
        linarith
      linarith only [hmono, hMbound]
    linarith only [h2split, h2left, h2right, h2mid]
  have h2a : 2 * a = 2 * T / s := by
    dsimp [a]
    ring
  rw [hsplit]
  rw [h2a] at hpart1 hpart2
  linarith only [hpart1, hpart2]

lemma ratios_nonempty (g : ℝ → ℝ) : (ratios g).Nonempty := by
  refine ⟨residual g bump / energy bump, bump, contDiff_bump, hasCompactSupport_bump, ?_, rfl⟩
  have h := energy_scaledBump_pos 0 1 zero_lt_one
  have heq : scaledBump 0 1 = bump := by
    ext x
    unfold scaledBump
    simp
  rwa [heq] at h

end

end OMA.P_mo_79168

theorem OMA.solution : type_of% @OMA.S_mo_79168.main := by
  intro f T cMinus cPlus hT hcMinus hcPlus hcont hminus hplus
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-T) T) hcont.continuousOn
  set M' := max M 0
  have hM0 : 0 ≤ M' := le_max_right M 0
  have hM' : ∀ x ∈ Icc (-T) T, |f x| ≤ M' := by
    intro x hx
    exact le_trans (by simpa [Real.norm_eq_abs] using hM x hx) (le_max_left M 0)
  set m := min 1 (min (cMinus ^ 2) (cPlus ^ 2))
  have hm_pos : 0 < m := by
    refine lt_min zero_lt_one (lt_min ?_ ?_)
    · exact sq_pos_of_pos hcMinus
    · exact sq_pos_of_neg hcPlus
  have hcoerc : Tendsto (fun scale => coercivitySq (fun x => f (scale * x))) atTop (𝓝 m) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun scale => m * (1 - 2 * T / scale) - 2 * M' * Real.sqrt (2 * T / scale))
      (h := fun _ => m) ?_ tendsto_const_nhds ?_ ?_
    · have hdiv : Tendsto (fun scale : ℝ => 2 * T / scale) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h1 : Tendsto (fun scale : ℝ => m * (1 - 2 * T / scale)) atTop (𝓝 (m * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub hdiv)
      have h2 : Tendsto (fun scale : ℝ => 2 * M' * Real.sqrt (2 * T / scale)) atTop
          (𝓝 (2 * M' * Real.sqrt 0)) :=
        tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hdiv)
      simpa using h1.sub h2
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      refine le_csInf (OMA.P_mo_79168.ratios_nonempty _) ?_
      rintro r ⟨u, hu1, hu2, he, rfl⟩
      rw [le_div_iff₀ he]
      exact OMA.P_mo_79168.residual_lower_bound hT hcMinus hcPlus hcont hminus hplus hM0 hM' hs hu1 hu2
    · filter_upwards [eventually_gt_atTop T] with s hs
      exact OMA.P_mo_79168.coercivitySq_le_min hT hs hminus hplus
  have hcont_inv : ContinuousAt (fun y : ℝ => (Real.sqrt y)⁻¹) m := by
    refine ContinuousAt.inv₀ Real.continuous_sqrt.continuousAt ?_
    exact (Real.sqrt_pos.mpr hm_pos).ne'
  exact hcont_inv.tendsto.comp hcoerc
