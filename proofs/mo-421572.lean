import OMAStatements.S_mo_421572
import Mathlib

open OMA.S_mo_421572
open MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace OMA.P_mo_421572

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

noncomputable def e0 (n : ℕ) : E n := EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0

lemma norm_e0 (n : ℕ) : ‖e0 n‖ = 1 :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.norm_eq_one 0

lemma e0_apply_zero (n : ℕ) : (e0 n) 0 = 1 := by
  simp [e0, EuclideanSpace.basisFun_apply]

lemma e0_apply_succ (n : ℕ) (j : Fin n) : (e0 n) j.succ = 0 := by
  simp [e0, EuclideanSpace.basisFun_apply]

lemma add_smul_e0_apply_zero (n : ℕ) (x : E n) (t : ℝ) : (x + t • e0 n) 0 = x 0 + t := by
  simp [e0_apply_zero]

lemma add_smul_e0_apply_succ (n : ℕ) (x : E n) (t : ℝ) (j : Fin n) :
    (x + t • e0 n) j.succ = x j.succ := by
  simp [e0_apply_succ]

noncomputable def bump (t : ℝ) : ℝ := Real.smoothTransition (2 - 64 * t ^ 2)

lemma bump_contDiff : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

lemma bump_eq_one {t : ℝ} (ht : |t| ≤ 1 / 8) : bump t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsq : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    rw [← sq_abs t]
    nlinarith [abs_nonneg t]
  linarith

lemma bump_eq_zero {t : ℝ} (ht : 1 / 4 ≤ |t|) : bump t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : (1 / 4 : ℝ) ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs t]
    nlinarith [abs_nonneg t]
  linarith

lemma bump_nonneg (t : ℝ) : 0 ≤ bump t :=
  Real.smoothTransition.nonneg _

lemma bump_le_one (t : ℝ) : bump t ≤ 1 :=
  Real.smoothTransition.le_one _

noncomputable def eta (n : ℕ) (x : E n) : ℝ := ∏ i : Fin (n + 1), bump (x i)

lemma eta_contDiff (n : ℕ) : ContDiff ℝ ∞ (eta n) := by
  refine contDiff_prod fun i _ => bump_contDiff.comp ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) i).contDiff

lemma eta_eq_one {n : ℕ} {x : E n} (hx : ∀ i, |x i| ≤ 1 / 8) : eta n x = 1 := by
  unfold eta
  exact Finset.prod_eq_one fun i _ => bump_eq_one (hx i)

lemma eta_eq_zero {n : ℕ} {x : E n} (hx : ∃ i, 1 / 4 ≤ |x i|) : eta n x = 0 := by
  obtain ⟨i, hi⟩ := hx
  unfold eta
  exact Finset.prod_eq_zero (Finset.mem_univ i) (bump_eq_zero hi)

lemma eta_abs_le (n : ℕ) (x : E n) : |eta n x| ≤ 1 := by
  rw [abs_le]
  unfold eta
  constructor
  · have h : 0 ≤ ∏ i : Fin (n + 1), bump (x i) :=
      Finset.prod_nonneg fun i _ => bump_nonneg _
    linarith
  · exact Finset.prod_le_one (fun i _ => bump_nonneg _) (fun i _ => bump_le_one _)

lemma eta_hasCompactSupport (n : ℕ) : HasCompactSupport (eta n) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E n) (n + 1 : ℝ)) ?_
  intro x hx
  rw [Function.mem_support] at hx
  have hxi : ∀ i, |x i| < 1 / 4 := by
    intro i
    by_contra h
    push_neg at h
    exact hx (eta_eq_zero ⟨i, h⟩)
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (n + 1 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum : ∑ i : Fin (n + 1), ‖x i‖ ^ 2 ≤ ∑ _i : Fin (n + 1), (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (x i), hxi i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
    have hn : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
    push_cast at hsum
    have hn2 : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith
    linarith
  nlinarith [norm_nonneg x]

lemma eta_eq_one_on_ball {n : ℕ} {x : E n} (hx : ∀ i, |x i| < 1 / 8) :
    eta n =ᶠ[nhds x] fun _ => (1 : ℝ) := by
  have hopen : IsOpen {y : E n | ∀ i, |y i| < 1 / 8} := by
    have : {y : E n | ∀ i, |y i| < 1 / 8} =
        ⋂ i : Fin (n + 1), (fun y : E n => |y i|) ⁻¹' Set.Iio (1 / 8) := by
      ext y; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ i).abs)
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact eta_eq_one fun i => (hy i).le

lemma eta_eq_zero_on_out {n : ℕ} {x : E n} (hx : ∃ i, 1 / 4 < |x i|) :
    eta n =ᶠ[nhds x] fun _ => (0 : ℝ) := by
  obtain ⟨i, hi⟩ := hx
  have hopen : IsOpen {y : E n | 1 / 4 < |y i|} :=
    isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ i).abs
  filter_upwards [hopen.mem_nhds hi] with y hy
  exact eta_eq_zero ⟨i, hy.le⟩

lemma eta_deriv_bounds (n : ℕ) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ x : E n, ‖fderiv ℝ (eta n) x‖ ≤ M₁) ∧
      (∀ x y : E n, ‖fderiv ℝ (eta n) x - fderiv ℝ (eta n) y‖ ≤ M₂ * ‖x - y‖) := by
  have hc : ContDiff ℝ ∞ (eta n) := eta_contDiff n
  have hs : HasCompactSupport (eta n) := eta_hasCompactSupport n
  have hf1 : Continuous (fderiv ℝ (eta n)) := hc.continuous_fderiv (by simp)
  have hs1 : HasCompactSupport (fderiv ℝ (eta n)) := hs.fderiv ℝ
  obtain ⟨M₁, hM₁⟩ := hs1.isCompact.exists_bound_of_continuousOn hf1.continuousOn
  have hc1 : ContDiff ℝ ∞ (fderiv ℝ (eta n)) :=
    (contDiff_infty_iff_fderiv.mp hc).2
  obtain ⟨K₂, hK₂⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs1 hc1 (by simp)
  refine ⟨max M₁ 0, (K₂ : ℝ), le_max_right _ _, K₂.coe_nonneg, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport (fderiv ℝ (eta n))
    · exact (hM₁ x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right _ _
  · intro x y
    simpa [dist_eq_norm] using hK₂.dist_le_mul x y

lemma second_diff_le_of_fderiv_lip {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E' → ℝ} (hf : ContDiff ℝ ∞ f) {M₂ : ℝ} (hM2 : 0 ≤ M₂)
    (hlip : ∀ x y : E', ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ M₂ * ‖x - y‖)
    (x v : E') :
    |2 * f x - f (x + v) - f (x - v)| ≤ 2 * M₂ * ‖v‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t => f (x + t • v) + f (x - t • v)
  let φ' : ℝ → ℝ := fun t => fderiv ℝ f (x + t • v) v - fderiv ℝ f (x - t • v) v
  have hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have h2 : HasDerivAt (fun s : ℝ => x - s • v) (-v) t := by
      have hneg : HasDerivAt (fun s : ℝ => x + s • (-v)) (-v) t := by
        simpa using ((hasDerivAt_id t).smul_const (-v)).const_add x
      simpa only [smul_neg, ← sub_eq_add_neg] using hneg
    have hf1 : HasFDerivAt f (fderiv ℝ f (x + t • v)) (x + t • v) :=
      (hf.differentiable (by simp) _).hasFDerivAt
    have hf2 : HasFDerivAt f (fderiv ℝ f (x - t • v)) (x - t • v) :=
      (hf.differentiable (by simp) _).hasFDerivAt
    have hd1 : HasDerivAt (fun s => f (x + s • v)) (fderiv ℝ f (x + t • v) v) t :=
      hf1.comp_hasDerivAt t h1
    have hd2 : HasDerivAt (fun s => f (x - s • v)) (fderiv ℝ f (x - t • v) (-v)) t :=
      hf2.comp_hasDerivAt t h2
    have hsum : HasDerivAt φ (fderiv ℝ f (x + t • v) v + fderiv ℝ f (x - t • v) (-v)) t :=
      hd1.add hd2
    rw [map_neg, ← sub_eq_add_neg] at hsum
    exact hsum
  have hcont : Continuous φ' := by
    have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
    have c1 : Continuous (fun t : ℝ => fderiv ℝ f (x + t • v) v) :=
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous).comp
        (hfd.comp (continuous_const.add (continuous_id.smul continuous_const)))
    have c2 : Continuous (fun t : ℝ => fderiv ℝ f (x - t • v) v) :=
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous).comp
        (hfd.comp (continuous_const.sub (continuous_id.smul continuous_const)))
    exact c1.sub c2
  have hint : φ 1 - φ 0 = ∫ t in (0 : ℝ)..1, φ' t := by
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hcont.intervalIntegrable 0 1)
  have hbound : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ‖φ' t‖ ≤ 2 * M₂ * ‖v‖ ^ 2 := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [Real.norm_eq_abs]
    have hdiff : φ' t = (fderiv ℝ f (x + t • v) - fderiv ℝ f (x - t • v)) v := by
      simp [φ']
    rw [hdiff]
    calc
      |(fderiv ℝ f (x + t • v) - fderiv ℝ f (x - t • v)) v|
          ≤ ‖fderiv ℝ f (x + t • v) - fderiv ℝ f (x - t • v)‖ * ‖v‖ := by
        rw [← Real.norm_eq_abs]
        exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M₂ * ‖(x + t • v) - (x - t • v)‖) * ‖v‖ := by
        gcongr
        exact hlip _ _
      _ = M₂ * ‖(2 * t) • v‖ * ‖v‖ := by
        have hvec : (x + t • v) - (x - t • v) = (2 * t) • v := by
          rw [two_mul, add_smul]
          abel
        rw [hvec]
      _ = 2 * |t| * M₂ * ‖v‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
      _ ≤ 2 * 1 * M₂ * ‖v‖ ^ 2 := by
        have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        gcongr
      _ = 2 * M₂ * ‖v‖ ^ 2 := by ring
  have hint_le : ‖∫ t in (0 : ℝ)..1, φ' t‖ ≤ (2 * M₂ * ‖v‖ ^ 2) * |(1 : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => hbound t (Set.uIoc_subset_uIcc ht))
  have hphi : 2 * f x - f (x + v) - f (x - v) = -(φ 1 - φ 0) := by
    simp [φ]
    ring
  rw [hphi, abs_neg, ← Real.norm_eq_abs, hint]
  simpa using hint_le

lemma abs_eta_sub_le {n : ℕ} {M₁ : ℝ} (hM₁ : ∀ x : E n, ‖fderiv ℝ (eta n) x‖ ≤ M₁)
    (x y : E n) : |eta n x - eta n y| ≤ M₁ * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => ((eta_contDiff n).differentiable (by simp)) z)
    (fun z _ => hM₁ z) (Set.mem_univ y) (Set.mem_univ x)

lemma second_diff_prod_eq (a b a1 b1 a2 b2 : ℝ) :
    2 * (a * b) - a1 * b1 - a2 * b2 =
      a * (2 * b - b1 - b2) + (2 * a - a1 - a2) * b -
        (a1 - a) * (b1 - b) - (a2 - a) * (b2 - b) := by
  ring

/-! ## Cube eLpNorm upper bounds and box eLpNorm lower bounds -/

def cubeSet (n : ℕ) : Set (E n) :=
  ⋂ i : Fin (n + 1), (fun x : E n => x i) ⁻¹' Set.Icc (-5 / 4 : ℝ) (5 / 4)

lemma measurableSet_cubeSet (n : ℕ) : MeasurableSet (cubeSet n) :=
  MeasurableSet.iInter fun i => measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable

lemma volume_cubeSet (n : ℕ) :
    volume (cubeSet n) = (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1) := by
  have hpre : cubeSet n = (@WithLp.ofLp 2 (Fin (n + 1) → ℝ)) ⁻¹'
      (Set.pi Set.univ fun _ : Fin (n + 1) => Set.Icc (-5 / 4 : ℝ) (5 / 4)) := by
    ext x
    simp [cubeSet, Pi.le_def, forall_and]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin (n + 1))).measure_preimage]
  · rw [volume_pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · exact (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet

lemma eLpNorm_le_cube_bound {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : E n → ℝ} (hg_cont : Continuous g)
    (hg_supp : ∀ x, x ∉ cubeSet n → g x = 0)
    {M : ℝ} (hM_nonneg : 0 ≤ M) (hg_bound : ∀ x, |g x| ≤ M) :
    eLpNorm g p volume ≤ ENNReal.ofReal M * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1) := by
  have hCK1 : (1 : ℝ≥0∞) ≤ (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1) := by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (5 / 2 : ℝ) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    exact one_le_pow₀ h1
  by_cases hp_top : p = ⊤
  · subst hp_top
    calc
      eLpNorm g ⊤ volume ≤ ENNReal.ofReal M := by
        refine eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x => ?_)
        simpa [Real.norm_eq_abs] using hg_bound x
      _ ≤ ENNReal.ofReal M * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1) :=
        le_mul_of_one_le_right (by positivity) hCK1
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have h_ind : (cubeSet n).indicator g = g := by
      ext x
      by_cases hx : x ∈ cubeSet n
      · simp [hx]
      · simp [hx, hg_supp x hx]
    calc
      eLpNorm g p volume = eLpNorm ((cubeSet n).indicator g) p volume := by rw [h_ind]
      _ = eLpNorm g p (volume.restrict (cubeSet n)) :=
        eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_cubeSet n)
      _ ≤ eLpNorm (fun _ : E n => M) p (volume.restrict (cubeSet n)) := by
        refine eLpNorm_mono_ae (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hM_nonneg]
        exact hg_bound x
      _ = ENNReal.ofReal M * (volume (cubeSet n)) ^ (1 / p.toReal) := by
        rw [eLpNorm_const' M hp0 hp_top, Measure.restrict_apply_univ, Real.enorm_eq_ofReal hM_nonneg,
          one_div]
      _ ≤ ENNReal.ofReal M * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1) := by
        rw [volume_cubeSet]
        gcongr
        have hp_one : 1 ≤ p.toReal := by
          simpa using ENNReal.toReal_mono hp_top hp
        have h_exp : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp_one (by linarith)
        simpa using ENNReal.rpow_le_rpow_of_exponent_le hCK1 h_exp

lemma diff2_vanishes_outside_cube {n : ℕ} {f : E n → ℝ}
    (hf_supp : ∀ x, (∃ i, 1 / 4 ≤ |x i|) → f x = 0)
    {h : ℝ} (hh1 : h ≤ 1) {v : E n} (hv : ‖v‖ ≤ h)
    {x : E n} (hx : x ∉ cubeSet n) :
    2 * f x - f (x + v) - f (x - v) = 0 := by
  simp only [cubeSet, Set.mem_iInter, Set.mem_preimage, Set.mem_Icc, not_forall, not_and,
    not_le] at hx
  obtain ⟨i, hi⟩ := hx
  have hvi : |v i| ≤ 1 := by
    calc |v i| = ‖v i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖v‖ := PiLp.norm_apply_le v i
      _ ≤ h := hv
      _ ≤ 1 := hh1
  have h_x : 1 / 4 ≤ |x i| := by
    rcases lt_or_ge (x i) (-5 / 4) with hlt | hge
    · rw [abs_of_neg (by linarith)]; linarith
    · have := hi hge
      rw [abs_of_pos (by linarith)]; linarith
  have h_xp : 1 / 4 ≤ |(x + v) i| := by
    simp only [PiLp.add_apply]
    rcases lt_or_ge (x i) (-5 / 4) with hlt | hge
    · rw [abs_of_neg (by linarith [abs_le.mp hvi])]; linarith [abs_le.mp hvi]
    · have := hi hge
      rw [abs_of_pos (by linarith [abs_le.mp hvi])]; linarith [abs_le.mp hvi]
  have h_xm : 1 / 4 ≤ |(x - v) i| := by
    simp only [PiLp.sub_apply]
    rcases lt_or_ge (x i) (-5 / 4) with hlt | hge
    · rw [abs_of_neg (by linarith [abs_le.mp hvi])]; linarith [abs_le.mp hvi]
    · have := hi hge
      rw [abs_of_pos (by linarith [abs_le.mp hvi])]; linarith [abs_le.mp hvi]
  rw [hf_supp x ⟨i, h_x⟩, hf_supp (x + v) ⟨i, h_xp⟩, hf_supp (x - v) ⟨i, h_xm⟩]
  ring

lemma besovNorm_top_le_of_bounds {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : E n → ℝ} (hf_cont : Continuous f)
    (hf_supp : ∀ x, (∃ i, 1 / 4 ≤ |x i|) → f x = 0)
    {B₀ C₂ : ℝ} (hB₀ : 0 ≤ B₀) (hC₂ : 0 ≤ C₂)
    (hf_bound : ∀ x, |f x| ≤ B₀)
    (hf_diff2 : ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ v : E n, ‖v‖ ≤ h → ∀ x,
      |2 * f x - f (x + v) - f (x - v)| ≤ C₂ * h) :
    besovNorm (n + 1) p ⊤ f ≤
      ENNReal.ofReal (B₀ + C₂) * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1) := by
  have h_f_cube : ∀ x, x ∉ cubeSet n → f x = 0 := by
    intro x hx
    simp only [cubeSet, Set.mem_iInter, Set.mem_preimage, Set.mem_Icc, not_forall, not_and,
      not_le] at hx
    obtain ⟨i, hi⟩ := hx
    refine hf_supp x ⟨i, ?_⟩
    rcases lt_or_ge (x i) (-5 / 4) with hlt | hge
    · rw [abs_of_neg (by linarith)]; linarith
    · have := hi hge
      rw [abs_of_pos (by linarith)]; linarith
  have h1 : eLpNorm f p volume ≤ ENNReal.ofReal B₀ * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1) :=
    eLpNorm_le_cube_bound hp hf_cont h_f_cube hB₀ hf_bound
  have h2 : besovSemiNorm
      (fun h => (⨆ (v : E n) (_ : ‖v‖ ≤ h),
        eLpNorm (fun x => 2 * f x - f (x + v) - f (x - v)) p volume) / ENNReal.ofReal h) ⊤ ≤
      ENNReal.ofReal C₂ * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1) := by
    simp only [besovSemiNorm, ↓reduceIte]
    refine iSup₂_le fun h hh => ?_
    have hh0 : 0 < h := hh.1
    have hsup : (⨆ (v : E n) (_ : ‖v‖ ≤ h),
        eLpNorm (fun x => 2 * f x - f (x + v) - f (x - v)) p volume) ≤
        ENNReal.ofReal (C₂ * h) * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1) := by
      refine iSup₂_le fun v hv => ?_
      have hcont_d : Continuous (fun x => 2 * f x - f (x + v) - f (x - v)) :=
        ((continuous_const.mul hf_cont).sub (hf_cont.comp (continuous_id.add continuous_const))).sub
          (hf_cont.comp (continuous_id.sub continuous_const))
      refine eLpNorm_le_cube_bound hp hcont_d
        (fun x hx => diff2_vanishes_outside_cube hf_supp hh.2 hv hx)
        (mul_nonneg hC₂ hh0.le) (hf_diff2 h hh v hv)
    calc
      (⨆ (v : E n) (_ : ‖v‖ ≤ h),
          eLpNorm (fun x => 2 * f x - f (x + v) - f (x - v)) p volume) / ENNReal.ofReal h
          ≤ (ENNReal.ofReal (C₂ * h) * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1)) /
              ENNReal.ofReal h := by gcongr
      _ = (ENNReal.ofReal C₂ * ENNReal.ofReal h / ENNReal.ofReal h) *
            (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1) := by
          rw [ENNReal.ofReal_mul hC₂]
          simp_rw [div_eq_mul_inv]
          ring
      _ = ENNReal.ofReal C₂ * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1) := by
          rw [ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hh0).ne' ENNReal.ofReal_ne_top]
  unfold besovNorm
  calc
    eLpNorm f p volume + besovSemiNorm _ ⊤
        ≤ ENNReal.ofReal B₀ * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1) +
            ENNReal.ofReal C₂ * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1) := add_le_add h1 h2
    _ = ENNReal.ofReal (B₀ + C₂) * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1) := by
        rw [← add_mul, ENNReal.ofReal_add hB₀ hC₂]

lemma besovNorm_fin_le_of_bounds {n : ℕ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hq_top : q ≠ ⊤)
    {f : E n → ℝ} (hf_cont : Continuous f)
    (hf_supp : ∀ x, (∃ i, 1 / 4 ≤ |x i|) → f x = 0)
    {B₀ : ℝ} (hB₀ : 0 ≤ B₀) (hf_bound : ∀ x, |f x| ≤ B₀)
    {B₂ : ℝ → ℝ} (hB₂_nonneg : ∀ h ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ B₂ h)
    (hf_diff2 : ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ v : E n, ‖v‖ ≤ h → ∀ x,
      |2 * f x - f (x + v) - f (x - v)| ≤ B₂ h) :
    besovNorm (n + 1) p q f ≤
      (ENNReal.ofReal B₀ +
        (∫⁻ h in Set.Ioc (0 : ℝ) 1,
          (ENNReal.ofReal (B₂ h / h)) ^ q.toReal / ENNReal.ofReal h) ^ (1 / q.toReal)) *
        (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1) := by
  have h_f_cube : ∀ x, x ∉ cubeSet n → f x = 0 := by
    intro x hx
    simp only [cubeSet, Set.mem_iInter, Set.mem_preimage, Set.mem_Icc, not_forall, not_and,
      not_le] at hx
    obtain ⟨i, hi⟩ := hx
    refine hf_supp x ⟨i, ?_⟩
    rcases lt_or_ge (x i) (-5 / 4) with hlt | hge
    · rw [abs_of_neg (by linarith)]; linarith
    · have := hi hge
      rw [abs_of_pos (by linarith)]; linarith
  have h1 : eLpNorm f p volume ≤ ENNReal.ofReal B₀ * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1) :=
    eLpNorm_le_cube_bound hp hf_cont h_f_cube hB₀ hf_bound
  set C_K : ℝ≥0∞ := (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1)
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_top
  have h2 : besovSemiNorm
      (fun h => (⨆ (v : E n) (_ : ‖v‖ ≤ h),
        eLpNorm (fun x => 2 * f x - f (x + v) - f (x - v)) p volume) / ENNReal.ofReal h) q ≤
      (∫⁻ h in Set.Ioc (0 : ℝ) 1,
        (ENNReal.ofReal (B₂ h / h)) ^ q.toReal / ENNReal.ofReal h) ^ (1 / q.toReal) * C_K := by
    simp only [besovSemiNorm, hq_top, ↓reduceIte]
    have hint_le : (∫⁻ h in Set.Ioc (0 : ℝ) 1,
        ((⨆ (v : E n) (_ : ‖v‖ ≤ h),
          eLpNorm (fun x => 2 * f x - f (x + v) - f (x - v)) p volume) /
          ENNReal.ofReal h) ^ q.toReal / ENNReal.ofReal h) ≤
        C_K ^ q.toReal * ∫⁻ h in Set.Ioc (0 : ℝ) 1,
          (ENNReal.ofReal (B₂ h / h)) ^ q.toReal / ENNReal.ofReal h := by
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq_pos.le (by finiteness)).ne]
      refine setLIntegral_mono' measurableSet_Ioc fun h hh => ?_
      have hsup : (⨆ (v : E n) (_ : ‖v‖ ≤ h),
          eLpNorm (fun x => 2 * f x - f (x + v) - f (x - v)) p volume) / ENNReal.ofReal h ≤
          C_K * ENNReal.ofReal (B₂ h / h) := by
        have hsup0 : (⨆ (v : E n) (_ : ‖v‖ ≤ h),
            eLpNorm (fun x => 2 * f x - f (x + v) - f (x - v)) p volume) ≤
            ENNReal.ofReal (B₂ h) * C_K := by
          refine iSup₂_le fun v hv => ?_
          have hcont_d : Continuous (fun x => 2 * f x - f (x + v) - f (x - v)) :=
            ((continuous_const.mul hf_cont).sub
              (hf_cont.comp (continuous_id.add continuous_const))).sub
              (hf_cont.comp (continuous_id.sub continuous_const))
          exact eLpNorm_le_cube_bound hp hcont_d
            (fun x hx => diff2_vanishes_outside_cube hf_supp hh.2 hv hx)
            (hB₂_nonneg h hh) (hf_diff2 h hh v hv)
        calc
          (⨆ (v : E n) (_ : ‖v‖ ≤ h),
              eLpNorm (fun x => 2 * f x - f (x + v) - f (x - v)) p volume) / ENNReal.ofReal h
              ≤ (ENNReal.ofReal (B₂ h) * C_K) / ENNReal.ofReal h := by gcongr
          _ = C_K * (ENNReal.ofReal (B₂ h) / ENNReal.ofReal h) := by
              rw [mul_comm (ENNReal.ofReal (B₂ h)) C_K, mul_div_assoc]
          _ = C_K * ENNReal.ofReal (B₂ h / h) := by
              rw [ENNReal.ofReal_div_of_pos hh.1]
      calc
        ((⨆ (v : E n) (_ : ‖v‖ ≤ h),
            eLpNorm (fun x => 2 * f x - f (x + v) - f (x - v)) p volume) /
            ENNReal.ofReal h) ^ q.toReal / ENNReal.ofReal h
            ≤ (C_K * ENNReal.ofReal (B₂ h / h)) ^ q.toReal / ENNReal.ofReal h := by gcongr
        _ = C_K ^ q.toReal * ((ENNReal.ofReal (B₂ h / h)) ^ q.toReal / ENNReal.ofReal h) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, mul_div_assoc]
    calc
      (∫⁻ h in Set.Ioc (0 : ℝ) 1,
          ((⨆ (v : E n) (_ : ‖v‖ ≤ h),
            eLpNorm (fun x => 2 * f x - f (x + v) - f (x - v)) p volume) /
            ENNReal.ofReal h) ^ q.toReal / ENNReal.ofReal h) ^ (1 / q.toReal)
          ≤ (C_K ^ q.toReal * ∫⁻ h in Set.Ioc (0 : ℝ) 1,
              (ENNReal.ofReal (B₂ h / h)) ^ q.toReal / ENNReal.ofReal h) ^ (1 / q.toReal) := by
            gcongr
      _ = C_K * (∫⁻ h in Set.Ioc (0 : ℝ) 1,
            (ENNReal.ofReal (B₂ h / h)) ^ q.toReal / ENNReal.ofReal h) ^ (1 / q.toReal) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
      _ = _ := mul_comm _ _
  unfold besovNorm
  calc
    eLpNorm f p volume + besovSemiNorm _ q
        ≤ ENNReal.ofReal B₀ * C_K +
            (∫⁻ h in Set.Ioc (0 : ℝ) 1,
              (ENNReal.ofReal (B₂ h / h)) ^ q.toReal / ENNReal.ofReal h) ^ (1 / q.toReal) * C_K :=
          add_le_add h1 h2
    _ = (ENNReal.ofReal B₀ +
          (∫⁻ h in Set.Ioc (0 : ℝ) 1,
            (ENNReal.ofReal (B₂ h / h)) ^ q.toReal / ENNReal.ofReal h) ^ (1 / q.toReal)) * C_K :=
        (add_mul _ _ _).symm

noncomputable def splitEquiv (n : ℕ) : E n ≃ᵐ ℝ × (Fin n → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0)

lemma measurePreserving_splitEquiv (n : ℕ) :
    MeasurePreserving (splitEquiv n) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1)))

def boxSet (n : ℕ) (a b r : ℝ) : Set (E n) :=
  (splitEquiv n) ⁻¹' (Set.Icc a b ×ˢ Set.pi Set.univ fun _ : Fin n => Set.Icc (-r) r)

lemma measurableSet_boxSet (n : ℕ) (a b r : ℝ) : MeasurableSet (boxSet n a b r) :=
  (measurableSet_Icc.prod (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).preimage
    (splitEquiv n).measurable

lemma volume_boxSet (n : ℕ) {a b r : ℝ} (hab : a ≤ b) (hr : 0 ≤ r) :
    volume (boxSet n a b r) = ENNReal.ofReal (b - a) * (ENNReal.ofReal (2 * r)) ^ n := by
  unfold boxSet
  rw [(measurePreserving_splitEquiv n).measure_preimage
    (measurableSet_Icc.prod (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have : r - (-r) = 2 * r := by ring
  rw [this]

lemma box_eLpNorm_restrict_lower_bound {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {a b r : ℝ} (hab : a ≤ b) (hba1 : b - a ≤ 1) (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ 1)
    {g : ℝ → ℝ} (hg : Continuous g)
    {E' : Type*} [NormedAddCommGroup E'] {F : E n → E'} (hF : Continuous F)
    (h_le : ∀ x ∈ boxSet n a b r, |g (x 0)| ≤ ‖F x‖) :
    (ENNReal.ofReal (2 * r)) ^ n * ENNReal.ofReal (∫ t in a..b, |g t|) ≤
      eLpNorm F p (volume.restrict (boxSet n a b r)) := by
  have hS_meas : MeasurableSet (boxSet n a b r) := measurableSet_boxSet n a b r
  have hS_le_one : volume (boxSet n a b r) ≤ 1 := by
    rw [volume_boxSet n hab hr0]
    have h1 : ENNReal.ofReal (b - a) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hba1
    have h2 : (ENNReal.ofReal (2 * r)) ^ n ≤ 1 := by
      refine pow_le_one₀ (by positivity) ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hr1
    calc
      ENNReal.ofReal (b - a) * (ENNReal.ofReal (2 * r)) ^ n ≤ 1 * 1 := mul_le_mul' h1 h2
      _ = 1 := mul_one 1
  have h_one_le_p : eLpNorm F 1 (volume.restrict (boxSet n a b r)) ≤
      eLpNorm F p (volume.restrict (boxSet n a b r)) := by
    have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hF.aestronglyMeasurable
      (μ := volume.restrict (boxSet n a b r))
    rw [Measure.restrict_apply_univ, ENNReal.toReal_one, one_div_one] at hcomp
    have hpow_le : volume (boxSet n a b r) ^ (1 - 1 / p.toReal) ≤ 1 := by
      refine ENNReal.rpow_le_one hS_le_one ?_
      rw [sub_nonneg]
      by_cases hp_top : p = ⊤
      · simp [hp_top]
      · have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
        exact div_le_one_of_le₀ hp1 (by linarith)
    calc
      eLpNorm F 1 (volume.restrict (boxSet n a b r))
          ≤ eLpNorm F p (volume.restrict (boxSet n a b r)) *
              volume (boxSet n a b r) ^ (1 - 1 / p.toReal) := hcomp
      _ ≤ eLpNorm F p (volume.restrict (boxSet n a b r)) * 1 := by gcongr
      _ = eLpNorm F p (volume.restrict (boxSet n a b r)) := mul_one _
  have h_int_eq : (ENNReal.ofReal (2 * r)) ^ n * ENNReal.ofReal (∫ t in a..b, |g t|) ≤
      eLpNorm F 1 (volume.restrict (boxSet n a b r)) := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    have h_mono : (∫⁻ x in boxSet n a b r, ENNReal.ofReal |g (x 0)|) ≤
        ∫⁻ x, ‖F x‖ₑ ∂volume.restrict (boxSet n a b r) := by
      refine setLIntegral_mono' hS_meas fun x hx => ?_
      rw [← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal (h_le x hx)
    refine le_trans ?_ h_mono
    have h_eq_split : (∫⁻ x in boxSet n a b r, ENNReal.ofReal |g (x 0)|) =
        ∫⁻ p in Set.Icc a b ×ˢ Set.pi Set.univ (fun _ : Fin n => Set.Icc (-r) r),
          ENNReal.ofReal |g p.1| := by
      have hmap := (measurePreserving_splitEquiv n).setLIntegral_comp_preimage_emb
        (splitEquiv n).measurableEmbedding (fun p : ℝ × (Fin n → ℝ) => ENNReal.ofReal |g p.1|)
        (Set.Icc a b ×ˢ Set.pi Set.univ fun _ : Fin n => Set.Icc (-r) r)
      exact hmap
    rw [h_eq_split, Measure.volume_eq_prod, setLIntegral_prod]
    · have hprod : (∫⁻ t in Set.Icc a b,
          ∫⁻ _y in Set.pi Set.univ (fun _ : Fin n => Set.Icc (-r) r), ENNReal.ofReal |g t|) =
          (ENNReal.ofReal (2 * r)) ^ n * ∫⁻ t in Set.Icc a b, ENNReal.ofReal |g t| := by
        simp_rw [setLIntegral_const, volume_pi_pi, Real.volume_Icc, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        have hr2 : r - (-r) = 2 * r := by ring
        simp_rw [hr2]
        rw [lintegral_mul_const _ (hg.abs.measurable.ennreal_ofReal), mul_comm]
      rw [hprod]
      gcongr
      rw [intervalIntegral.integral_of_le hab,
        ofReal_integral_eq_lintegral_ofReal (hg.abs.integrableOn_Ioc)
          (ae_of_all _ fun _ => abs_nonneg _),
        restrict_Ioc_eq_restrict_Icc]
    · exact (hg.abs.measurable.ennreal_ofReal.comp measurable_fst).aemeasurable
  exact h_int_eq.trans h_one_le_p

lemma box_eLpNorm_lower_bound {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {a b r : ℝ} (hab : a ≤ b) (hba1 : b - a ≤ 1) (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ 1)
    {g : ℝ → ℝ} (hg : Continuous g)
    {E' : Type*} [NormedAddCommGroup E'] {F : E n → E'} (hF : Continuous F)
    (h_le : ∀ x ∈ boxSet n a b r, |g (x 0)| ≤ ‖F x‖) :
    (ENNReal.ofReal (2 * r)) ^ n * ENNReal.ofReal (∫ t in a..b, |g t|) ≤ eLpNorm F p volume :=
  (box_eLpNorm_restrict_lower_bound hp hab hba1 hr0 hr1 hg hF h_le).trans
    (eLpNorm_restrict_le F p volume (boxSet n a b r))

lemma boxSet_mem_iff {n : ℕ} {a b r : ℝ} (x : E n) :
    x ∈ boxSet n a b r ↔ x 0 ∈ Set.Icc a b ∧ ∀ j : Fin n, x j.succ ∈ Set.Icc (-r) r := by
  simp [boxSet, splitEquiv, MeasurableEquiv.piFinSuccAbove, Pi.le_def, Fin.tail]
  exact ⟨fun ⟨⟨ha, hr1⟩, hb, hr2⟩ => ⟨⟨ha, hb⟩, fun j => ⟨hr1 j, hr2 j⟩⟩,
    fun ⟨⟨ha, hb⟩, hr⟩ => ⟨⟨ha, fun j => (hr j).1⟩, hb, fun j => (hr j).2⟩⟩

/-! ## Part A when q < ⊤ (single bump function eta) -/

lemma continuous_pos_eLpNorm {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {F : E n → ℝ} (hF : Continuous F) (hF0 : F 0 ≠ 0) :
    0 < eLpNorm F p volume := by
  have hcont_at : ContinuousAt (fun x : E n => |F x|) 0 := hF.abs.continuousAt
  have hpos : 0 < |F 0| := abs_pos.mpr hF0
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_at (|F 0| / 2) (half_pos hpos)
  let r : ℝ := min (1 / 4) (δ / (2 * (n + 1 : ℝ)))
  have hr_pos : 0 < r := by positivity
  have h2r1 : 2 * r ≤ 1 := by
    have : r ≤ 1 / 4 := min_le_left _ _
    linarith
  have h_on_box : ∀ x ∈ boxSet n 0 r r, |F 0| / 2 ≤ |F x| := by
    intro x hx
    rw [boxSet_mem_iff] at hx
    have hnorm : ‖x‖ ≤ (n + 1 : ℝ) * r := by
      rw [PiLp.norm_eq_of_L2]
      calc Real.sqrt (∑ i : Fin (n + 1), ‖x i‖ ^ 2)
          ≤ Real.sqrt (∑ _i : Fin (n + 1), r ^ 2) := by
            refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
            rw [Real.norm_eq_abs]
            have hi : |x i| ≤ r := by
              refine Fin.cases ?_ ?_ i
              · rw [abs_le]; exact ⟨by linarith [hx.1.1], hx.1.2⟩
              · intro j; exact abs_le.mpr (hx.2 j)
            nlinarith [abs_nonneg (x i), hr_pos]
        _ = Real.sqrt ((n + 1 : ℝ) * r ^ 2) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ Real.sqrt ((n + 1 : ℝ) ^ 2 * r ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
            have hsq_le : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg r)
        _ = (n + 1 : ℝ) * r := by
            rw [← mul_pow, Real.sqrt_sq (by positivity)]
    have hdist : dist x 0 < δ := by
      rw [dist_zero_right]
      have hr2 : r ≤ δ / (2 * (n + 1 : ℝ)) := min_le_right _ _
      have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      calc ‖x‖ ≤ (n + 1 : ℝ) * r := hnorm
        _ ≤ (n + 1 : ℝ) * (δ / (2 * (n + 1 : ℝ))) := by gcongr
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ_pos
    have hdistF := hδ hdist
    rw [Real.dist_eq, abs_lt] at hdistF
    linarith [hdistF.1]
  have hlb := box_eLpNorm_lower_bound hp (hr_pos.le) (by linarith [h2r1]) hr_pos.le h2r1
    (continuous_const : Continuous (fun _ : ℝ => |F 0| / 2)) hF (fun x hx => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (half_pos hpos).le] using h_on_box x hx)
  refine lt_of_lt_of_le ?_ hlb
  have h_int : ∫ (_t : ℝ) in (0 : ℝ)..r, |(|F 0| / 2)| = r * (|F 0| / 2) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, abs_of_pos (half_pos hpos)]
  rw [h_int]
  refine ENNReal.mul_pos (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne') ?_
  exact (ENNReal.ofReal_pos.mpr (mul_pos hr_pos (half_pos hpos))).ne'

lemma lintegral_inv_Ioc_eq_top {a : ℝ} (ha : 0 < a) :
    ∫⁻ h in Set.Ioc (0 : ℝ) a, (ENNReal.ofReal h)⁻¹ = ⊤ := by
  rw [eq_top_iff]
  refine le_of_not_gt fun h_lt => ?_
  let K : ℝ := (∫⁻ h in Set.Ioc (0 : ℝ) a, (ENNReal.ofReal h)⁻¹).toReal + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hK_lt : (∫⁻ h in Set.Ioc (0 : ℝ) a, (ENNReal.ofReal h)⁻¹) < ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_toReal h_lt.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hK_pos).mpr (lt_add_one _)
  let ε : ℝ := a * Real.exp (-K)
  have hε_pos : 0 < ε := mul_pos ha (Real.exp_pos _)
  have hε_lt : ε < a := by
    have : Real.exp (-K) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  have hint_sub : ∫⁻ h in Set.Ioc ε a, (ENNReal.ofReal h)⁻¹ ≤
      ∫⁻ h in Set.Ioc (0 : ℝ) a, (ENNReal.ofReal h)⁻¹ :=
    lintegral_mono_set (Set.Ioc_subset_Ioc_left hε_pos.le)
  have hint_val : ∫⁻ h in Set.Ioc ε a, (ENNReal.ofReal h)⁻¹ = ENNReal.ofReal K := by
    have h_eq : ∀ h ∈ Set.Ioc ε a, (ENNReal.ofReal h)⁻¹ = ENNReal.ofReal (h⁻¹) := fun h hh =>
      (ENNReal.ofReal_inv_of_pos (hε_pos.trans hh.1)).symm
    rw [setLIntegral_congr_fun measurableSet_Ioc h_eq]
    have hint_real : IntervalIntegrable (fun h : ℝ => h⁻¹) volume ε a :=
      intervalIntegrable_inv_iff.mpr (Or.inr fun h0 => by
        rw [Set.uIcc_of_le hε_lt.le] at h0; linarith [h0.1])
    rw [← ofReal_integral_eq_lintegral_ofReal hint_real.1
        (ae_restrict_mem measurableSet_Ioc |>.mono fun h hh =>
          inv_nonneg.mpr (hε_pos.trans hh.1).le),
      ← intervalIntegral.integral_of_le hε_lt.le,
      integral_inv_of_pos hε_pos ha]
    have hdiv : a / ε = Real.exp K := by
      dsimp [ε]
      rw [div_mul_eq_div_div, div_self ha.ne', one_div, Real.exp_neg, inv_inv]
    rw [hdiv, Real.log_exp]
  exact lt_irrefl _ (hK_lt.trans_le (hint_val.symm.le.trans hint_sub))

lemma besovNorm_eta_lt_top {n : ℕ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hq_top : q ≠ ⊤) :
    besovNorm (n + 1) p q (eta n) < ⊤ := by
  obtain ⟨M₁, M₂, _, hM₂, _, hlip⟩ := eta_deriv_bounds n
  have hle := besovNorm_fin_le_of_bounds hp hq hq_top (eta_contDiff n).continuous
    (fun x hx => eta_eq_zero hx) zero_le_one (eta_abs_le n)
    (B₂ := fun h => 2 * M₂ * h ^ 2)
    (fun h hh => mul_nonneg (mul_nonneg (by norm_num) hM₂) (sq_nonneg h))
    (fun h hh v hv x => by
      have h1 := second_diff_le_of_fderiv_lip (eta_contDiff n) hM₂ hlip x v
      calc |2 * eta n x - eta n (x + v) - eta n (x - v)|
          ≤ 2 * M₂ * ‖v‖ ^ 2 := h1
        _ ≤ 2 * M₂ * h ^ 2 := by gcongr)
  refine hle.trans_lt (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ?_⟩) ?_)
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_top
    have hq_ge1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have h_mono : (∫⁻ h in Set.Ioc (0 : ℝ) 1,
        (ENNReal.ofReal (2 * M₂ * h ^ 2 / h)) ^ q.toReal / ENNReal.ofReal h) ≤
        ∫⁻ _h in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((2 * M₂) ^ q.toReal) := by
      refine setLIntegral_mono' measurableSet_Ioc fun h hh => ?_
      have hh0 : 0 < h := hh.1
      have hh1 : h ≤ 1 := hh.2
      have h_simp : 2 * M₂ * h ^ 2 / h = 2 * M₂ * h := by field_simp
      rw [h_simp, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le,
        ← ENNReal.ofReal_div_of_pos hh0]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.mul_rpow (by positivity) hh0.le]
      have hpow : h ^ q.toReal / h ≤ 1 := by
        have : h ^ q.toReal ≤ h ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hh0 hh1 hq_ge1
        rw [Real.rpow_one] at this
        exact div_le_one_of_le₀ this hh0.le
      calc (2 * M₂) ^ q.toReal * h ^ q.toReal / h
          = (2 * M₂) ^ q.toReal * (h ^ q.toReal / h) := by ring
        _ ≤ (2 * M₂) ^ q.toReal * 1 := by gcongr
        _ = (2 * M₂) ^ q.toReal := mul_one _
    refine (h_mono.trans_lt ?_).ne
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    exact ENNReal.ofReal_lt_top
  · exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

lemma eLpNorm_add_right_eq {n : ℕ} (p : ℝ≥0∞) (f : E n → ℝ) (hf : Continuous f) (w : E n) :
    eLpNorm (fun x => f (x + w)) p volume = eLpNorm f p volume := by
  have hmp : MeasurePreserving (fun x : E n => x + w) volume volume :=
    measurePreserving_add_right volume w
  exact eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp

lemma eLpNorm_sum_le {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (m : ℕ)
    (g : ℕ → E n → ℝ) (hg : ∀ j, Continuous (g j)) :
    eLpNorm (fun x => ∑ j ∈ Finset.range m, g j x) p volume ≤
      ∑ j ∈ Finset.range m, eLpNorm (g j) p volume := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    calc eLpNorm (fun x => (∑ j ∈ Finset.range m, g j x) + g m x) p volume
        ≤ eLpNorm (fun x => ∑ j ∈ Finset.range m, g j x) p volume + eLpNorm (g m) p volume := by
          refine eLpNorm_add_le (Continuous.aestronglyMeasurable ?_) (hg m).aestronglyMeasurable hp
          exact continuous_finset_sum _ fun j _ => hg j
      _ ≤ (∑ j ∈ Finset.range m, eLpNorm (g j) p volume) + eLpNorm (g m) p volume := by
          gcongr

lemma besovNorm0_eta_eq_top {n : ℕ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hq_top : q ≠ ⊤) :
    besovNorm0 (n + 1) p q (eta n) = ⊤ := by
  let v0 : E n := (1 / 4 : ℝ) • e0 n
  have hF0 : Continuous (fun x => eta n (x + v0) - eta n x) :=
    ((eta_contDiff n).continuous.comp (continuous_id.add continuous_const)).sub
      (eta_contDiff n).continuous
  have hF0_ne : eta n (0 + v0) - eta n 0 ≠ 0 := by
    have hv0 : eta n v0 = 0 := by
      refine eta_eq_zero ⟨0, ?_⟩
      simp [v0, e0_apply_zero, abs_of_pos]
    have h0 : eta n 0 = 1 := eta_eq_one (fun _ => by simp)
    rw [zero_add, hv0, h0]
    norm_num
  have hc0_pos : 0 < eLpNorm (fun x => eta n (x + v0) - eta n x) p volume :=
    continuous_pos_eLpNorm hp hF0 hF0_ne
  let c₁ : ℝ≥0∞ := min (eLpNorm (fun x => eta n (x + v0) - eta n x) p volume) 1
  have hc1_pos : 0 < c₁ := lt_min hc0_pos zero_lt_one
  have h_lower : ∀ h ∈ Set.Ioc (0 : ℝ) (1 / 4 : ℝ),
      2 * c₁ ≤
        (⨆ (v : E n) (_ : ‖v‖ ≤ h),
          eLpNorm (fun x => eta n (x + v) - eta n x) p volume) / ENNReal.ofReal h := by
    intro h hh
    have hh0 : 0 < h := hh.1
    have hh4 : h ≤ 1 / 4 := hh.2
    let m : ℕ := Nat.ceil (1 / (4 * h))
    have hm_ge : 1 / (4 * h) ≤ m := Nat.le_ceil _
    have hm_pos : 0 < m := by
      have : (0 : ℝ) < 1 / (4 * h) := by positivity
      exact_mod_cast (this.trans_le hm_ge)
    have hm_le : (m : ℝ) ≤ 1 / (2 * h) := by
      have hlt : (m : ℝ) < 1 / (4 * h) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1 : (1 : ℝ) ≤ 1 / (4 * h) := by
        rw [one_le_div (by positivity)]
        linarith
      linarith [show 1 / (4 * h) + 1 / (4 * h) = 1 / (2 * h) by field_simp; norm_num]
    let v : E n := (1 / (4 * (m : ℝ))) • e0 n
    have hv_norm : ‖v‖ ≤ h := by
      rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [div_le_iff₀ (by positivity)]
      calc 1 = 4 * h * (1 / (4 * h)) := by field_simp
        _ ≤ 4 * h * m := by gcongr
        _ = h * (4 * m) := by ring
    have h_tele : ∀ x, eta n (x + v0) - eta n x =
        ∑ j ∈ Finset.range m, (eta n (x + (j : ℕ) • v + v) - eta n (x + (j : ℕ) • v)) := by
      intro x
      have h_ind : ∀ k : ℕ, ∑ j ∈ Finset.range k,
          (eta n (x + (j : ℕ) • v + v) - eta n (x + (j : ℕ) • v)) =
          eta n (x + (k : ℕ) • v) - eta n x := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          have h_step : x + (k : ℕ) • v + v = x + (k + 1 : ℕ) • v := by
            simp only [add_smul, one_smul, add_assoc]
          rw [h_step]
          ring
      rw [h_ind m]
      have hmv : (m : ℕ) • v = v0 := by
        rw [← Nat.cast_smul_eq_nsmul ℝ m v]
        dsimp [v, v0]
        rw [smul_smul]
        congr 1
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        field_simp
      rw [hmv]
    have h_eLp_le : c₁ ≤ (m : ℝ≥0∞) * eLpNorm (fun x => eta n (x + v) - eta n x) p volume := by
      calc c₁ ≤ eLpNorm (fun x => eta n (x + v0) - eta n x) p volume := min_le_left _ _
        _ = eLpNorm (fun x => ∑ j ∈ Finset.range m,
              (eta n (x + (j : ℕ) • v + v) - eta n (x + (j : ℕ) • v))) p volume := by
            congr 1; ext x; exact h_tele x
        _ ≤ ∑ j ∈ Finset.range m,
              eLpNorm (fun x => eta n (x + (j : ℕ) • v + v) - eta n (x + (j : ℕ) • v)) p volume := by
            refine eLpNorm_sum_le hp m _ fun j => ?_
            exact ((eta_contDiff n).continuous.comp
              ((continuous_id.add continuous_const).add continuous_const)).sub
              ((eta_contDiff n).continuous.comp (continuous_id.add continuous_const))
        _ = ∑ _j ∈ Finset.range m, eLpNorm (fun x => eta n (x + v) - eta n x) p volume := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hcont_v : Continuous (fun x => eta n (x + v) - eta n x) :=
              ((eta_contDiff n).continuous.comp (continuous_id.add continuous_const)).sub
                (eta_contDiff n).continuous
            have heq := eLpNorm_add_right_eq p (fun x => eta n (x + v) - eta n x) hcont_v ((j : ℕ) • v)
            convert heq using 2
        _ = (m : ℝ≥0∞) * eLpNorm (fun x => eta n (x + v) - eta n x) p volume := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have h_sup : c₁ ≤ ENNReal.ofReal (1 / (2 * h)) *
        (⨆ (v' : E n) (_ : ‖v'‖ ≤ h), eLpNorm (fun x => eta n (x + v') - eta n x) p volume) := by
      have hm_enn : (m : ℝ≥0∞) ≤ ENNReal.ofReal (1 / (2 * h)) := by
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hm_le
      have h_v_sup : eLpNorm (fun x => eta n (x + v) - eta n x) p volume ≤
          ⨆ (v' : E n) (_ : ‖v'‖ ≤ h), eLpNorm (fun x => eta n (x + v') - eta n x) p volume :=
        le_biSup (fun v' => eLpNorm (fun x => eta n (x + v') - eta n x) p volume) hv_norm
      exact h_eLp_le.trans (mul_le_mul' hm_enn h_v_sup)
    have h_div_eq : ENNReal.ofReal (1 / (2 * h)) = (2 * ENNReal.ofReal h)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_ofNat]
    rw [h_div_eq] at h_sup
    have h2h_ne : 2 * ENNReal.ofReal h ≠ 0 := mul_ne_zero (by simp) (ENNReal.ofReal_pos.mpr hh0).ne'
    have h2h_top : 2 * ENNReal.ofReal h ≠ ⊤ := by finiteness
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hh0).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
    calc 2 * c₁ * ENNReal.ofReal h = (2 * ENNReal.ofReal h) * c₁ := by ring
      _ ≤ (2 * ENNReal.ofReal h) * ((2 * ENNReal.ofReal h)⁻¹ *
            ⨆ (v' : E n) (_ : ‖v'‖ ≤ h), eLpNorm (fun x => eta n (x + v') - eta n x) p volume) := by
          gcongr
      _ = (2 * ENNReal.ofReal h * (2 * ENNReal.ofReal h)⁻¹) *
            ⨆ (v' : E n) (_ : ‖v'‖ ≤ h), eLpNorm (fun x => eta n (x + v') - eta n x) p volume := by
          ring
      _ = ⨆ (v' : E n) (_ : ‖v'‖ ≤ h), eLpNorm (fun x => eta n (x + v') - eta n x) p volume := by
          rw [ENNReal.mul_inv_cancel h2h_ne h2h_top, one_mul]
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_top
  have h_semi_top : besovSemiNorm
      (fun h => (⨆ (v : E n) (_ : ‖v‖ ≤ h),
        eLpNorm (fun x => eta n (x + v) - eta n x) p volume) / ENNReal.ofReal h) q = ⊤ := by
    simp only [besovSemiNorm, hq_top, ↓reduceIte]
    have h_int_top : (∫⁻ h in Set.Ioc (0 : ℝ) 1,
        ((⨆ (v : E n) (_ : ‖v‖ ≤ h),
          eLpNorm (fun x => eta n (x + v) - eta n x) p volume) / ENNReal.ofReal h) ^ q.toReal /
          ENNReal.ofReal h) = ⊤ := by
      rw [eq_top_iff]
      have h_sub : ∫⁻ h in Set.Ioc (0 : ℝ) (1 / 4 : ℝ),
          (2 * c₁) ^ q.toReal * (ENNReal.ofReal h)⁻¹ ≤
          ∫⁻ h in Set.Ioc (0 : ℝ) 1,
            ((⨆ (v : E n) (_ : ‖v‖ ≤ h),
              eLpNorm (fun x => eta n (x + v) - eta n x) p volume) / ENNReal.ofReal h) ^ q.toReal /
              ENNReal.ofReal h := by
        refine le_trans ?_ (lintegral_mono_set (Set.Ioc_subset_Ioc_right (by norm_num : (1 / 4 : ℝ) ≤ 1)))
        refine setLIntegral_mono' measurableSet_Ioc fun h hh => ?_
        rw [div_eq_mul_inv]
        gcongr
        exact h_lower h hh
      have hc1_ne_top : c₁ ≠ ⊤ := ne_top_of_le_ne_top (by simp) (min_le_right _ _)
      have h2c1_ne_top : 2 * c₁ ≠ ⊤ := ENNReal.mul_ne_top (by simp) hc1_ne_top
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq_pos.le h2c1_ne_top).ne,
        lintegral_inv_Ioc_eq_top (by norm_num)] at h_sub
      have hc2_pos : (2 * c₁) ^ q.toReal ≠ 0 := by
        refine (ENNReal.rpow_pos ?_ h2c1_ne_top).ne'
        exact ENNReal.mul_pos (by simp) hc1_pos.ne'
      rw [ENNReal.mul_top hc2_pos] at h_sub
      exact h_sub
    rw [h_int_top, ENNReal.top_rpow_of_pos (by positivity)]
  unfold besovNorm0
  rw [h_semi_top, add_top]

/-! ## Trigonometric series S_N and D_N for q = ⊤ (both norms) -/

noncomputable def alpha : ℝ := 64 * Real.pi

lemma alpha_pos : 0 < alpha := by unfold alpha; positivity

noncomputable def SN (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (4 : ℝ) ^ (-(k : ℤ)) * Real.sin ((4 : ℝ) ^ k * alpha * t)

noncomputable def DN (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, Real.cos ((4 : ℝ) ^ k * alpha * t)

lemma SN_contDiff (N : ℕ) : ContDiff ℝ ∞ (SN N) := by
  refine ContDiff.sum fun k _ => ContDiff.mul contDiff_const ?_
  exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

lemma DN_contDiff (N : ℕ) : ContDiff ℝ ∞ (DN N) := by
  refine ContDiff.sum fun k _ => ?_
  exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

lemma hasDerivAt_SN (N : ℕ) (t : ℝ) : HasDerivAt (SN N) (alpha * DN N t) t := by
  have h : alpha * DN N t = ∑ k ∈ Finset.range N,
      (4 : ℝ) ^ (-(k : ℤ)) * (((4 : ℝ) ^ k * alpha) * Real.cos ((4 : ℝ) ^ k * alpha * t)) := by
    simp only [DN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hz : (4 : ℝ) ^ (-(k : ℤ)) * (4 : ℝ) ^ k = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
    calc alpha * Real.cos ((4 : ℝ) ^ k * alpha * t)
        = ((4 : ℝ) ^ (-(k : ℤ)) * (4 : ℝ) ^ k) * alpha * Real.cos ((4 : ℝ) ^ k * alpha * t) := by
          rw [hz, one_mul]
      _ = (4 : ℝ) ^ (-(k : ℤ)) * (((4 : ℝ) ^ k * alpha) * Real.cos ((4 : ℝ) ^ k * alpha * t)) := by
          ring
  rw [h]
  unfold SN
  refine HasDerivAt.fun_sum fun k _ => ?_
  refine HasDerivAt.const_mul _ ?_
  have hm : HasDerivAt (fun s : ℝ => (4 : ℝ) ^ k * alpha * s) ((4 : ℝ) ^ k * alpha) t := by
    have h0 := (hasDerivAt_const t ((4 : ℝ) ^ k * alpha)).mul (hasDerivAt_id t)
    rwa [zero_mul, zero_add, mul_one] at h0
  have hs := (Real.hasDerivAt_sin ((4 : ℝ) ^ k * alpha * t)).comp t hm
  rw [mul_comm (Real.cos _)] at hs
  exact hs

lemma hasDerivAt_DN (N : ℕ) (t : ℝ) :
    HasDerivAt (DN N) (- ∑ k ∈ Finset.range N, ((4 : ℝ) ^ k * alpha) * Real.sin ((4 : ℝ) ^ k * alpha * t)) t := by
  rw [← Finset.sum_neg_distrib]
  unfold DN
  refine HasDerivAt.fun_sum fun k _ => ?_
  have hm : HasDerivAt (fun s : ℝ => (4 : ℝ) ^ k * alpha * s) ((4 : ℝ) ^ k * alpha) t := by
    simpa using (hasDerivAt_id t).const_mul ((4 : ℝ) ^ k * alpha)
  have hc := (Real.hasDerivAt_cos ((4 : ℝ) ^ k * alpha * t)).comp t hm
  rw [neg_mul, mul_comm (Real.sin _)] at hc
  exact hc

lemma SN_abs_le (N : ℕ) (t : ℝ) : |SN N t| ≤ 4 / 3 := by
  calc |SN N t| ≤ ∑ k ∈ Finset.range N, |(4 : ℝ) ^ (-(k : ℤ)) * Real.sin ((4 : ℝ) ^ k * alpha * t)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, ((1 / 4 : ℝ) ^ k) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul, zpow_neg, zpow_natCast, abs_of_nonneg (inv_nonneg.mpr (by positivity)),
        ← one_div, ← one_div_pow]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    _ ≤ 4 / 3 := by
      have hsum : ∑ k ∈ Finset.range N, (1 / 4 : ℝ) ^ k =
          ((1 / 4 : ℝ) ^ N - 1) / (1 / 4 - 1) :=
        geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1) N
      rw [hsum, show ((1 / 4 : ℝ) ^ N - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) by ring]
      have h0 : 0 ≤ (1 / 4 : ℝ) ^ N := by positivity
      linarith

lemma SN_second_diff_le (N : ℕ) (t : ℝ) {u h : ℝ} (hu : |u| ≤ h) (hh : 0 < h) :
    |2 * SN N t - SN N (t + u) - SN N (t - u)| ≤ 8 * alpha * h := by
  have hid : 2 * SN N t - SN N (t + u) - SN N (t - u) =
      ∑ k ∈ Finset.range N, (4 : ℝ) ^ (-(k : ℤ)) *
        (4 * Real.sin ((4 : ℝ) ^ k * alpha * u / 2) ^ 2 * Real.sin ((4 : ℝ) ^ k * alpha * t)) := by
    simp only [SN, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have htrig : 2 * Real.sin ((4 : ℝ) ^ k * alpha * t) -
        Real.sin ((4 : ℝ) ^ k * alpha * (t + u)) -
        Real.sin ((4 : ℝ) ^ k * alpha * (t - u)) =
        4 * Real.sin ((4 : ℝ) ^ k * alpha * u / 2) ^ 2 * Real.sin ((4 : ℝ) ^ k * alpha * t) := by
      have ha : (4 : ℝ) ^ k * alpha * (t + u) =
          (4 : ℝ) ^ k * alpha * t + (4 : ℝ) ^ k * alpha * u := by ring
      have hb : (4 : ℝ) ^ k * alpha * (t - u) =
          (4 : ℝ) ^ k * alpha * t - (4 : ℝ) ^ k * alpha * u := by ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      have hc : Real.cos ((4 : ℝ) ^ k * alpha * u) =
          1 - 2 * Real.sin ((4 : ℝ) ^ k * alpha * u / 2) ^ 2 := by
        have hcos := Real.cos_two_mul ((4 : ℝ) ^ k * alpha * u / 2)
        have hsq := Real.sin_sq_add_cos_sq ((4 : ℝ) ^ k * alpha * u / 2)
        rw [show 2 * ((4 : ℝ) ^ k * alpha * u / 2) = (4 : ℝ) ^ k * alpha * u by ring] at hcos
        linarith
      rw [hc]
      ring
    calc 2 * ((4 : ℝ) ^ (-(k : ℤ)) * Real.sin ((4 : ℝ) ^ k * alpha * t)) -
          (4 : ℝ) ^ (-(k : ℤ)) * Real.sin ((4 : ℝ) ^ k * alpha * (t + u)) -
          (4 : ℝ) ^ (-(k : ℤ)) * Real.sin ((4 : ℝ) ^ k * alpha * (t - u))
        = (4 : ℝ) ^ (-(k : ℤ)) * (2 * Real.sin ((4 : ℝ) ^ k * alpha * t) -
            Real.sin ((4 : ℝ) ^ k * alpha * (t + u)) - Real.sin ((4 : ℝ) ^ k * alpha * (t - u))) := by ring
      _ = (4 : ℝ) ^ (-(k : ℤ)) *
            (4 * Real.sin ((4 : ℝ) ^ k * alpha * u / 2) ^ 2 * Real.sin ((4 : ℝ) ^ k * alpha * t)) := by
          rw [htrig]
  rw [hid]
  let S₁ := (Finset.range N).filter (fun k : ℕ => (4 : ℝ) ^ k * alpha * h ≤ 1)
  let S₂ := (Finset.range N).filter (fun k : ℕ => 1 < (4 : ℝ) ^ k * alpha * h)
  have hpart : Finset.range N = S₁ ∪ S₂ := by
    ext k
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hk
      rcases le_or_gt ((4 : ℝ) ^ k * alpha * h) 1 with hle | hgt
      · exact Or.inl ⟨hk, hle⟩
      · exact Or.inr ⟨hk, hgt⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2
    linarith
  have hbound1 : ∑ k ∈ S₁, (4 : ℝ) ^ (-(k : ℤ)) *
      (4 * Real.sin ((4 : ℝ) ^ k * alpha * u / 2) ^ 2 * |Real.sin ((4 : ℝ) ^ k * alpha * t)|) ≤
      (4 / 3 : ℝ) * alpha * h := by
    have hterm : ∀ k ∈ S₁, (4 : ℝ) ^ (-(k : ℤ)) *
        (4 * Real.sin ((4 : ℝ) ^ k * alpha * u / 2) ^ 2 * |Real.sin ((4 : ℝ) ^ k * alpha * t)|) ≤
        (alpha * h) ^ 2 * (4 : ℝ) ^ k := by
      intro k _
      have hsin1 : |Real.sin ((4 : ℝ) ^ k * alpha * u / 2)| ≤ (4 : ℝ) ^ k * alpha * h / 2 := by
        calc |Real.sin ((4 : ℝ) ^ k * alpha * u / 2)|
            ≤ |(4 : ℝ) ^ k * alpha * u / 2| := Real.abs_sin_le_abs
          _ = (4 : ℝ) ^ k * alpha * |u| / 2 := by
              rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos alpha_pos,
                abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ (4 : ℝ) ^ k * alpha * h / 2 := by have := alpha_pos; gcongr
      have hsin2 : Real.sin ((4 : ℝ) ^ k * alpha * u / 2) ^ 2 ≤ ((4 : ℝ) ^ k * alpha * h / 2) ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (Real.sin ((4 : ℝ) ^ k * alpha * u / 2))]
      have hsin_t : |Real.sin ((4 : ℝ) ^ k * alpha * t)| ≤ 1 := Real.abs_sin_le_one _
      calc (4 : ℝ) ^ (-(k : ℤ)) *
            (4 * Real.sin ((4 : ℝ) ^ k * alpha * u / 2) ^ 2 * |Real.sin ((4 : ℝ) ^ k * alpha * t)|)
          ≤ (4 : ℝ) ^ (-(k : ℤ)) * (4 * ((4 : ℝ) ^ k * alpha * h / 2) ^ 2 * 1) := by
            gcongr
        _ = (alpha * h) ^ 2 * ((4 : ℝ) ^ (-(k : ℤ)) * (4 : ℝ) ^ k) * (4 : ℝ) ^ k := by ring
        _ = (alpha * h) ^ 2 * (4 : ℝ) ^ k := by
            rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), mul_one]
    have hsum1 : ∑ k ∈ S₁, (4 : ℝ) ^ k ≤ 4 / (3 * alpha * h) := by
      by_cases hne : S₁.Nonempty
      · obtain ⟨kmax, hkmax_mem, hkmax⟩ := S₁.exists_max_image id hne
        have hsub : S₁ ⊆ Finset.range (kmax + 1) := fun k hk =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hkmax k hk))
        have hs_le : ∑ k ∈ S₁, (4 : ℝ) ^ k ≤ ∑ k ∈ Finset.range (kmax + 1), (4 : ℝ) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        have hgeom : ∑ k ∈ Finset.range (kmax + 1), (4 : ℝ) ^ k = ((4 : ℝ) ^ (kmax + 1) - 1) / 3 := by
          have := geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1) (kmax + 1)
          linarith
        have hkmax_cond : (4 : ℝ) ^ kmax * alpha * h ≤ 1 := (Finset.mem_filter.mp hkmax_mem).2
        have h4kmax : (4 : ℝ) ^ (kmax + 1) ≤ 4 / (alpha * h) := by
          rw [pow_succ', le_div_iff₀ (mul_pos alpha_pos hh)]
          linarith
        calc ∑ k ∈ S₁, (4 : ℝ) ^ k ≤ ((4 : ℝ) ^ (kmax + 1) - 1) / 3 := hs_le.trans hgeom.le
          _ ≤ (4 / (alpha * h)) / 3 := by linarith
          _ = 4 / (3 * alpha * h) := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        have := alpha_pos
        positivity
    calc ∑ k ∈ S₁, (4 : ℝ) ^ (-(k : ℤ)) *
          (4 * Real.sin ((4 : ℝ) ^ k * alpha * u / 2) ^ 2 * |Real.sin ((4 : ℝ) ^ k * alpha * t)|)
        ≤ ∑ k ∈ S₁, (alpha * h) ^ 2 * (4 : ℝ) ^ k := Finset.sum_le_sum hterm
      _ = (alpha * h) ^ 2 * ∑ k ∈ S₁, (4 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (alpha * h) ^ 2 * (4 / (3 * alpha * h)) := by gcongr
      _ = (4 / 3 : ℝ) * alpha * h := by
          have ha : alpha ≠ 0 := alpha_pos.ne'
          have hhne : h ≠ 0 := hh.ne'
          field_simp
  have hbound2 : ∑ k ∈ S₂, (4 : ℝ) ^ (-(k : ℤ)) *
      (4 * Real.sin ((4 : ℝ) ^ k * alpha * u / 2) ^ 2 * |Real.sin ((4 : ℝ) ^ k * alpha * t)|) ≤
      (16 / 3 : ℝ) * alpha * h := by
    have hterm : ∀ k ∈ S₂, (4 : ℝ) ^ (-(k : ℤ)) *
        (4 * Real.sin ((4 : ℝ) ^ k * alpha * u / 2) ^ 2 * |Real.sin ((4 : ℝ) ^ k * alpha * t)|) ≤
        4 * (1 / 4 : ℝ) ^ k := by
      intro k _
      have h1 : Real.sin ((4 : ℝ) ^ k * alpha * u / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have h2 : |Real.sin ((4 : ℝ) ^ k * alpha * t)| ≤ 1 := Real.abs_sin_le_one _
      calc (4 : ℝ) ^ (-(k : ℤ)) *
            (4 * Real.sin ((4 : ℝ) ^ k * alpha * u / 2) ^ 2 * |Real.sin ((4 : ℝ) ^ k * alpha * t)|)
          ≤ (4 : ℝ) ^ (-(k : ℤ)) * (4 * 1 * 1) := by gcongr
        _ = 4 * (1 / 4 : ℝ) ^ k := by
            rw [zpow_neg, zpow_natCast, ← one_div, ← one_div_pow]; ring
    have hsum2 : ∑ k ∈ S₂, (1 / 4 : ℝ) ^ k ≤ (4 / 3 : ℝ) * alpha * h := by
      by_cases hne : S₂.Nonempty
      · obtain ⟨kmin, hkmin_mem, hkmin⟩ := S₂.exists_min_image id hne
        have hkmin_cond : 1 < (4 : ℝ) ^ kmin * alpha * h := (Finset.mem_filter.mp hkmin_mem).2
        have hsub : S₂ ⊆ Finset.Ico kmin N := fun k hk =>
          Finset.mem_Ico.mpr ⟨hkmin k hk, (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)⟩
        have hs_le : ∑ k ∈ S₂, (1 / 4 : ℝ) ^ k ≤ ∑ k ∈ Finset.Ico kmin N, (1 / 4 : ℝ) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        have hkmin_le : kmin ≤ N := (Finset.mem_range.mp (Finset.mem_filter.mp hkmin_mem).1).le
        have hIco : ∑ k ∈ Finset.Ico kmin N, (1 / 4 : ℝ) ^ k ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ kmin := by
          have hIco_eq : Finset.Ico kmin N = Finset.Ico (0 + kmin) (N - kmin + kmin) := by
            rw [zero_add, Nat.sub_add_cancel hkmin_le]
          rw [hIco_eq, ← Finset.sum_Ico_add' (fun k => (1 / 4 : ℝ) ^ k) 0 (N - kmin) kmin]
          have : ∑ k ∈ Finset.Ico 0 (N - kmin), (1 / 4 : ℝ) ^ (k + kmin) =
              (1 / 4 : ℝ) ^ kmin * ∑ k ∈ Finset.range (N - kmin), (1 / 4 : ℝ) ^ k := by
            rw [Nat.Ico_zero_eq_range, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by rw [pow_add, mul_comm]
          rw [this, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1) (N - kmin)]
          have h0 : 0 ≤ (1 / 4 : ℝ) ^ (N - kmin) := by positivity
          have hfrac : ((1 / 4 : ℝ) ^ (N - kmin) - 1) / (1 / 4 - 1) ≤ 4 / 3 := by
            rw [show ((1 / 4 : ℝ) ^ (N - kmin) - 1) / (1 / 4 - 1) =
              (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (N - kmin)) by ring]
            linarith
          calc (1 / 4 : ℝ) ^ kmin * (((1 / 4 : ℝ) ^ (N - kmin) - 1) / (1 / 4 - 1))
              ≤ (1 / 4 : ℝ) ^ kmin * (4 / 3) := by gcongr
            _ = (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ kmin := by ring
        have hinv : (1 / 4 : ℝ) ^ kmin < alpha * h := by
          rw [one_div_pow, div_lt_iff₀ (by positivity)]
          linarith
        calc ∑ k ∈ S₂, (1 / 4 : ℝ) ^ k ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ kmin := hs_le.trans hIco
          _ ≤ (4 / 3 : ℝ) * (alpha * h) := by gcongr
          _ = (4 / 3 : ℝ) * alpha * h := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        have := alpha_pos
        positivity
    calc ∑ k ∈ S₂, (4 : ℝ) ^ (-(k : ℤ)) *
          (4 * Real.sin ((4 : ℝ) ^ k * alpha * u / 2) ^ 2 * |Real.sin ((4 : ℝ) ^ k * alpha * t)|)
        ≤ ∑ k ∈ S₂, 4 * (1 / 4 : ℝ) ^ k := Finset.sum_le_sum hterm
      _ = 4 * ∑ k ∈ S₂, (1 / 4 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * ((4 / 3 : ℝ) * alpha * h) := by gcongr
      _ = (16 / 3 : ℝ) * alpha * h := by ring
  calc |∑ k ∈ Finset.range N, (4 : ℝ) ^ (-(k : ℤ)) *
        (4 * Real.sin ((4 : ℝ) ^ k * alpha * u / 2) ^ 2 * Real.sin ((4 : ℝ) ^ k * alpha * t))|
      ≤ ∑ k ∈ Finset.range N, |(4 : ℝ) ^ (-(k : ℤ)) *
          (4 * Real.sin ((4 : ℝ) ^ k * alpha * u / 2) ^ 2 * Real.sin ((4 : ℝ) ^ k * alpha * t))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range N, (4 : ℝ) ^ (-(k : ℤ)) *
          (4 * Real.sin ((4 : ℝ) ^ k * alpha * u / 2) ^ 2 * |Real.sin ((4 : ℝ) ^ k * alpha * t)|) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
    _ = (∑ k ∈ S₁, _) + (∑ k ∈ S₂, _) := by
        rw [hpart, Finset.sum_union hdisj]
    _ ≤ (4 / 3 : ℝ) * alpha * h + (16 / 3 : ℝ) * alpha * h := add_le_add hbound1 hbound2
    _ ≤ 8 * alpha * h := by linarith [mul_pos alpha_pos hh]

noncomputable def fN (n N : ℕ) (x : E n) : ℝ := eta n x * SN N (x 0)

lemma fN_contDiff (n N : ℕ) : ContDiff ℝ ∞ (fN n N) :=
  (eta_contDiff n).mul ((SN_contDiff N).comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) 0).contDiff)

lemma fN_hasCompactSupport (n N : ℕ) : HasCompactSupport (fN n N) :=
  (eta_hasCompactSupport n).mul_right

lemma besovNorm_fN_top_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (p : ℝ≥0∞), 1 ≤ p →
      besovNorm (n + 1) p ⊤ (fN n N) ≤ ENNReal.ofReal C * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1) := by
  obtain ⟨M₁, M₂, hM₁_nonneg, hM₂_nonneg, hM₁, hlip⟩ := eta_deriv_bounds n
  have halpha := alpha_pos
  refine ⟨4 / 3 + (8 * alpha + 8 / 3 * M₂ + 16 / 3 * M₁), by positivity, fun N p hp => ?_⟩
  refine besovNorm_top_le_of_bounds hp (fN_contDiff n N).continuous
    (fun x hx => by simp [fN, eta_eq_zero hx])
    (by norm_num) (by positivity)
    (fun x => by
      rw [fN, abs_mul]
      calc |eta n x| * |SN N (x 0)| ≤ 1 * (4 / 3) := mul_le_mul (eta_abs_le n x) (SN_abs_le N _)
            (abs_nonneg _) zero_le_one
        _ = 4 / 3 := one_mul _)
    (fun h hh v hv x => ?_)
  have hv0 : |v 0| ≤ h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
  have hid := second_diff_prod_eq (eta n x) (SN N (x 0))
    (eta n (x + v)) (SN N (x 0 + v 0))
    (eta n (x - v)) (SN N (x 0 - v 0))
  have h1 : |eta n x * (2 * SN N (x 0) - SN N (x 0 + v 0) - SN N (x 0 - v 0))| ≤ 8 * alpha * h := by
    rw [abs_mul]
    calc |eta n x| * |2 * SN N (x 0) - SN N (x 0 + v 0) - SN N (x 0 - v 0)|
        ≤ 1 * (8 * alpha * h) := mul_le_mul (eta_abs_le n x) (SN_second_diff_le N _ hv0 hh.1)
          (abs_nonneg _) zero_le_one
      _ = 8 * alpha * h := one_mul _
  have h2 : |(2 * eta n x - eta n (x + v) - eta n (x - v)) * SN N (x 0)| ≤ 8 / 3 * M₂ * h := by
    rw [abs_mul]
    have h2eta := second_diff_le_of_fderiv_lip (eta_contDiff n) hM₂_nonneg hlip x v
    have hvh : ‖v‖ ^ 2 ≤ h := by
      have : ‖v‖ ^ 2 ≤ h ^ 2 := by nlinarith [norm_nonneg v, hv]
      nlinarith [hh.1, hh.2]
    calc |2 * eta n x - eta n (x + v) - eta n (x - v)| * |SN N (x 0)|
        ≤ (2 * M₂ * ‖v‖ ^ 2) * (4 / 3) := mul_le_mul h2eta (SN_abs_le N _) (abs_nonneg _)
          (by positivity)
      _ ≤ (2 * M₂ * h) * (4 / 3) := by gcongr
      _ = 8 / 3 * M₂ * h := by ring
  have h3 : |(eta n (x + v) - eta n x) * (SN N (x 0 + v 0) - SN N (x 0))| ≤ 8 / 3 * M₁ * h := by
    rw [abs_mul]
    have h_eta : |eta n (x + v) - eta n x| ≤ M₁ * h := by
      calc |eta n (x + v) - eta n x| ≤ M₁ * ‖(x + v) - x‖ := abs_eta_sub_le hM₁ (x + v) x
        _ = M₁ * ‖v‖ := by simp
        _ ≤ M₁ * h := by gcongr
    have h_S : |SN N (x 0 + v 0) - SN N (x 0)| ≤ 8 / 3 := by
      calc |SN N (x 0 + v 0) - SN N (x 0)| ≤ |SN N (x 0 + v 0)| + |SN N (x 0)| := abs_sub _ _
        _ ≤ 4 / 3 + 4 / 3 := add_le_add (SN_abs_le N _) (SN_abs_le N _)
        _ = 8 / 3 := by norm_num
    calc |eta n (x + v) - eta n x| * |SN N (x 0 + v 0) - SN N (x 0)|
        ≤ (M₁ * h) * (8 / 3) := mul_le_mul h_eta h_S (abs_nonneg _) (mul_nonneg hM₁_nonneg hh.1.le)
      _ = 8 / 3 * M₁ * h := by ring
  have h4 : |(eta n (x - v) - eta n x) * (SN N (x 0 - v 0) - SN N (x 0))| ≤ 8 / 3 * M₁ * h := by
    rw [abs_mul]
    have h_eta : |eta n (x - v) - eta n x| ≤ M₁ * h := by
      calc |eta n (x - v) - eta n x| ≤ M₁ * ‖(x - v) - x‖ := abs_eta_sub_le hM₁ (x - v) x
        _ = M₁ * ‖-v‖ := by simp
        _ = M₁ * ‖v‖ := by rw [norm_neg]
        _ ≤ M₁ * h := by gcongr
    have h_S : |SN N (x 0 - v 0) - SN N (x 0)| ≤ 8 / 3 := by
      calc |SN N (x 0 - v 0) - SN N (x 0)| ≤ |SN N (x 0 - v 0)| + |SN N (x 0)| := abs_sub _ _
        _ ≤ 4 / 3 + 4 / 3 := add_le_add (SN_abs_le N _) (SN_abs_le N _)
        _ = 8 / 3 := by norm_num
    calc |eta n (x - v) - eta n x| * |SN N (x 0 - v 0) - SN N (x 0)|
        ≤ (M₁ * h) * (8 / 3) := mul_le_mul h_eta h_S (abs_nonneg _) (mul_nonneg hM₁_nonneg hh.1.le)
      _ = 8 / 3 * M₁ * h := by ring
  calc |2 * fN n N x - fN n N (x + v) - fN n N (x - v)|
      = |2 * (eta n x * SN N (x 0)) - eta n (x + v) * SN N (x 0 + v 0) -
          eta n (x - v) * SN N (x 0 - v 0)| := rfl
    _ = |eta n x * (2 * SN N (x 0) - SN N (x 0 + v 0) - SN N (x 0 - v 0)) +
          (2 * eta n x - eta n (x + v) - eta n (x - v)) * SN N (x 0) -
          (eta n (x + v) - eta n x) * (SN N (x 0 + v 0) - SN N (x 0)) -
          (eta n (x - v) - eta n x) * (SN N (x 0 - v 0) - SN N (x 0))| := by rw [hid]
    _ ≤ |eta n x * (2 * SN N (x 0) - SN N (x 0 + v 0) - SN N (x 0 - v 0))| +
          |(2 * eta n x - eta n (x + v) - eta n (x - v)) * SN N (x 0)| +
          |(eta n (x + v) - eta n x) * (SN N (x 0 + v 0) - SN N (x 0))| +
          |(eta n (x - v) - eta n x) * (SN N (x 0 - v 0) - SN N (x 0))| := by
        have := abs_sub (eta n x * (2 * SN N (x 0) - SN N (x 0 + v 0) - SN N (x 0 - v 0)) +
          (2 * eta n x - eta n (x + v) - eta n (x - v)) * SN N (x 0) -
          (eta n (x + v) - eta n x) * (SN N (x 0 + v 0) - SN N (x 0)))
          ((eta n (x - v) - eta n x) * (SN N (x 0 - v 0) - SN N (x 0)))
        have := abs_sub (eta n x * (2 * SN N (x 0) - SN N (x 0 + v 0) - SN N (x 0 - v 0)) +
          (2 * eta n x - eta n (x + v) - eta n (x - v)) * SN N (x 0))
          ((eta n (x + v) - eta n x) * (SN N (x 0 + v 0) - SN N (x 0)))
        have := abs_add_le (eta n x * (2 * SN N (x 0) - SN N (x 0 + v 0) - SN N (x 0 - v 0)))
          ((2 * eta n x - eta n (x + v) - eta n (x - v)) * SN N (x 0))
        linarith
    _ ≤ 8 * alpha * h + 8 / 3 * M₂ * h + 8 / 3 * M₁ * h + 8 / 3 * M₁ * h := by linarith
    _ = (8 * alpha + 8 / 3 * M₂ + 16 / 3 * M₁) * h := by ring

/-! ## L^2, L^4, and L^1 lower bound for DN on [0, 1/32] -/

lemma integral_cos_nat_mul_two_pi (m : ℕ) :
    ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * u) = if m = 0 then 2 * Real.pi else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    rw [intervalIntegral.integral_comp_mul_left (fun u => Real.cos u) hm',
      integral_cos,
      show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
    simp

lemma integral_cos_mul_cos_two_pi (m n : ℕ) :
    ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * u) * Real.cos ((n : ℝ) * u) =
      if m = n then (if m = 0 then 2 * Real.pi else Real.pi) else 0 := by
  have h_eq : ∀ u : ℝ, Real.cos ((m : ℝ) * u) * Real.cos ((n : ℝ) * u) =
      (Real.cos (((m + n : ℕ) : ℝ) * u) + Real.cos (((m : ℤ) - n : ℤ).natAbs * u)) / 2 := by
    intro u
    have h1 := Real.cos_add ((m : ℝ) * u) ((n : ℝ) * u)
    have h2 := Real.cos_sub ((m : ℝ) * u) ((n : ℝ) * u)
    have h_abs : Real.cos (((m : ℤ) - n : ℤ).natAbs * u) = Real.cos ((m : ℝ) * u - (n : ℝ) * u) := by
      rcases le_total m n with hmn | hnm
      · have hcast : (((m : ℤ) - n : ℤ).natAbs : ℝ) = (n : ℝ) - (m : ℝ) := by
          have : ((m : ℤ) - n).natAbs = n - m := by omega
          rw [this, Nat.cast_sub hmn]
        rw [hcast, sub_mul, ← neg_sub ((n : ℝ) * u) ((m : ℝ) * u), Real.cos_neg]
      · have hcast : (((m : ℤ) - n : ℤ).natAbs : ℝ) = (m : ℝ) - (n : ℝ) := by
          have : ((m : ℤ) - n).natAbs = m - n := by omega
          rw [this, Nat.cast_sub hnm]
        rw [hcast, sub_mul]
    rw [h_abs, show (((m + n : ℕ) : ℝ) * u) = (m : ℝ) * u + (n : ℝ) * u by push_cast; ring]
    linarith
  simp_rw [h_eq, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_add
    ((show Continuous (fun x : ℝ => Real.cos (((m + n : ℕ) : ℝ) * x)) by continuity).intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => Real.cos ((((m : ℤ) - n : ℤ).natAbs : ℝ) * x)) by continuity).intervalIntegrable _ _)]
  rw [integral_cos_nat_mul_two_pi (m + n), integral_cos_nat_mul_two_pi ((m : ℤ) - n).natAbs]
  split_ifs with hmn hm0 hmn0 hd0 <;> simp_all <;> try omega

lemma pow4_add_inj_ordered {j k a b : ℕ} (hjk : k ≤ j) (hab : b ≤ a)
    (h : 4 ^ j + 4 ^ k = 4 ^ a + 4 ^ b) : j = a ∧ k = b := by
  wlog hja : a ≤ j generalizing j k a b
  · have := this hab hjk h.symm (by omega)
    exact ⟨this.1.symm, this.2.symm⟩
  rcases eq_or_lt_of_le hja with rfl | hgt
  · have : 4 ^ k = 4 ^ b := by omega
    exact ⟨rfl, Nat.pow_right_injective (by norm_num) this⟩
  · exfalso
    have ha : 4 ^ a ≤ 4 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hb : 4 ^ b ≤ 4 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hj : 4 ^ j = 4 * 4 ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
    have h4pos : 0 < 4 ^ (j - 1) := pow_pos (by norm_num) _
    have hkpos : 0 < 4 ^ k := pow_pos (by norm_num) _
    omega

lemma pow4_add_inj {j k a b : ℕ} (h : 4 ^ j + 4 ^ k = 4 ^ a + 4 ^ b) :
    (j = a ∧ k = b) ∨ (j = b ∧ k = a) := by
  rcases le_total k j with hkj | hjk <;> rcases le_total b a with hba | hab
  · exact Or.inl (pow4_add_inj_ordered hkj hba h)
  · have := pow4_add_inj_ordered hkj hab (by omega : 4 ^ j + 4 ^ k = 4 ^ b + 4 ^ a)
    exact Or.inr this
  · have := pow4_add_inj_ordered hjk hba (by omega : 4 ^ k + 4 ^ j = 4 ^ a + 4 ^ b)
    exact Or.inr ⟨this.2, this.1⟩
  · have := pow4_add_inj_ordered hjk hab (by omega : 4 ^ k + 4 ^ j = 4 ^ b + 4 ^ a)
    exact Or.inl ⟨this.2, this.1⟩

lemma pow4_add_sub_disjoint {j k a b : ℕ} (hab : a > b) :
    4 ^ j + 4 ^ k ≠ 4 ^ a - 4 ^ b := by
  intro h
  have hba : 4 ^ b ≤ 4 ^ a := Nat.pow_le_pow_right (by norm_num) hab.le
  rcases lt_or_ge j a with hlt | hge
  · have h1 : 4 ^ j ≤ 4 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 4 ^ k ≤ 4 ^ (a - 1) := by
      rcases lt_or_ge k a with hka | hka
      · exact Nat.pow_le_pow_right (by norm_num) (by omega)
      · have : 4 ^ a ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hka
        have hj0 : 0 < 4 ^ j := pow_pos (by norm_num) j
        have hb0 : 0 < 4 ^ b := pow_pos (by norm_num) b
        omega
    have ha : 4 ^ a = 4 * 4 ^ (a - 1) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
    have ha1_pos : 0 < 4 ^ (a - 1) := pow_pos (by norm_num) _
    have hb : 4 ^ b ≤ 4 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have hja : 4 ^ a ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hge
    have hk0 : 0 < 4 ^ k := pow_pos (by norm_num) k
    have hb0 : 0 < 4 ^ b := pow_pos (by norm_num) b
    omega

lemma pow4_sub_inj {j k a b : ℕ} (hjk : j > k) (hab : a > b)
    (h : 4 ^ j - 4 ^ k = 4 ^ a - 4 ^ b) :
    j = a ∧ k = b := by
  wlog hja : j ≥ a generalizing j k a b
  · have := this hab hjk h.symm (by omega)
    exact ⟨this.1.symm, this.2.symm⟩
  rcases eq_or_lt_of_le hja with rfl | hgt
  · have : 4 ^ k = 4 ^ b := by
      have hk : 4 ^ k < 4 ^ a := Nat.pow_lt_pow_right (by norm_num) hjk
      have hb : 4 ^ b < 4 ^ a := Nat.pow_lt_pow_right (by norm_num) hab
      omega
    exact ⟨rfl, Nat.pow_right_injective (by norm_num) this⟩
  · exfalso
    have h1 : 4 ^ a ≤ 4 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 4 ^ k ≤ 4 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hj : 4 ^ j = 4 * 4 ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
    have hj1_pos : 0 < 4 ^ (j - 1) := pow_pos (by norm_num) _
    have hb0 : 0 < 4 ^ b := pow_pos (by norm_num) b
    omega

private lemma natAbs_pow4_sub_of_le {a b : ℕ} (h : a ≤ b) :
    ((4 ^ a : ℤ) - 4 ^ b).natAbs = 4 ^ b - 4 ^ a := by
  have hpow : 4 ^ a ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) h
  have hcast : ((4 ^ a : ℤ) - 4 ^ b) = -(((4 ^ b - 4 ^ a : ℕ) : ℤ)) := by
    rw [Nat.cast_sub hpow]; push_cast; ring
  rw [hcast, Int.natAbs_neg]
  simp

private lemma natAbs_pow4_sub_of_ge {a b : ℕ} (h : b ≤ a) :
    ((4 ^ a : ℤ) - 4 ^ b).natAbs = 4 ^ a - 4 ^ b := by
  rw [← Int.natAbs_neg, neg_sub]
  exact natAbs_pow4_sub_of_le h

lemma pow4_abs_sub_inj {j k a b : ℕ} (hjk : j ≠ k) (hab : a ≠ b)
    (h : ((4 ^ j : ℤ) - 4 ^ k).natAbs = ((4 ^ a : ℤ) - 4 ^ b).natAbs) :
    (j = a ∧ k = b) ∨ (j = b ∧ k = a) := by
  rcases lt_or_gt_of_ne hjk with h1 | h1 <;> rcases lt_or_gt_of_ne hab with h2 | h2
  · rw [natAbs_pow4_sub_of_le h1.le, natAbs_pow4_sub_of_le h2.le] at h
    have := pow4_sub_inj h1 h2 h
    exact Or.inl ⟨this.2, this.1⟩
  · rw [natAbs_pow4_sub_of_le h1.le, natAbs_pow4_sub_of_ge h2.le] at h
    have := pow4_sub_inj h1 h2 h
    exact Or.inr ⟨this.2, this.1⟩
  · rw [natAbs_pow4_sub_of_ge h1.le, natAbs_pow4_sub_of_le h2.le] at h
    have := pow4_sub_inj h1 h2 h
    exact Or.inr this
  · rw [natAbs_pow4_sub_of_ge h1.le, natAbs_pow4_sub_of_ge h2.le] at h
    exact Or.inl (pow4_sub_inj h1 h2 h)

lemma pow4_add_abs_sub_ne {j k a b : ℕ} :
    4 ^ j + 4 ^ k ≠ ((4 ^ a : ℤ) - 4 ^ b).natAbs := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [natAbs_pow4_sub_of_le hab.le]; exact pow4_add_sub_disjoint hab
  · simp
  · rw [natAbs_pow4_sub_of_ge hab.le]; exact pow4_add_sub_disjoint hab

noncomputable def D1 (N : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, Real.cos ((4 : ℝ) ^ k * u)

lemma D1_continuous (N : ℕ) : Continuous (D1 N) :=
  continuous_finset_sum _ fun _ _ => Real.continuous_cos.comp (continuous_const.mul continuous_id)

lemma integral_D1_sq (N : ℕ) :
    ∫ u in (0 : ℝ)..(2 * Real.pi), (D1 N u) ^ 2 = (N : ℝ) * Real.pi := by
  have hsq : ∀ u : ℝ, (D1 N u) ^ 2 = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      Real.cos (((4 ^ j : ℕ) : ℝ) * u) * Real.cos (((4 ^ k : ℕ) : ℝ) * u) := by
    intro u
    rw [D1, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by push_cast; rfl
  simp_rw [hsq]
  rw [intervalIntegral.integral_finset_sum]
  · have h_inner : ∀ j ∈ Finset.range N,
        ∫ u in (0 : ℝ)..(2 * Real.pi),
          ∑ k ∈ Finset.range N, Real.cos (((4 ^ j : ℕ) : ℝ) * u) * Real.cos (((4 ^ k : ℕ) : ℝ) * u) =
        ∑ k ∈ Finset.range N,
          ∫ u in (0 : ℝ)..(2 * Real.pi),
            Real.cos (((4 ^ j : ℕ) : ℝ) * u) * Real.cos (((4 ^ k : ℕ) : ℝ) * u) := by
      intro j _
      exact intervalIntegral.integral_finset_sum fun k _ =>
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hterm : ∀ j ∈ Finset.range N,
        ∫ u in (0 : ℝ)..(2 * Real.pi),
          ∑ k ∈ Finset.range N, Real.cos (((4 ^ j : ℕ) : ℝ) * u) * Real.cos (((4 ^ k : ℕ) : ℝ) * u) = Real.pi := by
      intro j hj
      rw [h_inner j hj]
      have h_eq : ∀ k ∈ Finset.range N,
          ∫ u in (0 : ℝ)..(2 * Real.pi),
            Real.cos (((4 ^ j : ℕ) : ℝ) * u) * Real.cos (((4 ^ k : ℕ) : ℝ) * u) =
            if k = j then Real.pi else 0 := by
        intro k _
        rw [integral_cos_mul_cos_two_pi (4 ^ j) (4 ^ k)]
        have h4 : (4 ^ j : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
        have hinj : 4 ^ j = 4 ^ k ↔ k = j := by
          rw [eq_comm]
          exact ⟨fun h => Nat.pow_right_injective (by norm_num) h, fun h => by rw [h]⟩
        simp [hinj, h4]
      rw [Finset.sum_congr rfl h_eq, Finset.sum_ite_eq', if_pos hj]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro j _
    exact Continuous.intervalIntegrable (continuous_finset_sum _ fun k _ =>
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))) _ _

lemma integral_D1_pow4_le (N : ℕ) :
    ∫ u in (0 : ℝ)..(2 * Real.pi), (D1 N u) ^ 4 ≤ 3 * Real.pi * (N : ℝ) ^ 2 := by
  let S := Finset.range N ×ˢ Finset.range N
  let addFreq (p : ℕ × ℕ) : ℕ := 4 ^ p.1 + 4 ^ p.2
  let subFreq (p : ℕ × ℕ) : ℕ := ((4 ^ p.1 : ℤ) - 4 ^ p.2).natAbs
  have hsq : ∀ u : ℝ, (D1 N u) ^ 2 =
      (1 / 2 : ℝ) * ∑ p ∈ S,
        (Real.cos ((addFreq p : ℝ) * u) + Real.cos ((subFreq p : ℝ) * u)) := by
    intro u
    rw [D1, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    change ∑ p ∈ S, Real.cos ((4 : ℝ) ^ p.1 * u) * Real.cos ((4 : ℝ) ^ p.2 * u) = _
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 := Real.cos_add ((4 : ℝ) ^ p.1 * u) ((4 : ℝ) ^ p.2 * u)
    have h2 := Real.cos_sub ((4 : ℝ) ^ p.1 * u) ((4 : ℝ) ^ p.2 * u)
    have hadd : (addFreq p : ℝ) * u = (4 : ℝ) ^ p.1 * u + (4 : ℝ) ^ p.2 * u := by
      dsimp [addFreq]; push_cast; ring
    have hsub : Real.cos ((subFreq p : ℝ) * u) =
        Real.cos ((4 : ℝ) ^ p.1 * u - (4 : ℝ) ^ p.2 * u) := by
      dsimp [subFreq]
      rcases le_total p.1 p.2 with hle | hle
      · rw [natAbs_pow4_sub_of_le hle, Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) hle)]
        push_cast
        rw [sub_mul, ← neg_sub ((4 : ℝ) ^ p.1 * u) ((4 : ℝ) ^ p.2 * u), Real.cos_neg]
      · rw [natAbs_pow4_sub_of_ge hle, Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) hle)]
        push_cast
        rw [sub_mul]
    rw [hadd, hsub]
    linarith
  have hpow4 : ∀ u : ℝ, (D1 N u) ^ 4 =
      (1 / 4 : ℝ) * ∑ p ∈ S, ∑ q ∈ S,
        (Real.cos ((addFreq p : ℝ) * u) * Real.cos ((addFreq q : ℝ) * u) +
         Real.cos ((addFreq p : ℝ) * u) * Real.cos ((subFreq q : ℝ) * u) +
         Real.cos ((subFreq p : ℝ) * u) * Real.cos ((addFreq q : ℝ) * u) +
         Real.cos ((subFreq p : ℝ) * u) * Real.cos ((subFreq q : ℝ) * u)) := by
    intro u
    calc (D1 N u) ^ 4 = (D1 N u) ^ 2 * (D1 N u) ^ 2 := by ring
      _ = (1 / 4 : ℝ) * ((∑ p ∈ S, (Real.cos ((addFreq p : ℝ) * u) + Real.cos ((subFreq p : ℝ) * u))) *
            (∑ q ∈ S, (Real.cos ((addFreq q : ℝ) * u) + Real.cos ((subFreq q : ℝ) * u)))) := by
          rw [hsq u]; ring
      _ = (1 / 4 : ℝ) * ∑ p ∈ S, ∑ q ∈ S, _ := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
  simp_rw [hpow4]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum]
  swap
  · intro p _
    exact Continuous.intervalIntegrable (continuous_finset_sum _ fun q _ => by continuity) _ _
  have hint_prod : ∀ m k : ℕ, IntervalIntegrable
      (fun u => Real.cos ((m : ℝ) * u) * Real.cos ((k : ℝ) * u)) volume 0 (2 * Real.pi) :=
    fun _ _ => Continuous.intervalIntegrable (by continuity) _ _
  have hS_card : (S.card : ℝ) = (N : ℝ) ^ 2 := by
    simp [S, Finset.card_product, sq]
  have h_sum1 : ∑ p ∈ S, ∑ q ∈ S,
      ∫ u in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((addFreq p : ℝ) * u) * Real.cos ((addFreq q : ℝ) * u) ≤
      2 * Real.pi * (N : ℝ) ^ 2 := by
    have hinner : ∀ p ∈ S, ∑ q ∈ S,
        ∫ u in (0 : ℝ)..(2 * Real.pi),
          Real.cos ((addFreq p : ℝ) * u) * Real.cos ((addFreq q : ℝ) * u) ≤ 2 * Real.pi := by
      intro p _
      have hsub : ∑ q ∈ S,
          ∫ u in (0 : ℝ)..(2 * Real.pi),
            Real.cos ((addFreq p : ℝ) * u) * Real.cos ((addFreq q : ℝ) * u) ≤
          ∑ q ∈ ({p, (p.2, p.1)} : Finset (ℕ × ℕ)), Real.pi := by
        calc ∑ q ∈ S,
              ∫ u in (0 : ℝ)..(2 * Real.pi),
                Real.cos ((addFreq p : ℝ) * u) * Real.cos ((addFreq q : ℝ) * u)
            ≤ ∑ q ∈ S, if q ∈ ({p, (p.2, p.1)} : Finset (ℕ × ℕ)) then Real.pi else 0 := by
              refine Finset.sum_le_sum fun q _ => ?_
              rw [integral_cos_mul_cos_two_pi (addFreq p) (addFreq q)]
              have hp0 : addFreq p ≠ 0 := by dsimp [addFreq]; positivity
              by_cases heq : addFreq p = addFreq q
              · rw [if_pos heq, if_neg hp0]
                have h_mem : q ∈ ({p, (p.2, p.1)} : Finset (ℕ × ℕ)) := by
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  rcases pow4_add_inj heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · left; ext <;> omega
                  · right; ext <;> omega
                rw [if_pos h_mem]
              · rw [if_neg heq]
                split_ifs <;> linarith [Real.pi_pos]
          _ = ∑ q ∈ S.filter (fun q => q ∈ ({p, (p.2, p.1)} : Finset (ℕ × ℕ))), Real.pi := by
              rw [Finset.sum_filter]
          _ ≤ ∑ _q ∈ ({p, (p.2, p.1)} : Finset (ℕ × ℕ)), Real.pi := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => (Finset.mem_filter.mp hq).2)
                (fun _ _ _ => Real.pi_pos.le)
      refine hsub.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ({p, (p.2, p.1)} : Finset (ℕ × ℕ)).card ≤ 2 := Finset.card_le_two
      have : (({p, (p.2, p.1)} : Finset (ℕ × ℕ)).card : ℝ) ≤ 2 := by exact_mod_cast hcard
      nlinarith [Real.pi_pos]
    calc ∑ p ∈ S, ∑ q ∈ S, _ ≤ ∑ _p ∈ S, (2 * Real.pi) := Finset.sum_le_sum hinner
      _ = (S.card : ℝ) * (2 * Real.pi) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * Real.pi * (N : ℝ) ^ 2 := by rw [hS_card]; ring
  have h_sum2 : ∑ p ∈ S, ∑ q ∈ S,
      ∫ u in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((addFreq p : ℝ) * u) * Real.cos ((subFreq q : ℝ) * u) = 0 := by
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    rw [integral_cos_mul_cos_two_pi (addFreq p) (subFreq q),
      if_neg (pow4_add_abs_sub_ne (j := p.1) (k := p.2) (a := q.1) (b := q.2))]
  have h_sum3 : ∑ p ∈ S, ∑ q ∈ S,
      ∫ u in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((subFreq p : ℝ) * u) * Real.cos ((addFreq q : ℝ) * u) = 0 := by
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    rw [integral_cos_mul_cos_two_pi (subFreq p) (addFreq q),
      if_neg (pow4_add_abs_sub_ne (j := q.1) (k := q.2) (a := p.1) (b := p.2)).symm]
  have h_sum4 : ∑ p ∈ S, ∑ q ∈ S,
      ∫ u in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((subFreq p : ℝ) * u) * Real.cos ((subFreq q : ℝ) * u) ≤
      10 * Real.pi * (N : ℝ) ^ 2 := by
    have hinner : ∀ p ∈ S, ∑ q ∈ S,
        ∫ u in (0 : ℝ)..(2 * Real.pi),
          Real.cos ((subFreq p : ℝ) * u) * Real.cos ((subFreq q : ℝ) * u) ≤
        if p.1 = p.2 then 2 * Real.pi * N else 2 * Real.pi := by
      intro p _
      by_cases hp_eq : p.1 = p.2
      · rw [if_pos hp_eq]
        have hdiag : ∀ q ∈ S,
            ∫ u in (0 : ℝ)..(2 * Real.pi),
              Real.cos ((subFreq p : ℝ) * u) * Real.cos ((subFreq q : ℝ) * u) =
            if q.1 = q.2 then 2 * Real.pi else 0 := by
          intro q _
          rw [integral_cos_mul_cos_two_pi (subFreq p) (subFreq q)]
          have hp0 : subFreq p = 0 := by simp [subFreq, hp_eq]
          have hq0 : subFreq q = 0 ↔ q.1 = q.2 := by
            dsimp [subFreq]
            rw [Int.natAbs_eq_zero, sub_eq_zero]
            norm_cast
            exact ⟨fun h => Nat.pow_right_injective (by norm_num) h, fun h => by rw [h]⟩
          rw [hp0]
          have hq0' : (0 = subFreq q) ↔ q.1 = q.2 := by rw [eq_comm]; exact hq0
          simp [hq0']
        rw [Finset.sum_congr rfl hdiag]
        calc ∑ q ∈ S, (if q.1 = q.2 then 2 * Real.pi else 0)
            ≤ ∑ _q ∈ S.filter (fun q => q.1 = q.2), (2 * Real.pi) := by
              rw [Finset.sum_filter]
          _ ≤ ∑ _q ∈ (Finset.range N).map ⟨fun i => (i, i), fun _ _ h => (Prod.ext_iff.mp h).1⟩,
                (2 * Real.pi) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_)
                (fun _ _ _ => by positivity)
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, S] at hq
              simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
              exact ⟨q.1, hq.1.1, Prod.ext rfl hq.2⟩
          _ = 2 * Real.pi * N := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      · rw [if_neg hp_eq]
        have hsub : ∑ q ∈ S,
            ∫ u in (0 : ℝ)..(2 * Real.pi),
              Real.cos ((subFreq p : ℝ) * u) * Real.cos ((subFreq q : ℝ) * u) ≤
            ∑ q ∈ ({p, (p.2, p.1)} : Finset (ℕ × ℕ)), Real.pi := by
          calc ∑ q ∈ S,
                ∫ u in (0 : ℝ)..(2 * Real.pi),
                  Real.cos ((subFreq p : ℝ) * u) * Real.cos ((subFreq q : ℝ) * u)
              ≤ ∑ q ∈ S, if q ∈ ({p, (p.2, p.1)} : Finset (ℕ × ℕ)) then Real.pi else 0 := by
                refine Finset.sum_le_sum fun q _ => ?_
                rw [integral_cos_mul_cos_two_pi (subFreq p) (subFreq q)]
                have hp0 : subFreq p ≠ 0 := by
                  intro h
                  dsimp [subFreq] at h
                  rw [Int.natAbs_eq_zero, sub_eq_zero] at h
                  exact hp_eq (Nat.pow_right_injective (by norm_num : 2 ≤ 4) (by exact_mod_cast h))
                by_cases heq : subFreq p = subFreq q
                · rw [if_pos heq, if_neg hp0]
                  have hq_ne : q.1 ≠ q.2 := by
                    intro hqq
                    have hq0 : subFreq q = 0 := by simp [subFreq, hqq]
                    exact hp0 (heq.trans hq0)
                  have h_mem : q ∈ ({p, (p.2, p.1)} : Finset (ℕ × ℕ)) := by
                    simp only [Finset.mem_insert, Finset.mem_singleton]
                    rcases pow4_abs_sub_inj hp_eq hq_ne heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · left; exact Prod.ext h1.symm h2.symm
                    · right; exact Prod.ext h2.symm h1.symm
                  rw [if_pos h_mem]
                · rw [if_neg heq]
                  split_ifs <;> linarith [Real.pi_pos]
            _ = ∑ q ∈ S.filter (fun q => q ∈ ({p, (p.2, p.1)} : Finset (ℕ × ℕ))), Real.pi := by
                rw [Finset.sum_filter]
            _ ≤ ∑ _q ∈ ({p, (p.2, p.1)} : Finset (ℕ × ℕ)), Real.pi := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => (Finset.mem_filter.mp hq).2)
                  (fun _ _ _ => Real.pi_pos.le)
        refine hsub.trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ({p, (p.2, p.1)} : Finset (ℕ × ℕ)).card ≤ 2 := Finset.card_le_two
        have : (({p, (p.2, p.1)} : Finset (ℕ × ℕ)).card : ℝ) ≤ 2 := by exact_mod_cast hcard
        nlinarith [Real.pi_pos]
    calc ∑ p ∈ S, ∑ q ∈ S, _
        ≤ ∑ p ∈ S, (if p.1 = p.2 then 2 * Real.pi * N else 2 * Real.pi) :=
          Finset.sum_le_sum hinner
      _ ≤ ∑ p ∈ S, ((if p.1 = p.2 then 2 * Real.pi * N else 0) + 2 * Real.pi) := by
          refine Finset.sum_le_sum fun p _ => ?_
          split_ifs <;> linarith [Real.pi_pos]
      _ = (∑ p ∈ S, if p.1 = p.2 then 2 * Real.pi * N else 0) + ∑ _p ∈ S, (2 * Real.pi) :=
          Finset.sum_add_distrib
      _ ≤ 2 * Real.pi * (N : ℝ) ^ 2 + 2 * Real.pi * (N : ℝ) ^ 2 := by
          refine add_le_add ?_ ?_
          · calc ∑ p ∈ S, (if p.1 = p.2 then 2 * Real.pi * N else 0)
                = ∑ _p ∈ S.filter (fun p => p.1 = p.2), (2 * Real.pi * N) := by
                  rw [Finset.sum_filter]
              _ ≤ ∑ _p ∈ (Finset.range N).map ⟨fun i => (i, i), fun _ _ h => (Prod.ext_iff.mp h).1⟩,
                    (2 * Real.pi * N) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
                    (fun _ _ _ => by positivity)
                  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, S] at hp
                  simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
                  exact ⟨p.1, hp.1.1, Prod.ext rfl hp.2⟩
              _ = 2 * Real.pi * (N : ℝ) ^ 2 := by
                  simp [Finset.sum_const, nsmul_eq_mul]; ring
          · rw [Finset.sum_const, nsmul_eq_mul, hS_card]
            exact le_of_eq (by ring)
      _ ≤ 10 * Real.pi * (N : ℝ) ^ 2 := by
          have : 0 ≤ Real.pi * (N : ℝ) ^ 2 := by positivity
          linarith
  have hsplit_sum : ∑ p ∈ S, ∫ u in (0 : ℝ)..(2 * Real.pi), ∑ q ∈ S,
      (Real.cos ((addFreq p : ℝ) * u) * Real.cos ((addFreq q : ℝ) * u) +
       Real.cos ((addFreq p : ℝ) * u) * Real.cos ((subFreq q : ℝ) * u) +
       Real.cos ((subFreq p : ℝ) * u) * Real.cos ((addFreq q : ℝ) * u) +
       Real.cos ((subFreq p : ℝ) * u) * Real.cos ((subFreq q : ℝ) * u)) =
      (∑ p ∈ S, ∑ q ∈ S, ∫ u in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((addFreq p : ℝ) * u) * Real.cos ((addFreq q : ℝ) * u)) +
      (∑ p ∈ S, ∑ q ∈ S, ∫ u in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((addFreq p : ℝ) * u) * Real.cos ((subFreq q : ℝ) * u)) +
      (∑ p ∈ S, ∑ q ∈ S, ∫ u in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((subFreq p : ℝ) * u) * Real.cos ((addFreq q : ℝ) * u)) +
      (∑ p ∈ S, ∑ q ∈ S, ∫ u in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((subFreq p : ℝ) * u) * Real.cos ((subFreq q : ℝ) * u)) := by
    have hstep : ∀ p ∈ S, ∫ u in (0 : ℝ)..(2 * Real.pi), ∑ q ∈ S,
        (Real.cos ((addFreq p : ℝ) * u) * Real.cos ((addFreq q : ℝ) * u) +
         Real.cos ((addFreq p : ℝ) * u) * Real.cos ((subFreq q : ℝ) * u) +
         Real.cos ((subFreq p : ℝ) * u) * Real.cos ((addFreq q : ℝ) * u) +
         Real.cos ((subFreq p : ℝ) * u) * Real.cos ((subFreq q : ℝ) * u)) =
        (∑ q ∈ S, ∫ u in (0 : ℝ)..(2 * Real.pi),
          Real.cos ((addFreq p : ℝ) * u) * Real.cos ((addFreq q : ℝ) * u)) +
        (∑ q ∈ S, ∫ u in (0 : ℝ)..(2 * Real.pi),
          Real.cos ((addFreq p : ℝ) * u) * Real.cos ((subFreq q : ℝ) * u)) +
        (∑ q ∈ S, ∫ u in (0 : ℝ)..(2 * Real.pi),
          Real.cos ((subFreq p : ℝ) * u) * Real.cos ((addFreq q : ℝ) * u)) +
        (∑ q ∈ S, ∫ u in (0 : ℝ)..(2 * Real.pi),
          Real.cos ((subFreq p : ℝ) * u) * Real.cos ((subFreq q : ℝ) * u)) := by
      intro p _
      simp_rw [Finset.sum_add_distrib]
      have hi1 : IntervalIntegrable (fun u => ∑ q ∈ S,
          Real.cos ((addFreq p : ℝ) * u) * Real.cos ((addFreq q : ℝ) * u)) volume 0 (2 * Real.pi) :=
        Continuous.intervalIntegrable (continuous_finset_sum _ fun q _ =>
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))) _ _
      have hi2 : IntervalIntegrable (fun u => ∑ q ∈ S,
          Real.cos ((addFreq p : ℝ) * u) * Real.cos ((subFreq q : ℝ) * u)) volume 0 (2 * Real.pi) :=
        Continuous.intervalIntegrable (continuous_finset_sum _ fun q _ =>
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))) _ _
      have hi3 : IntervalIntegrable (fun u => ∑ q ∈ S,
          Real.cos ((subFreq p : ℝ) * u) * Real.cos ((addFreq q : ℝ) * u)) volume 0 (2 * Real.pi) :=
        Continuous.intervalIntegrable (continuous_finset_sum _ fun q _ =>
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))) _ _
      have hi4 : IntervalIntegrable (fun u => ∑ q ∈ S,
          Real.cos ((subFreq p : ℝ) * u) * Real.cos ((subFreq q : ℝ) * u)) volume 0 (2 * Real.pi) :=
        Continuous.intervalIntegrable (continuous_finset_sum _ fun q _ =>
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))) _ _
      rw [intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
        intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_finset_sum (fun q _ => hint_prod _ _),
        intervalIntegral.integral_finset_sum (fun q _ => hint_prod _ _),
        intervalIntegral.integral_finset_sum (fun q _ => hint_prod _ _),
        intervalIntegral.integral_finset_sum (fun q _ => hint_prod _ _)]
    rw [Finset.sum_congr rfl hstep]
    simp only [Finset.sum_add_distrib]
  rw [hsplit_sum, h_sum2, h_sum3]
  linarith

lemma integral_DN_abs_ge (N : ℕ) (hN : 1 ≤ N) :
    (1 / 64 : ℝ) * Real.sqrt (1 / 3 : ℝ) * Real.sqrt N ≤
      ∫ t in (0 : ℝ)..(1 / 32 : ℝ), |DN N t| := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have h_holder : (∫⁻ u, ENNReal.ofReal ((D1 N u) ^ 2) ∂μ) ≤
      (∫⁻ u, ENNReal.ofReal |D1 N u| ∂μ) ^ (2 / 3 : ℝ) *
        (∫⁻ u, ENNReal.ofReal ((D1 N u) ^ 4) ∂μ) ^ (1 / 3 : ℝ) := by
    have hconj : Real.HolderConjugate (3 / 2 : ℝ) 3 := by
      rw [Real.holderConjugate_iff]
      norm_num
    let f : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (|D1 N u| ^ (2 / 3 : ℝ))
    let g : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (|D1 N u| ^ (4 / 3 : ℝ))
    have hf_meas : AEMeasurable f μ :=
      ((D1_continuous N).abs.rpow_const (fun _ => Or.inr (by norm_num))).measurable.ennreal_ofReal.aemeasurable
    have hg_meas : AEMeasurable g μ :=
      ((D1_continuous N).abs.rpow_const (fun _ => Or.inr (by norm_num))).measurable.ennreal_ofReal.aemeasurable
    have hfg := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hf_meas hg_meas
    have h_eq_fg : ∀ u, f u * g u = ENNReal.ofReal ((D1 N u) ^ 2) := by
      intro u
      dsimp [f, g]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
      congr 1
      by_cases hu : |D1 N u| = 0
      · have hu0 : D1 N u = 0 := abs_eq_zero.mp hu
        simp [hu0]
      · rw [← Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hu))]
        norm_num [zpow_neg_one]
    have h_eq_f : ∀ u, f u ^ (3 / 2 : ℝ) = ENNReal.ofReal |D1 N u| := by
      intro u
      dsimp [f]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by norm_num),
        ← Real.rpow_mul (abs_nonneg _)]
      norm_num
    have h_eq_g : ∀ u, g u ^ (3 : ℝ) = ENNReal.ofReal ((D1 N u) ^ 4) := by
      intro u
      dsimp [g]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by norm_num),
        ← Real.rpow_mul (abs_nonneg _)]
      norm_num
      rw [← ENNReal.ofReal_pow (abs_nonneg _),
        show |D1 N u| ^ 4 = (D1 N u) ^ 4 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]; ring]
    simp_rw [Pi.mul_apply, h_eq_fg, h_eq_f, h_eq_g] at hfg
    calc ∫⁻ u, ENNReal.ofReal ((D1 N u) ^ 2) ∂μ
        ≤ (∫⁻ u, ENNReal.ofReal |D1 N u| ∂μ) ^ (1 / (3 / 2 : ℝ)) *
            (∫⁻ u, ENNReal.ofReal ((D1 N u) ^ 4) ∂μ) ^ (1 / (3 : ℝ)) := hfg
      _ = (∫⁻ u, ENNReal.ofReal |D1 N u| ∂μ) ^ (2 / 3 : ℝ) *
            (∫⁻ u, ENNReal.ofReal ((D1 N u) ^ 4) ∂μ) ^ (1 / 3 : ℝ) := by
          norm_num [zpow_neg_one]
  have hl2 : ∫⁻ u, ENNReal.ofReal ((D1 N u) ^ 2) ∂μ = ENNReal.ofReal ((N : ℝ) * Real.pi) := by
    have hint2 : IntegrableOn (fun u => (D1 N u) ^ 2) (Set.Ioc 0 (2 * Real.pi)) volume :=
      ((D1_continuous N).pow 2).integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun _ => sq_nonneg _),
      ← intervalIntegral.integral_of_le h2pi.le, integral_D1_sq]
  have hl1 : ∫⁻ u, ENNReal.ofReal |D1 N u| ∂μ = ENNReal.ofReal (∫ u in (0 : ℝ)..(2 * Real.pi), |D1 N u|) := by
    have hint1 : IntegrableOn (fun u => |D1 N u|) (Set.Ioc 0 (2 * Real.pi)) volume :=
      (D1_continuous N).abs.integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ fun _ => abs_nonneg _),
      ← intervalIntegral.integral_of_le h2pi.le]
  have hl4 : ∫⁻ u, ENNReal.ofReal ((D1 N u) ^ 4) ∂μ ≤ ENNReal.ofReal (3 * Real.pi * (N : ℝ) ^ 2) := by
    have hint4 : IntegrableOn (fun u => (D1 N u) ^ 4) (Set.Ioc 0 (2 * Real.pi)) volume :=
      ((D1_continuous N).pow 4).integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint4 (ae_of_all _ fun u => by
        show 0 ≤ (D1 N u) ^ 4; positivity),
      ← intervalIntegral.integral_of_le h2pi.le]
    exact ENNReal.ofReal_le_ofReal (integral_D1_pow4_le N)
  have hI1_nonneg : 0 ≤ ∫ u in (0 : ℝ)..(2 * Real.pi), |D1 N u| :=
    intervalIntegral.integral_nonneg h2pi.le fun _ _ => abs_nonneg _
  have h_enn : ENNReal.ofReal ((N : ℝ) * Real.pi) ≤
      ENNReal.ofReal ((∫ u in (0 : ℝ)..(2 * Real.pi), |D1 N u|) ^ (2 / 3 : ℝ) *
        (3 * Real.pi * (N : ℝ) ^ 2) ^ (1 / 3 : ℝ)) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hI1_nonneg _),
      ← ENNReal.ofReal_rpow_of_nonneg hI1_nonneg (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    calc ENNReal.ofReal ((N : ℝ) * Real.pi) = ∫⁻ u, ENNReal.ofReal ((D1 N u) ^ 2) ∂μ := hl2.symm
      _ ≤ (∫⁻ u, ENNReal.ofReal |D1 N u| ∂μ) ^ (2 / 3 : ℝ) *
            (∫⁻ u, ENNReal.ofReal ((D1 N u) ^ 4) ∂μ) ^ (1 / 3 : ℝ) := h_holder
      _ ≤ (ENNReal.ofReal (∫ u in (0 : ℝ)..(2 * Real.pi), |D1 N u|)) ^ (2 / 3 : ℝ) *
            (ENNReal.ofReal (3 * Real.pi * (N : ℝ) ^ 2)) ^ (1 / 3 : ℝ) := by
          rw [hl1]; gcongr
  have h_real : (N : ℝ) * Real.pi ≤
      (∫ u in (0 : ℝ)..(2 * Real.pi), |D1 N u|) ^ (2 / 3 : ℝ) *
        (3 * Real.pi * (N : ℝ) ^ 2) ^ (1 / 3 : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_enn
  have h_cube : ((N : ℝ) * Real.pi) ^ 3 ≤
      (∫ u in (0 : ℝ)..(2 * Real.pi), |D1 N u|) ^ 2 * (3 * Real.pi * (N : ℝ) ^ 2) := by
    have hpow := Real.rpow_le_rpow (by positivity) h_real (by norm_num : (0 : ℝ) ≤ 3)
    rw [Real.mul_rpow (Real.rpow_nonneg hI1_nonneg _) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul hI1_nonneg, ← Real.rpow_mul (by positivity)] at hpow
    norm_num at hpow
    simpa [Real.rpow_natCast] using hpow
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have h_sq : (Real.pi ^ 2 / 3) * (N : ℝ) ≤ (∫ u in (0 : ℝ)..(2 * Real.pi), |D1 N u|) ^ 2 := by
    have hpos : 0 < 3 * Real.pi * (N : ℝ) ^ 2 := by positivity
    have h_mul : (Real.pi ^ 2 / 3 * (N : ℝ)) * (3 * Real.pi * (N : ℝ) ^ 2) ≤
        (∫ u in (0 : ℝ)..(2 * Real.pi), |D1 N u|) ^ 2 * (3 * Real.pi * (N : ℝ) ^ 2) := by
      calc (Real.pi ^ 2 / 3 * (N : ℝ)) * (3 * Real.pi * (N : ℝ) ^ 2)
          = ((N : ℝ) * Real.pi) ^ 3 := by ring
        _ ≤ (∫ u in (0 : ℝ)..(2 * Real.pi), |D1 N u|) ^ 2 * (3 * Real.pi * (N : ℝ) ^ 2) := h_cube
    exact le_of_mul_le_mul_right h_mul hpos
  have h_d1 : Real.pi * Real.sqrt (1 / 3 : ℝ) * Real.sqrt N ≤
      ∫ u in (0 : ℝ)..(2 * Real.pi), |D1 N u| := by
    have hsqrt := Real.sqrt_le_sqrt h_sq
    rw [Real.sqrt_sq hI1_nonneg, Real.sqrt_mul (by positivity),
      show Real.pi ^ 2 / 3 = Real.pi ^ 2 * (1 / 3) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le] at hsqrt
    exact hsqrt
  have h_sub : ∫ t in (0 : ℝ)..(1 / 32 : ℝ), |DN N t| =
      alpha⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), |D1 N u| := by
    have hdn : ∀ t : ℝ, |DN N t| = |D1 N (alpha * t)| := fun t => by
      simp [DN, D1, mul_assoc]
    simp_rw [hdn]
    rw [intervalIntegral.integral_comp_mul_left (fun u => |D1 N u|) alpha_pos.ne',
      mul_zero, show alpha * (1 / 32 : ℝ) = 2 * Real.pi by dsimp [alpha]; ring, smul_eq_mul]
  rw [h_sub]
  calc (1 / 64 : ℝ) * Real.sqrt (1 / 3 : ℝ) * Real.sqrt N
      = alpha⁻¹ * (Real.pi * Real.sqrt (1 / 3 : ℝ) * Real.sqrt N) := by
        dsimp [alpha]
        field_simp
    _ ≤ alpha⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), |D1 N u| :=
        mul_le_mul_of_nonneg_left h_d1 (inv_nonneg.mpr alpha_pos.le)

lemma DN_box_eLpNorm_restrict_lower (n N : ℕ) (hN : 1 ≤ N) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {E' : Type*} [NormedAddCommGroup E'] {F : E n → E'} (hF : Continuous F)
    (h_le : ∀ x ∈ boxSet n 0 (1 / 32) (1 / 16), |DN N (x 0)| ≤ ‖F x‖) :
    (ENNReal.ofReal (1 / 8 : ℝ)) ^ n *
      ENNReal.ofReal ((1 / 64 : ℝ) * Real.sqrt (1 / 3 : ℝ) * Real.sqrt N) ≤
      eLpNorm F p (volume.restrict (boxSet n 0 (1 / 32) (1 / 16))) := by
  have hbox := box_eLpNorm_restrict_lower_bound hp (by norm_num : (0 : ℝ) ≤ 1 / 32)
    (by norm_num : (1 / 32 : ℝ) - 0 ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (by norm_num : 2 * (1 / 16 : ℝ) ≤ 1) (DN_contDiff N).continuous hF h_le
  have h2r : 2 * (1 / 16 : ℝ) = 1 / 8 := by norm_num
  rw [h2r] at hbox
  refine le_trans ?_ hbox
  gcongr
  exact integral_DN_abs_ge N hN

lemma DN_box_eLpNorm_lower (n N : ℕ) (hN : 1 ≤ N) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {E' : Type*} [NormedAddCommGroup E'] {F : E n → E'} (hF : Continuous F)
    (h_le : ∀ x ∈ boxSet n 0 (1 / 32) (1 / 16), |DN N (x 0)| ≤ ‖F x‖) :
    (ENNReal.ofReal (1 / 8 : ℝ)) ^ n *
      ENNReal.ofReal ((1 / 64 : ℝ) * Real.sqrt (1 / 3 : ℝ) * Real.sqrt N) ≤
      eLpNorm F p volume :=
  (DN_box_eLpNorm_restrict_lower n N hN hp hF h_le).trans
    (eLpNorm_restrict_le F p volume (boxSet n 0 (1 / 32) (1 / 16)))

/-! ## Part A and Part B at q = ⊤ via fN -/

lemma besovNorm0_fN_top_lower (n N : ℕ) (hN : 1 ≤ N) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ENNReal.ofReal alpha * (ENNReal.ofReal (1 / 8 : ℝ)) ^ n *
      ENNReal.ofReal ((1 / 64 : ℝ) * Real.sqrt (1 / 3 : ℝ) * Real.sqrt N) ≤
      besovNorm0 (n + 1) p ⊤ (fN n N) + 1 := by
  let h : ℝ := min (1 / 16 : ℝ) (1 / (alpha ^ 2 * (4 : ℝ) ^ N))
  have hh_pos : 0 < h := by
    have : 0 < alpha ^ 2 * (4 : ℝ) ^ N := mul_pos (sq_pos_of_pos alpha_pos) (by positivity)
    exact lt_min (by norm_num) (one_div_pos.mpr this)
  have hh1 : h ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let v : E n := h • e0 n
  have hv_norm : ‖v‖ ≤ h := by
    rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_pos hh_pos]
  have h_on_box : ∀ x ∈ boxSet n 0 (1 / 32) (1 / 16),
      alpha * |DN N (x 0)| ≤ |((fN n N (x + v) - fN n N x) / h)| + 1 := by
    intro x hx
    rw [boxSet_mem_iff] at hx
    have hx_eta : eta n x = 1 := by
      refine eta_eq_one fun i => Fin.cases ?_ ?_ i
      · rw [abs_le]; exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
      · intro j; exact (abs_le.mpr (hx.2 j)).trans (by norm_num)
    have hxv_eta : eta n (x + v) = 1 := by
      refine eta_eq_one fun i => Fin.cases ?_ ?_ i
      · rw [add_smul_e0_apply_zero, abs_le]
        have hh16 : h ≤ 1 / 16 := min_le_left _ _
        exact ⟨by linarith [hx.1.1, hh_pos], by linarith [hx.1.2, hh16]⟩
      · intro j
        rw [add_smul_e0_apply_succ]
        exact (abs_le.mpr (hx.2 j)).trans (by norm_num)
    have hf_eq : (fN n N (x + v) - fN n N x) / h = (SN N (x 0 + h) - SN N (x 0)) / h := by
      simp [fN, hx_eta, hxv_eta, v, e0_apply_zero]
    rw [hf_eq]
    have hmvt : ∃ c ∈ Set.Ioo (x 0) (x 0 + h),
        (SN N (x 0 + h) - SN N (x 0)) / h = alpha * DN N c := by
      have h_exists := exists_hasDerivAt_eq_slope (SN N) (fun y => alpha * DN N y)
        (by linarith : x 0 < x 0 + h) (SN_contDiff N).continuous.continuousOn
        (fun y _ => hasDerivAt_SN N y)
      obtain ⟨c, hc, hslope⟩ := h_exists
      refine ⟨c, hc, ?_⟩
      rw [hslope]
      simp [div_eq_mul_inv]
    obtain ⟨c, hc, hslope⟩ := hmvt
    rw [hslope]
    have h_diff_DN : |alpha * DN N c - alpha * DN N (x 0)| ≤ 1 := by
      rw [← mul_sub, abs_mul, abs_of_pos alpha_pos]
      have h_deriv_DN : ∀ y : ℝ,
          ‖-∑ k ∈ Finset.range N, ((4 : ℝ) ^ k * alpha) * Real.sin ((4 : ℝ) ^ k * alpha * y)‖ ≤
            alpha * (4 : ℝ) ^ N := by
        intro y
        rw [Real.norm_eq_abs, abs_neg]
        have ha0 : 0 ≤ alpha := alpha_pos.le
        calc |∑ k ∈ Finset.range N, ((4 : ℝ) ^ k * alpha) * Real.sin ((4 : ℝ) ^ k * alpha * y)|
            ≤ ∑ k ∈ Finset.range N, |((4 : ℝ) ^ k * alpha) * Real.sin ((4 : ℝ) ^ k * alpha * y)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range N, (4 : ℝ) ^ k * alpha := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg (by norm_num) k) ha0)]
              exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg (by norm_num) k) ha0)
                (Real.abs_sin_le_one _)
          _ = alpha * ∑ k ∈ Finset.range N, (4 : ℝ) ^ k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          _ ≤ alpha * (4 : ℝ) ^ N := by
              refine mul_le_mul_of_nonneg_left ?_ ha0
              rw [geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1) N]
              have : 0 ≤ (4 : ℝ) ^ N := by positivity
              linarith
      have hmvt2 : |DN N c - DN N (x 0)| ≤ alpha * (4 : ℝ) ^ N * |c - x 0| := by
        have h_mv := norm_image_sub_le_of_norm_deriv_le_segment' (f := DN N)
          (f' := fun y => -∑ k ∈ Finset.range N, ((4 : ℝ) ^ k * alpha) * Real.sin ((4 : ℝ) ^ k * alpha * y))
          (a := x 0) (b := c)
          (fun y _ => (hasDerivAt_DN N y).hasDerivWithinAt)
          (fun y _ => h_deriv_DN y)
          c ⟨hc.1.le, le_rfl⟩
        rw [Real.norm_eq_abs] at h_mv
        simpa [abs_of_nonneg (by linarith [hc.1] : 0 ≤ c - x 0)] using h_mv
      have hc_dist : |c - x 0| ≤ h := by
        rw [abs_of_nonneg (by linarith [hc.1])]
        linarith [hc.2]
      have hh_bound : h ≤ 1 / (alpha ^ 2 * (4 : ℝ) ^ N) := min_le_right _ _
      calc alpha * |DN N c - DN N (x 0)|
          ≤ alpha * (alpha * (4 : ℝ) ^ N * h) :=
            mul_le_mul_of_nonneg_left
              (hmvt2.trans (mul_le_mul_of_nonneg_left hc_dist
                (mul_nonneg alpha_pos.le (pow_nonneg (by norm_num) N))))
              alpha_pos.le
        _ = (alpha ^ 2 * (4 : ℝ) ^ N) * h := by ring
        _ ≤ (alpha ^ 2 * (4 : ℝ) ^ N) * (1 / (alpha ^ 2 * (4 : ℝ) ^ N)) :=
            mul_le_mul_of_nonneg_left hh_bound
              (mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) N))
        _ = 1 :=
            mul_one_div_cancel (mul_ne_zero (pow_ne_zero _ alpha_pos.ne') (pow_ne_zero _ (by norm_num)))
    calc alpha * |DN N (x 0)| = |alpha * DN N (x 0)| := by rw [abs_mul, abs_of_pos alpha_pos]
      _ ≤ |alpha * DN N c| + |alpha * DN N c - alpha * DN N (x 0)| := by
          have := abs_sub (alpha * DN N c) (alpha * DN N c - alpha * DN N (x 0))
          rw [sub_sub_cancel] at this
          exact this
      _ ≤ |alpha * DN N c| + 1 := by linarith
  have hF_cont : Continuous (fun x : E n => (fN n N (x + v) - fN n N x) / h) :=
    (((fN_contDiff n N).continuous.comp (continuous_id.add continuous_const)).sub
      (fN_contDiff n N).continuous).div_const h
  have h_eLp_add : eLpNorm (fun x => alpha * DN N (x 0)) p (volume.restrict (boxSet n 0 (1 / 32) (1 / 16))) ≤
      eLpNorm (fun x => (fN n N (x + v) - fN n N x) / h) p (volume.restrict (boxSet n 0 (1 / 32) (1 / 16))) +
        eLpNorm (fun _ : E n => (1 : ℝ)) p (volume.restrict (boxSet n 0 (1 / 32) (1 / 16))) := by
    have htri := eLpNorm_add_le
      hF_cont.abs.aestronglyMeasurable
      (continuous_const : Continuous (fun _ : E n => (1 : ℝ))).aestronglyMeasurable hp
      (μ := volume.restrict (boxSet n 0 (1 / 32) (1 / 16)))
    have heq_norm : eLpNorm (fun x => |(fN n N (x + v) - fN n N x) / h|) p
        (volume.restrict (boxSet n 0 (1 / 32) (1 / 16))) =
        eLpNorm (fun x => (fN n N (x + v) - fN n N x) / h) p
          (volume.restrict (boxSet n 0 (1 / 32) (1 / 16))) := by
      simp_rw [← Real.norm_eq_abs]
      exact eLpNorm_norm (fun x => (fN n N (x + v) - fN n N x) / h)
    rw [heq_norm] at htri
    refine le_trans ?_ htri
    refine eLpNorm_mono_ae
      ((ae_restrict_mem (measurableSet_boxSet n 0 (1 / 32) (1 / 16))).mono fun x hx => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ |(fN n N (x + v) - fN n N x) / h| + 1)]
    simpa [abs_mul, abs_of_pos alpha_pos] using h_on_box x hx
  have h_const_le : eLpNorm (fun _ : E n => (1 : ℝ)) p (volume.restrict (boxSet n 0 (1 / 32) (1 / 16))) ≤ 1 := by
    have hvol : volume (boxSet n 0 (1 / 32) (1 / 16)) =
        ENNReal.ofReal (1 / 32 : ℝ) * (ENNReal.ofReal (1 / 8 : ℝ)) ^ n := by
      rw [volume_boxSet n (by norm_num) (by norm_num)]
      norm_num
    have hvol_le : volume (boxSet n 0 (1 / 32) (1 / 16)) ≤ 1 := by
      rw [hvol]
      calc ENNReal.ofReal (1 / 32 : ℝ) * (ENNReal.ofReal (1 / 8 : ℝ)) ^ n
          ≤ 1 * 1 ^ n := mul_le_mul' (ENNReal.ofReal_le_ofReal (by norm_num) |>.trans_eq ENNReal.ofReal_one)
            (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (by norm_num) |>.trans_eq ENNReal.ofReal_one) n)
        _ = 1 := by simp
    by_cases hp_top : p = ⊤
    · subst hp_top
      exact (eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun _ => by simp)).trans_eq ENNReal.ofReal_one
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      rw [eLpNorm_const' (1 : ℝ) hp0 hp_top, Measure.restrict_apply_univ, Real.enorm_eq_ofReal zero_le_one,
        ENNReal.ofReal_one, one_mul, one_div]
      rw [one_div (32 : ℝ)] at hvol_le
      exact ENNReal.rpow_le_one hvol_le (by positivity)
  have h_dn_lb : ENNReal.ofReal alpha * (ENNReal.ofReal (1 / 8 : ℝ)) ^ n *
      ENNReal.ofReal ((1 / 64 : ℝ) * Real.sqrt (1 / 3 : ℝ) * Real.sqrt N) ≤
      eLpNorm (fun x => alpha * DN N (x 0)) p (volume.restrict (boxSet n 0 (1 / 32) (1 / 16))) := by
    have h_mul : eLpNorm (fun x => alpha * DN N (x 0)) p (volume.restrict (boxSet n 0 (1 / 32) (1 / 16))) =
        ENNReal.ofReal alpha * eLpNorm (fun x => DN N (x 0)) p (volume.restrict (boxSet n 0 (1 / 32) (1 / 16))) := by
      change eLpNorm (alpha • fun x : E n => DN N (x 0)) p
        (volume.restrict (boxSet n 0 (1 / 32) (1 / 16))) = _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal alpha_pos.le]
    rw [h_mul, mul_assoc]
    gcongr
    refine DN_box_eLpNorm_restrict_lower n N hN hp
      ((DN_contDiff N).continuous.comp (PiLp.continuous_apply 2 _ 0))
      (fun x _ => by simp [Real.norm_eq_abs])
  have h_div_norm : eLpNorm (fun x => (fN n N (x + v) - fN n N x) / h) p
      (volume.restrict (boxSet n 0 (1 / 32) (1 / 16))) ≤ besovNorm0 (n + 1) p ⊤ (fN n N) := by
    have h_eq : (fun x : E n => (fN n N (x + v) - fN n N x) / h) =
        h⁻¹ • (fun x : E n => fN n N (x + v) - fN n N x) := by
      ext x; simp [smul_eq_mul, div_eq_inv_mul]
    calc eLpNorm (fun x => (fN n N (x + v) - fN n N x) / h) p
          (volume.restrict (boxSet n 0 (1 / 32) (1 / 16)))
        ≤ eLpNorm (fun x => (fN n N (x + v) - fN n N x) / h) p volume :=
          eLpNorm_restrict_le _ p volume _
      _ = ENNReal.ofReal (h⁻¹) * eLpNorm (fun x => fN n N (x + v) - fN n N x) p volume := by
          rw [h_eq, eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hh_pos.le)]
      _ = eLpNorm (fun x => fN n N (x + v) - fN n N x) p volume / ENNReal.ofReal h := by
          rw [ENNReal.ofReal_inv_of_pos hh_pos, mul_comm, div_eq_mul_inv]
      _ ≤ (⨆ (v' : E n) (_ : ‖v'‖ ≤ h), eLpNorm (fun x => fN n N (x + v') - fN n N x) p volume) /
            ENNReal.ofReal h := by
          gcongr
          exact le_biSup (fun v' => eLpNorm (fun x => fN n N (x + v') - fN n N x) p volume) hv_norm
      _ ≤ besovSemiNorm (fun h' => (⨆ (v' : E n) (_ : ‖v'‖ ≤ h'),
            eLpNorm (fun x => fN n N (x + v') - fN n N x) p volume) / ENNReal.ofReal h') ⊤ := by
          simp only [besovSemiNorm, ↓reduceIte]
          exact le_biSup (fun h' => (⨆ (v' : E n) (_ : ‖v'‖ ≤ h'),
            eLpNorm (fun x => fN n N (x + v') - fN n N x) p volume) / ENNReal.ofReal h') ⟨hh_pos, hh1⟩
      _ ≤ besovNorm0 (n + 1) p ⊤ (fN n N) := le_add_self
  calc ENNReal.ofReal alpha * (ENNReal.ofReal (1 / 8 : ℝ)) ^ n *
        ENNReal.ofReal ((1 / 64 : ℝ) * Real.sqrt (1 / 3 : ℝ) * Real.sqrt N)
      ≤ eLpNorm (fun x => alpha * DN N (x 0)) p (volume.restrict (boxSet n 0 (1 / 32) (1 / 16))) := h_dn_lb
    _ ≤ eLpNorm (fun x => (fN n N (x + v) - fN n N x) / h) p
          (volume.restrict (boxSet n 0 (1 / 32) (1 / 16))) +
        eLpNorm (fun _ : E n => (1 : ℝ)) p (volume.restrict (boxSet n 0 (1 / 32) (1 / 16))) := h_eLp_add
    _ ≤ besovNorm0 (n + 1) p ⊤ (fN n N) + 1 := add_le_add h_div_norm h_const_le

lemma besovNorm2_fN_top_lower (n N : ℕ) (hN : 1 ≤ N) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ENNReal.ofReal alpha * (ENNReal.ofReal (1 / 8 : ℝ)) ^ n *
      ENNReal.ofReal ((1 / 64 : ℝ) * Real.sqrt (1 / 3 : ℝ) * Real.sqrt N) ≤
      besovNorm2 (n + 1) p ⊤ (fN n N) := by
  let v : E n := (1 / 2 : ℝ) • e0 n
  have hv_norm : ‖v‖ ≤ 1 := by
    rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    norm_num
  have hF_cont : Continuous (fun x : E n => fderiv ℝ (fN n N) (x + v) - fderiv ℝ (fN n N) x) := by
    have hfd := (fN_contDiff n N).continuous_fderiv (by simp)
    exact (hfd.comp (continuous_id.add continuous_const)).sub hfd
  have h_on_box : ∀ x ∈ boxSet n 0 (1 / 32) (1 / 16),
      |alpha * DN N (x 0)| ≤ ‖fderiv ℝ (fN n N) (x + v) - fderiv ℝ (fN n N) x‖ := by
    intro x hx
    rw [boxSet_mem_iff] at hx
    have hx_ball : ∀ i, |x i| < 1 / 8 := fun i => Fin.cases (by
      rw [abs_lt]; exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩)
      (fun j => (abs_le.mpr (hx.2 j)).trans_lt (by norm_num)) i
    have h_f_x : fN n N =ᶠ[nhds x] fun y => SN N (y 0) := by
      filter_upwards [eta_eq_one_on_ball hx_ball] with y hy
      simp [fN, hy]
    have hxv_out : ∃ i, 1 / 4 < |(x + v) i| := by
      refine ⟨0, ?_⟩
      simp only [v, add_smul_e0_apply_zero]
      rw [abs_of_pos (by linarith [hx.1.1])]
      linarith [hx.1.1]
    have h_f_xv : fN n N =ᶠ[nhds (x + v)] fun _ => (0 : ℝ) := by
      filter_upwards [eta_eq_zero_on_out hxv_out] with y hy
      simp [fN, hy]
    have hfd_xv : fderiv ℝ (fN n N) (x + v) = 0 := by
      rw [h_f_xv.fderiv_eq]
      simp
    have hfd_x : fderiv ℝ (fN n N) x (e0 n) = alpha * DN N (x 0) := by
      rw [h_f_x.fderiv_eq]
      have hp0 : HasFDerivAt (fun y : E n => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) 0) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) 0).hasFDerivAt
      have h_comp : HasFDerivAt (SN N ∘ fun y : E n => y 0)
          ((alpha * DN N (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) 0) x :=
        (hasDerivAt_SN N (x 0)).comp_hasFDerivAt x hp0
      change (fderiv ℝ (SN N ∘ fun y : E n => y 0) x) (e0 n) = alpha * DN N (x 0)
      rw [h_comp.fderiv]
      simp [e0_apply_zero]
    calc |alpha * DN N (x 0)|
        = |(fderiv ℝ (fN n N) (x + v) - fderiv ℝ (fN n N) x) (e0 n)| := by
          simp [hfd_xv, hfd_x]
      _ ≤ ‖fderiv ℝ (fN n N) (x + v) - fderiv ℝ (fN n N) x‖ * ‖e0 n‖ := by
          rw [← Real.norm_eq_abs]
          exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fN n N) (x + v) - fderiv ℝ (fN n N) x‖ := by rw [norm_e0, mul_one]
  have hbox := box_eLpNorm_lower_bound hp (by norm_num : (0 : ℝ) ≤ 1 / 32)
    (by norm_num : (1 / 32 : ℝ) - 0 ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (by norm_num : 2 * (1 / 16 : ℝ) ≤ 1)
    (Continuous.mul continuous_const (DN_contDiff N).continuous) hF_cont h_on_box
  rw [show (2 : ℝ) * (1 / 16) = 1 / 8 by norm_num] at hbox
  have hint_alpha : alpha * ((1 / 64 : ℝ) * Real.sqrt (1 / 3 : ℝ) * Real.sqrt N) ≤
      ∫ t in (0 : ℝ)..(1 / 32 : ℝ), |alpha * DN N t| := by
    have h_eq : ∀ t : ℝ, |alpha * DN N t| = alpha * |DN N t| := fun t => by
      rw [abs_mul, abs_of_pos alpha_pos]
    simp_rw [h_eq, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_DN_abs_ge N hN) alpha_pos.le
  have h_eLp_lb : ENNReal.ofReal alpha * (ENNReal.ofReal (1 / 8 : ℝ)) ^ n *
      ENNReal.ofReal ((1 / 64 : ℝ) * Real.sqrt (1 / 3 : ℝ) * Real.sqrt N) ≤
      eLpNorm (fun x => fderiv ℝ (fN n N) (x + v) - fderiv ℝ (fN n N) x) p volume := by
    calc ENNReal.ofReal alpha * (ENNReal.ofReal (1 / 8 : ℝ)) ^ n *
          ENNReal.ofReal ((1 / 64 : ℝ) * Real.sqrt (1 / 3 : ℝ) * Real.sqrt N)
        = (ENNReal.ofReal (1 / 8 : ℝ)) ^ n *
            ENNReal.ofReal (alpha * ((1 / 64 : ℝ) * Real.sqrt (1 / 3 : ℝ) * Real.sqrt N)) := by
          rw [ENNReal.ofReal_mul alpha_pos.le]; ring
      _ ≤ (ENNReal.ofReal (1 / 8 : ℝ)) ^ n *
            ENNReal.ofReal (∫ t in (0 : ℝ)..(1 / 32 : ℝ), |alpha * DN N t|) := by
          gcongr
      _ ≤ eLpNorm (fun x => fderiv ℝ (fN n N) (x + v) - fderiv ℝ (fN n N) x) p volume := hbox
  calc ENNReal.ofReal alpha * (ENNReal.ofReal (1 / 8 : ℝ)) ^ n *
        ENNReal.ofReal ((1 / 64 : ℝ) * Real.sqrt (1 / 3 : ℝ) * Real.sqrt N)
      ≤ eLpNorm (fun x => fderiv ℝ (fN n N) (x + v) - fderiv ℝ (fN n N) x) p volume := h_eLp_lb
    _ ≤ ⨆ (v' : E n) (_ : ‖v'‖ ≤ (1 : ℝ)),
          eLpNorm (fun x => fderiv ℝ (fN n N) (x + v') - fderiv ℝ (fN n N) x) p volume :=
        le_biSup (fun v' => eLpNorm (fun x => fderiv ℝ (fN n N) (x + v') -
          fderiv ℝ (fN n N) x) p volume) hv_norm
    _ ≤ besovSemiNorm (fun h => ⨆ (v' : E n) (_ : ‖v'‖ ≤ h),
          eLpNorm (fun x => fderiv ℝ (fN n N) (x + v') - fderiv ℝ (fN n N) x) p volume) ⊤ := by
        simp only [besovSemiNorm, ↓reduceIte]
        exact le_biSup (fun h => ⨆ (v' : E n) (_ : ‖v'‖ ≤ h),
          eLpNorm (fun x => fderiv ℝ (fN n N) (x + v') - fderiv ℝ (fN n N) x) p volume)
          ⟨zero_lt_one, le_rfl⟩
    _ ≤ besovNorm2 (n + 1) p ⊤ (fN n N) := le_add_self

/-! ## Part B when q < ⊤ via gK -/

noncomputable def omega (k : ℕ) : ℝ := 32 * Real.pi * (k + 1 : ℝ)

lemma omega_pos (k : ℕ) : 0 < omega k := by unfold omega; positivity

lemma one_le_omega (k : ℕ) : 1 ≤ omega k := by
  unfold omega
  have h1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
  nlinarith [Real.two_le_pi]

noncomputable def gK (n k : ℕ) (x : E n) : ℝ :=
  eta n x * (Real.sin (omega k * x 0) / omega k)

lemma gK_contDiff (n k : ℕ) : ContDiff ℝ ∞ (gK n k) :=
  (eta_contDiff n).mul
    ((Real.contDiff_sin.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) 0).contDiff)).div_const _)

lemma gK_hasCompactSupport (n k : ℕ) : HasCompactSupport (gK n k) :=
  (eta_hasCompactSupport n).mul_right

lemma besovNorm_gK_fin_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (p q : ℝ≥0∞), 1 ≤ p → 1 ≤ q → q ≠ ⊤ →
      besovNorm (n + 1) p q (gK n k) ≤ ENNReal.ofReal C * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1) := by
  obtain ⟨M₁, M₂, hM₁_nonneg, hM₂_nonneg, hM₁, hlip⟩ := eta_deriv_bounds n
  let C_diff : ℝ := 4 + 2 * M₂ + 4 * M₁
  have hC_diff_nonneg : 0 ≤ C_diff := by positivity
  refine ⟨1 + C_diff * 2, by positivity, fun k p q hp hq hq_top => ?_⟩
  let m (h : ℝ) : ℝ := min (1 / (omega k * h)) (omega k * h)
  have hm_nonneg : ∀ h : ℝ, 0 < h → 0 ≤ m h := fun h hh =>
    le_min (div_nonneg zero_le_one (mul_nonneg (omega_pos k).le hh.le))
      (mul_nonneg (omega_pos k).le hh.le)
  have hle := besovNorm_fin_le_of_bounds hp hq hq_top (gK_contDiff n k).continuous
    (fun x hx => by simp [gK, eta_eq_zero hx])
    zero_le_one
    (fun x => by
      rw [gK, abs_mul, abs_div, abs_of_pos (omega_pos k)]
      have hsin : |Real.sin (omega k * x 0)| ≤ 1 := Real.abs_sin_le_one _
      have h1w : 1 / omega k ≤ 1 := div_le_one_of_le₀ (one_le_omega k) (omega_pos k).le
      calc |eta n x| * (|Real.sin (omega k * x 0)| / omega k)
          ≤ 1 * (1 / omega k) := mul_le_mul (eta_abs_le n x)
            (div_le_div_of_nonneg_right hsin (omega_pos k).le)
            (div_nonneg (abs_nonneg _) (omega_pos k).le) zero_le_one
        _ ≤ 1 := by linarith)
    (B₂ := fun h => C_diff * m h * h)
    (fun h hh => mul_nonneg (mul_nonneg hC_diff_nonneg (hm_nonneg h hh.1)) hh.1.le)
    (fun h hh v hv x => ?_)
  swap
  · have hv0 : |v 0| ≤ h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
    let S : ℝ → ℝ := fun t => Real.sin (omega k * t) / omega k
    have hS_abs : ∀ t, |S t| ≤ 1 / omega k := fun t => by
      rw [abs_div, abs_of_pos (omega_pos k)]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (omega_pos k).le
    have hS_diff1 : ∀ t u, |u| ≤ h → |S (t + u) - S t| ≤ min (2 / omega k) h := by
      intro t u hu
      refine le_min ?_ ?_
      · calc |S (t + u) - S t| ≤ |S (t + u)| + |S t| := abs_sub _ _
          _ ≤ 1 / omega k + 1 / omega k := add_le_add (hS_abs _) (hS_abs _)
          _ = 2 / omega k := by ring
      · rw [show S (t + u) - S t = (Real.sin (omega k * (t + u)) - Real.sin (omega k * t)) / omega k by
            dsimp [S]; ring, abs_div, abs_of_pos (omega_pos k)]
        calc |Real.sin (omega k * (t + u)) - Real.sin (omega k * t)| / omega k
            ≤ |omega k * (t + u) - omega k * t| / omega k :=
              div_le_div_of_nonneg_right (Real.abs_sin_sub_sin_le _ _) (omega_pos k).le
          _ = (omega k * |u|) / omega k := by
              rw [show omega k * (t + u) - omega k * t = omega k * u by ring, abs_mul,
                abs_of_pos (omega_pos k)]
          _ = |u| := by field_simp [(omega_pos k).ne']
          _ ≤ h := hu
    have hS_diff2 : |2 * S (x 0) - S (x 0 + v 0) - S (x 0 - v 0)| ≤ 4 * m h * h := by
      have htrig : 2 * S (x 0) - S (x 0 + v 0) - S (x 0 - v 0) =
          4 * Real.sin (omega k * v 0 / 2) ^ 2 * Real.sin (omega k * x 0) / omega k := by
        dsimp [S]
        have ha : omega k * (x 0 + v 0) = omega k * x 0 + omega k * v 0 := by ring
        have hb : omega k * (x 0 - v 0) = omega k * x 0 - omega k * v 0 := by ring
        rw [ha, hb, Real.sin_add, Real.sin_sub]
        have hc : 1 - Real.cos (omega k * v 0) = 2 * Real.sin (omega k * v 0 / 2) ^ 2 := by
          have hcos2 := Real.cos_two_mul (omega k * v 0 / 2)
          rw [show 2 * (omega k * v 0 / 2) = omega k * v 0 by ring] at hcos2
          have hsq := Real.sin_sq_add_cos_sq (omega k * v 0 / 2)
          linarith
        have hcos_eq : Real.cos (omega k * v 0) = 1 - 2 * Real.sin (omega k * v 0 / 2) ^ 2 := by
          linarith
        field_simp [(omega_pos k).ne']
        rw [hcos_eq]
        ring
      rw [htrig, abs_div, abs_of_pos (omega_pos k)]
      have h_le1 : |4 * Real.sin (omega k * v 0 / 2) ^ 2 * Real.sin (omega k * x 0)| / omega k ≤
          4 / omega k := by
        refine div_le_div_of_nonneg_right ?_ (omega_pos k).le
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (sq_nonneg _)]
        calc 4 * Real.sin (omega k * v 0 / 2) ^ 2 * |Real.sin (omega k * x 0)|
            ≤ 4 * 1 * 1 := by gcongr; exact Real.sin_sq_le_one _; exact Real.abs_sin_le_one _
          _ = 4 := by ring
      have h_le2 : |4 * Real.sin (omega k * v 0 / 2) ^ 2 * Real.sin (omega k * x 0)| / omega k ≤
          omega k * h ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (sq_nonneg _)]
        have hsin1 : |Real.sin (omega k * v 0 / 2)| ≤ omega k * h / 2 := by
          calc |Real.sin (omega k * v 0 / 2)| ≤ |omega k * v 0 / 2| := Real.abs_sin_le_abs
            _ = omega k * |v 0| / 2 := by
                rw [abs_div, abs_mul, abs_of_pos (omega_pos k), abs_two]
            _ ≤ omega k * h / 2 :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hv0 (omega_pos k).le) (by norm_num)
        have hsin2 : Real.sin (omega k * v 0 / 2) ^ 2 ≤ (omega k * h / 2) ^ 2 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (Real.sin (omega k * v 0 / 2))]
        calc (4 * Real.sin (omega k * v 0 / 2) ^ 2 * |Real.sin (omega k * x 0)|) / omega k
            ≤ (4 * (omega k * h / 2) ^ 2 * 1) / omega k :=
              div_le_div_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hsin2 (by norm_num))
                  (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity))
                (omega_pos k).le
          _ = omega k * h ^ 2 := by field_simp [(omega_pos k).ne']; ring
      have h_min : min (4 / omega k) (omega k * h ^ 2) ≤ 4 * m h * h := by
        rcases le_or_gt (1 / (omega k * h)) (omega k * h) with hm1 | hm2
        · rw [show m h = 1 / (omega k * h) from min_eq_left hm1]
          have : 4 * (1 / (omega k * h)) * h = 4 / omega k := by field_simp [hh.1.ne', (omega_pos k).ne']
          rw [this]
          exact min_le_left _ _
        · rw [show m h = omega k * h from min_eq_right hm2.le]
          calc min (4 / omega k) (omega k * h ^ 2) ≤ omega k * h ^ 2 := min_le_right _ _
            _ ≤ 4 * (omega k * h) * h := by nlinarith [mul_pos (omega_pos k) (sq_pos_of_pos hh.1)]
      exact (le_min h_le1 h_le2).trans h_min
    have hm_lower1 : h / omega k ≤ m h := by
      refine le_min ?_ ?_
      · rw [div_le_div_iff₀ (omega_pos k) (mul_pos (omega_pos k) hh.1)]
        have hsq1 : h ^ 2 ≤ 1 := by nlinarith [hh.1, hh.2]
        calc h * (omega k * h) = omega k * h ^ 2 := by ring
          _ ≤ omega k * 1 := mul_le_mul_of_nonneg_left hsq1 (omega_pos k).le
          _ = 1 * omega k := by ring
      · calc h / omega k ≤ h / 1 := div_le_div_of_nonneg_left hh.1.le zero_lt_one (one_le_omega k)
          _ = h := div_one h
          _ ≤ omega k * h := le_mul_of_one_le_left hh.1.le (one_le_omega k)
    have hm_lower2 : min (2 / omega k) h ≤ 2 * m h := by
      rcases le_or_gt (1 / (omega k * h)) (omega k * h) with hm1 | hm2
      · rw [show m h = 1 / (omega k * h) from min_eq_left hm1]
        calc min (2 / omega k) h ≤ 2 / omega k := min_le_left _ _
          _ ≤ 2 * (1 / (omega k * h)) := by
              rw [show 2 * (1 / (omega k * h)) = 2 / (omega k * h) by ring]
              exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (omega_pos k) hh.1)
                (mul_le_of_le_one_right (omega_pos k).le hh.2)
      · rw [show m h = omega k * h from min_eq_right hm2.le]
        calc min (2 / omega k) h ≤ h := min_le_right _ _
          _ ≤ 2 * (omega k * h) := by
              nlinarith [le_mul_of_one_le_left hh.1.le (one_le_omega k), hh.1]
    have hid := second_diff_prod_eq (eta n x) (S (x 0))
      (eta n (x + v)) (S (x 0 + v 0))
      (eta n (x - v)) (S (x 0 - v 0))
    have ht1 : |eta n x * (2 * S (x 0) - S (x 0 + v 0) - S (x 0 - v 0))| ≤ 4 * m h * h := by
      rw [abs_mul]
      calc |eta n x| * |2 * S (x 0) - S (x 0 + v 0) - S (x 0 - v 0)|
          ≤ 1 * (4 * m h * h) := mul_le_mul (eta_abs_le n x) hS_diff2 (abs_nonneg _) zero_le_one
        _ = 4 * m h * h := one_mul _
    have ht2 : |(2 * eta n x - eta n (x + v) - eta n (x - v)) * S (x 0)| ≤ 2 * M₂ * m h * h := by
      rw [abs_mul]
      have h2eta := second_diff_le_of_fderiv_lip (eta_contDiff n) hM₂_nonneg hlip x v
      have hvh : ‖v‖ ^ 2 ≤ h ^ 2 := by nlinarith [norm_nonneg v, hv]
      calc |2 * eta n x - eta n (x + v) - eta n (x - v)| * |S (x 0)|
          ≤ (2 * M₂ * h ^ 2) * (1 / omega k) := mul_le_mul (h2eta.trans (by gcongr)) (hS_abs _)
            (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hM₂_nonneg) (sq_nonneg h))
        _ = 2 * M₂ * (h / omega k) * h := by ring
        _ ≤ 2 * M₂ * m h * h := by
            have hh0 : 0 ≤ h := hh.1.le
            gcongr
    have ht3 : |(eta n (x + v) - eta n x) * (S (x 0 + v 0) - S (x 0))| ≤ 2 * M₁ * m h * h := by
      rw [abs_mul]
      have h_eta : |eta n (x + v) - eta n x| ≤ M₁ * h := by
        calc |eta n (x + v) - eta n x| ≤ M₁ * ‖(x + v) - x‖ := abs_eta_sub_le hM₁ (x + v) x
          _ = M₁ * ‖v‖ := by simp
          _ ≤ M₁ * h := by gcongr
      calc |eta n (x + v) - eta n x| * |S (x 0 + v 0) - S (x 0)|
          ≤ (M₁ * h) * min (2 / omega k) h := mul_le_mul h_eta (hS_diff1 _ _ hv0) (abs_nonneg _)
            (mul_nonneg hM₁_nonneg hh.1.le)
        _ ≤ (M₁ * h) * (2 * m h) := mul_le_mul_of_nonneg_left hm_lower2 (mul_nonneg hM₁_nonneg hh.1.le)
        _ = 2 * M₁ * m h * h := by ring
    have ht4 : |(eta n (x - v) - eta n x) * (S (x 0 - v 0) - S (x 0))| ≤ 2 * M₁ * m h * h := by
      rw [abs_mul]
      have h_eta : |eta n (x - v) - eta n x| ≤ M₁ * h := by
        calc |eta n (x - v) - eta n x| ≤ M₁ * ‖(x - v) - x‖ := abs_eta_sub_le hM₁ (x - v) x
          _ = M₁ * ‖-v‖ := by simp
          _ = M₁ * ‖v‖ := by rw [norm_neg]
          _ ≤ M₁ * h := by gcongr
      calc |eta n (x - v) - eta n x| * |S (x 0 - v 0) - S (x 0)|
          ≤ (M₁ * h) * min (2 / omega k) h := mul_le_mul h_eta (hS_diff1 _ (-v 0) (by simpa using hv0))
            (abs_nonneg _) (mul_nonneg hM₁_nonneg hh.1.le)
        _ ≤ (M₁ * h) * (2 * m h) := mul_le_mul_of_nonneg_left hm_lower2 (mul_nonneg hM₁_nonneg hh.1.le)
        _ = 2 * M₁ * m h * h := by ring
    calc |2 * gK n k x - gK n k (x + v) - gK n k (x - v)|
        = |2 * (eta n x * S (x 0)) - eta n (x + v) * S (x 0 + v 0) -
            eta n (x - v) * S (x 0 - v 0)| := rfl
      _ = |eta n x * (2 * S (x 0) - S (x 0 + v 0) - S (x 0 - v 0)) +
            (2 * eta n x - eta n (x + v) - eta n (x - v)) * S (x 0) -
            (eta n (x + v) - eta n x) * (S (x 0 + v 0) - S (x 0)) -
            (eta n (x - v) - eta n x) * (S (x 0 - v 0) - S (x 0))| := by
          rw [hid]
      _ ≤ |eta n x * (2 * S (x 0) - S (x 0 + v 0) - S (x 0 - v 0))| +
            |(2 * eta n x - eta n (x + v) - eta n (x - v)) * S (x 0)| +
            |(eta n (x + v) - eta n x) * (S (x 0 + v 0) - S (x 0))| +
            |(eta n (x - v) - eta n x) * (S (x 0 - v 0) - S (x 0))| := by
          have := abs_sub (eta n x * (2 * S (x 0) - S (x 0 + v 0) - S (x 0 - v 0)) +
            (2 * eta n x - eta n (x + v) - eta n (x - v)) * S (x 0) -
            (eta n (x + v) - eta n x) * (S (x 0 + v 0) - S (x 0)))
            ((eta n (x - v) - eta n x) * (S (x 0 - v 0) - S (x 0)))
          have := abs_sub (eta n x * (2 * S (x 0) - S (x 0 + v 0) - S (x 0 - v 0)) +
            (2 * eta n x - eta n (x + v) - eta n (x - v)) * S (x 0))
            ((eta n (x + v) - eta n x) * (S (x 0 + v 0) - S (x 0)))
          have := abs_add_le (eta n x * (2 * S (x 0) - S (x 0 + v 0) - S (x 0 - v 0)))
            ((2 * eta n x - eta n (x + v) - eta n (x - v)) * S (x 0))
          linarith
      _ ≤ 4 * m h * h + 2 * M₂ * m h * h + 2 * M₁ * m h * h + 2 * M₁ * m h * h := by linarith
      _ = C_diff * m h * h := by dsimp [C_diff]; ring
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_top
  have hq_ge1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq
  have h_m_int : ∫⁻ h in Set.Ioc (0 : ℝ) 1,
      (ENNReal.ofReal (m h)) ^ q.toReal / ENNReal.ofReal h ≤ 2 := by
    have hsplit : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 (1 / omega k) ∪ Set.Ioc (1 / omega k) 1 := by
      have hw1 : 1 / omega k ≤ 1 := div_le_one_of_le₀ (one_le_omega k) (omega_pos k).le
      exact (Set.Ioc_union_Ioc_eq_Ioc (one_div_pos.mpr (omega_pos k)).le hw1).symm
    rw [hsplit]
    refine (lintegral_union_le _ _ _).trans ?_
    have h_left : ∫⁻ h in Set.Ioc 0 (1 / omega k),
        (ENNReal.ofReal (m h)) ^ q.toReal / ENNReal.ofReal h ≤ 1 := by
      have h_mono : ∫⁻ h in Set.Ioc 0 (1 / omega k),
          (ENNReal.ofReal (m h)) ^ q.toReal / ENNReal.ofReal h ≤
          ∫⁻ _h in Set.Ioc 0 (1 / omega k), ENNReal.ofReal (omega k) := by
        refine setLIntegral_mono' measurableSet_Ioc fun h hh => ?_
        have hmh1 : m h ≤ omega k * h := min_le_right _ _
        have hwh1 : omega k * h ≤ 1 := by
          have := hh.2
          rwa [le_div_iff₀' (omega_pos k)] at this
        have hm0 : 0 ≤ m h := hm_nonneg h hh.1
        rw [ENNReal.ofReal_rpow_of_nonneg hm0 hq_pos.le, ← ENNReal.ofReal_div_of_pos hh.1]
        refine ENNReal.ofReal_le_ofReal ?_
        have h_pow_le : (m h) ^ q.toReal ≤ m h := by
          have h1 : m h ≤ 1 := hmh1.trans hwh1
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hm0 h1 zero_le_one hq_ge1
        calc (m h) ^ q.toReal / h ≤ (omega k * h) / h :=
              div_le_div_of_nonneg_right (h_pow_le.trans hmh1) hh.1.le
          _ = omega k := by field_simp [hh.1.ne']
      calc ∫⁻ h in Set.Ioc 0 (1 / omega k), _
          ≤ ∫⁻ _h in Set.Ioc 0 (1 / omega k), ENNReal.ofReal (omega k) := h_mono
        _ = ENNReal.ofReal (omega k) * ENNReal.ofReal (1 / omega k) := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
        _ = 1 := by
            rw [← ENNReal.ofReal_mul (omega_pos k).le, mul_one_div_cancel (omega_pos k).ne',
              ENNReal.ofReal_one]
    have h_right : ∫⁻ h in Set.Ioc (1 / omega k) 1,
        (ENNReal.ofReal (m h)) ^ q.toReal / ENNReal.ofReal h ≤ 1 := by
      have hw1 : 1 / omega k ≤ 1 := div_le_one_of_le₀ (one_le_omega k) (omega_pos k).le
      have hw0 : 0 < 1 / omega k := one_div_pos.mpr (omega_pos k)
      have h_mono : ∫⁻ h in Set.Ioc (1 / omega k) 1,
          (ENNReal.ofReal (m h)) ^ q.toReal / ENNReal.ofReal h ≤
          ∫⁻ h in Set.Ioc (1 / omega k) 1, ENNReal.ofReal ((omega k)⁻¹ * h ^ (-2 : ℤ)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun h hh => ?_
        have hh0 : 0 < h := hw0.trans hh.1
        have hmh1 : m h ≤ 1 / (omega k * h) := min_le_left _ _
        have hwh1 : 1 / (omega k * h) ≤ 1 := by
          rw [div_le_one (mul_pos (omega_pos k) hh0)]
          have := hh.1.le
          rwa [div_le_iff₀' (omega_pos k)] at this
        have hm0 : 0 ≤ m h := hm_nonneg h hh0
        rw [ENNReal.ofReal_rpow_of_nonneg hm0 hq_pos.le, ← ENNReal.ofReal_div_of_pos hh0]
        refine ENNReal.ofReal_le_ofReal ?_
        have h_pow_le : (m h) ^ q.toReal ≤ m h := by
          have h1 : m h ≤ 1 := hmh1.trans hwh1
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hm0 h1 zero_le_one hq_ge1
        calc (m h) ^ q.toReal / h ≤ (1 / (omega k * h)) / h :=
              div_le_div_of_nonneg_right (h_pow_le.trans hmh1) hh0.le
          _ = (omega k)⁻¹ * h ^ (-2 : ℤ) := by
              rw [show (-2 : ℤ) = -(2 : ℕ) by norm_num, zpow_neg, zpow_natCast]
              field_simp [(omega_pos k).ne', hh0.ne']
      have hint_real : IntervalIntegrable (fun h : ℝ => (omega k)⁻¹ * h ^ (-2 : ℤ)) volume (1 / omega k) 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hw1]
        refine ContinuousOn.mul continuousOn_const (continuousOn_id.zpow₀ _ fun h hh => Or.inl ?_)
        exact ne_of_gt (lt_of_lt_of_le hw0 hh.1)
      have h_int_val : ∫ h in (1 / omega k)..1, (omega k)⁻¹ * h ^ (-2 : ℤ) ≤ 1 := by
        rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, fun hmem => by
          rw [Set.uIcc_of_le hw1] at hmem
          linarith [hmem.1]⟩)]
        norm_num [zpow_neg_one]
        have hval : (omega k)⁻¹ * ((1 - omega k) / -1) = 1 - (omega k)⁻¹ := by
          field_simp [(omega_pos k).ne']
          ring
        rw [hval]
        linarith [inv_nonneg.mpr (omega_pos k).le]
      calc ∫⁻ h in Set.Ioc (1 / omega k) 1, _
          ≤ ∫⁻ h in Set.Ioc (1 / omega k) 1, ENNReal.ofReal ((omega k)⁻¹ * h ^ (-2 : ℤ)) := h_mono
        _ = ENNReal.ofReal (∫ h in (1 / omega k)..1, (omega k)⁻¹ * h ^ (-2 : ℤ)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hint_real.1
                (ae_restrict_mem measurableSet_Ioc |>.mono fun h hh => by
                  have hh0 : 0 < h := hw0.trans hh.1
                  exact mul_nonneg (inv_nonneg.mpr (omega_pos k).le) (zpow_nonneg hh0.le _)),
              ← intervalIntegral.integral_of_le hw1]
        _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal h_int_val
        _ = 1 := ENNReal.ofReal_one
    calc (∫⁻ h in Set.Ioc 0 (1 / omega k),
            (ENNReal.ofReal (m h)) ^ q.toReal / ENNReal.ofReal h) +
          (∫⁻ h in Set.Ioc (1 / omega k) 1,
            (ENNReal.ofReal (m h)) ^ q.toReal / ENNReal.ofReal h)
        ≤ 1 + 1 := add_le_add h_left h_right
      _ = 2 := by norm_num
  have h_final_int : (∫⁻ h in Set.Ioc (0 : ℝ) 1,
      (ENNReal.ofReal (C_diff * m h * h / h)) ^ q.toReal / ENNReal.ofReal h) ^ (1 / q.toReal) ≤
      ENNReal.ofReal (C_diff * 2) := by
    have h_rew : ∫⁻ h in Set.Ioc (0 : ℝ) 1,
        (ENNReal.ofReal (C_diff * m h * h / h)) ^ q.toReal / ENNReal.ofReal h ≤
        (ENNReal.ofReal C_diff) ^ q.toReal * 2 := by
      calc ∫⁻ h in Set.Ioc (0 : ℝ) 1,
            (ENNReal.ofReal (C_diff * m h * h / h)) ^ q.toReal / ENNReal.ofReal h
          = ∫⁻ h in Set.Ioc (0 : ℝ) 1,
              (ENNReal.ofReal C_diff) ^ q.toReal *
                ((ENNReal.ofReal (m h)) ^ q.toReal / ENNReal.ofReal h) := by
            refine setLIntegral_congr_fun measurableSet_Ioc fun h hh => ?_
            rw [show C_diff * m h * h / h = C_diff * m h by field_simp [hh.1.ne'],
              ENNReal.ofReal_mul hC_diff_nonneg,
              ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, mul_div_assoc]
        _ = (ENNReal.ofReal C_diff) ^ q.toReal *
              ∫⁻ h in Set.Ioc (0 : ℝ) 1, (ENNReal.ofReal (m h)) ^ q.toReal / ENNReal.ofReal h :=
            lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top).ne
        _ ≤ (ENNReal.ofReal C_diff) ^ q.toReal * 2 := by gcongr
    have h2_le : (2 : ℝ≥0∞) ^ (1 / q.toReal) ≤ 2 := by
      have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
      have hexp : 1 / q.toReal ≤ 1 := div_le_one_of_le₀ hq_ge1 (by linarith)
      simpa using ENNReal.rpow_le_rpow_of_exponent_le h12 hexp
    calc (∫⁻ h in Set.Ioc (0 : ℝ) 1, _) ^ (1 / q.toReal)
        ≤ ((ENNReal.ofReal C_diff) ^ q.toReal * 2) ^ (1 / q.toReal) := by gcongr
      _ = ENNReal.ofReal C_diff * (2 : ℝ≥0∞) ^ (1 / q.toReal) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
      _ ≤ ENNReal.ofReal C_diff * 2 := by gcongr
      _ = ENNReal.ofReal (C_diff * 2) := by
          rw [ENNReal.ofReal_mul hC_diff_nonneg, ENNReal.ofReal_ofNat]
  calc besovNorm (n + 1) p q (gK n k)
      ≤ (ENNReal.ofReal 1 + (∫⁻ h in Set.Ioc (0 : ℝ) 1,
          (ENNReal.ofReal (C_diff * m h * h / h)) ^ q.toReal / ENNReal.ofReal h) ^ (1 / q.toReal)) *
          (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1) := hle
    _ ≤ (ENNReal.ofReal 1 + ENNReal.ofReal (C_diff * 2)) *
          (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1) := by gcongr
    _ = ENNReal.ofReal (1 + C_diff * 2) * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1) := by
        rw [← ENNReal.ofReal_add zero_le_one (by positivity)]

lemma besovNorm2_gK_fin_lower (n k : ℕ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hq_top : q ≠ ⊤) :
    ((ENNReal.ofReal (1 / 8 : ℝ)) ^ n * ENNReal.ofReal (1 / 16 : ℝ)) *
      (ENNReal.ofReal (Real.log (32 * (k + 1 : ℝ)))) ^ (1 / q.toReal) ≤
      besovNorm2 (n + 1) p q (gK n k) := by
  let v : E n := (1 / (32 * (k + 1 : ℝ))) • e0 n
  have hv_pos : 0 < 1 / (32 * (k + 1 : ℝ)) := by positivity
  have hv_le_32 : 1 / (32 * (k + 1 : ℝ)) ≤ 1 / 32 := by
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    linarith
  have hv_norm : ‖v‖ = 1 / (32 * (k + 1 : ℝ)) := by
    rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_pos hv_pos]
  have hF_cont : Continuous (fun x : E n => fderiv ℝ (gK n k) (x + v) - fderiv ℝ (gK n k) x) := by
    have hfd := (gK_contDiff n k).continuous_fderiv (by simp)
    exact (hfd.comp (continuous_id.add continuous_const)).sub hfd
  have h_on_box : ∀ x ∈ boxSet n 0 (1 / 16) (1 / 16),
      |2 * Real.cos (omega k * x 0)| ≤ ‖fderiv ℝ (gK n k) (x + v) - fderiv ℝ (gK n k) x‖ := by
    intro x hx
    rw [boxSet_mem_iff] at hx
    have hx_ball : ∀ i, |x i| < 1 / 8 := fun i => Fin.cases (by
      rw [abs_lt]; exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩)
      (fun j => (abs_le.mpr (hx.2 j)).trans_lt (by norm_num)) i
    have hxv_ball : ∀ i, |(x + v) i| < 1 / 8 := fun i => Fin.cases (by
      rw [add_smul_e0_apply_zero, abs_lt]
      exact ⟨by linarith [hx.1.1, hv_pos], by linarith [hx.1.2, hv_le_32]⟩)
      (fun j => by
        rw [add_smul_e0_apply_succ]
        exact (abs_le.mpr (hx.2 j)).trans_lt (by norm_num)) i
    have h_g_at : ∀ y : E n, (∀ i, |y i| < 1 / 8) →
        fderiv ℝ (gK n k) y (e0 n) = Real.cos (omega k * y 0) := by
      intro y hy
      have heq : gK n k =ᶠ[nhds y] fun z => Real.sin (omega k * z 0) / omega k := by
        filter_upwards [eta_eq_one_on_ball hy] with z hz
        simp [gK, hz]
      rw [heq.fderiv_eq]
      have hderiv1 : HasDerivAt (fun t : ℝ => Real.sin (omega k * t) / omega k)
          (Real.cos (omega k * y 0)) (y 0) := by
        have hm : HasDerivAt (fun t : ℝ => omega k * t) (omega k) (y 0) := by
          simpa using (hasDerivAt_id (y 0)).const_mul (omega k)
        have hs := ((Real.hasDerivAt_sin (omega k * y 0)).comp (y 0) hm).div_const (omega k)
        rw [mul_div_cancel_right₀ _ (omega_pos k).ne'] at hs
        exact hs
      have hp0 : HasFDerivAt (fun z : E n => z 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) 0) y :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) 0).hasFDerivAt
      have hcomp := hderiv1.comp_hasFDerivAt y hp0
      change (fderiv ℝ ((fun t : ℝ => Real.sin (omega k * t) / omega k) ∘ fun z : E n => z 0) y) (e0 n) = _
      rw [hcomp.fderiv]
      simp [e0_apply_zero]
    have hcos_shift : Real.cos (omega k * (x + v) 0) = -Real.cos (omega k * x 0) := by
      rw [add_smul_e0_apply_zero, mul_add]
      have hpi : omega k * (1 / (32 * (k + 1 : ℝ))) = Real.pi := by
        dsimp [omega]
        have hk0 : (k + 1 : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hpi, Real.cos_add_pi]
    calc |2 * Real.cos (omega k * x 0)|
        = |Real.cos (omega k * (x + v) 0) - Real.cos (omega k * x 0)| := by
          rw [hcos_shift, show -Real.cos (omega k * x 0) - Real.cos (omega k * x 0) =
            -(2 * Real.cos (omega k * x 0)) by ring, abs_neg]
      _ = |(fderiv ℝ (gK n k) (x + v) - fderiv ℝ (gK n k) x) (e0 n)| := by
          simp [h_g_at (x + v) hxv_ball, h_g_at x hx_ball]
      _ ≤ ‖fderiv ℝ (gK n k) (x + v) - fderiv ℝ (gK n k) x‖ * ‖e0 n‖ := by
          rw [← Real.norm_eq_abs]
          exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (gK n k) (x + v) - fderiv ℝ (gK n k) x‖ := by rw [norm_e0, mul_one]
  have hint_cos : 1 / 16 ≤ ∫ t in (0 : ℝ)..(1 / 16 : ℝ), |2 * Real.cos (omega k * t)| := by
    have h_pw : ∀ t : ℝ, 2 * Real.cos (omega k * t) ^ 2 ≤ |2 * Real.cos (omega k * t)| := by
      intro t
      rw [abs_mul, abs_of_pos (by norm_num)]
      have hc : Real.cos (omega k * t) ^ 2 ≤ |Real.cos (omega k * t)| := by
        rw [← sq_abs, sq]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
      linarith
    have hint_le : (∫ t in (0 : ℝ)..(1 / 16 : ℝ), 2 * Real.cos (omega k * t) ^ 2) ≤
        ∫ t in (0 : ℝ)..(1 / 16 : ℝ), |2 * Real.cos (omega k * t)| :=
      intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 16)
        (Continuous.intervalIntegrable (μ := volume) (by continuity) 0 (1 / 16))
        (Continuous.intervalIntegrable (μ := volume) (by continuity) 0 (1 / 16))
        (fun t _ => h_pw t)
    have hcos_sq_val : ∫ t in (0 : ℝ)..(1 / 16 : ℝ), 2 * Real.cos (omega k * t) ^ 2 = 1 / 16 := by
      have h_id : ∀ t : ℝ, 2 * Real.cos (omega k * t) ^ 2 = 1 + Real.cos (2 * omega k * t) := fun t => by
        have hcos := Real.cos_two_mul (omega k * t)
        rw [show 2 * (omega k * t) = 2 * omega k * t by ring] at hcos
        linarith
      simp_rw [h_id]
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
          (Continuous.intervalIntegrable (by continuity) _ _),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      have h2w : 2 * omega k ≠ 0 := (mul_pos (by norm_num) (omega_pos k)).ne'
      rw [intervalIntegral.integral_comp_mul_left (fun u => Real.cos u) h2w, integral_cos]
      have hsin : Real.sin (2 * omega k * (1 / 16 : ℝ)) = 0 := by
        have : 2 * omega k * (1 / 16 : ℝ) = ((4 * (k + 1) : ℕ) : ℝ) * Real.pi := by
          dsimp [omega]; push_cast; ring
        rw [this, Real.sin_nat_mul_pi]
      rw [hsin]
      simp
    linarith
  have h_eLp_lb : (ENNReal.ofReal (1 / 8 : ℝ)) ^ n * ENNReal.ofReal (1 / 16 : ℝ) ≤
      eLpNorm (fun x => fderiv ℝ (gK n k) (x + v) - fderiv ℝ (gK n k) x) p volume := by
    have hbox := box_eLpNorm_lower_bound hp (by norm_num : (0 : ℝ) ≤ 1 / 16)
      (by norm_num : (1 / 16 : ℝ) - 0 ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 16)
      (by norm_num : 2 * (1 / 16 : ℝ) ≤ 1)
      (show Continuous (fun t : ℝ => 2 * Real.cos (omega k * t)) by continuity)
      hF_cont h_on_box
    rw [show (2 : ℝ) * (1 / 16) = 1 / 8 by norm_num] at hbox
    refine le_trans ?_ hbox
    gcongr
  set c₀ : ℝ≥0∞ := (ENNReal.ofReal (1 / 8 : ℝ)) ^ n * ENNReal.ofReal (1 / 16 : ℝ)
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_top
  have h_semi_lb : c₀ * (ENNReal.ofReal (Real.log (32 * (k + 1 : ℝ)))) ^ (1 / q.toReal) ≤
      besovSemiNorm
        (fun h => ⨆ (v' : E n) (_ : ‖v'‖ ≤ h),
          eLpNorm (fun x => fderiv ℝ (gK n k) (x + v') - fderiv ℝ (gK n k) x) p volume) q := by
    simp only [besovSemiNorm, hq_top, ↓reduceIte]
    have h_sub : c₀ ^ q.toReal * ENNReal.ofReal (Real.log (32 * (k + 1 : ℝ))) ≤
        ∫⁻ h in Set.Ioc (0 : ℝ) 1,
          (⨆ (v' : E n) (_ : ‖v'‖ ≤ h),
            eLpNorm (fun x => fderiv ℝ (gK n k) (x + v') - fderiv ℝ (gK n k) x) p volume) ^ q.toReal /
            ENNReal.ofReal h := by
      have hw_lt : 1 / (32 * (k + 1 : ℝ)) < 1 := by
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
        rw [div_lt_one (by positivity)]
        linarith
      calc c₀ ^ q.toReal * ENNReal.ofReal (Real.log (32 * (k + 1 : ℝ)))
          = ∫⁻ h in Set.Ioc (1 / (32 * (k + 1 : ℝ))) 1,
              c₀ ^ q.toReal * (ENNReal.ofReal h)⁻¹ := by
            have hc0_ne_top : c₀ ≠ ⊤ :=
              ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
            rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq_pos.le hc0_ne_top).ne]
            congr 1
            have h_eq : ∀ h ∈ Set.Ioc (1 / (32 * (k + 1 : ℝ))) 1,
                (ENNReal.ofReal h)⁻¹ = ENNReal.ofReal (h⁻¹) := fun h hh =>
              (ENNReal.ofReal_inv_of_pos (hv_pos.trans hh.1)).symm
            rw [setLIntegral_congr_fun measurableSet_Ioc h_eq]
            have hint_real : IntervalIntegrable (fun h : ℝ => h⁻¹) volume (1 / (32 * (k + 1 : ℝ))) 1 :=
              intervalIntegrable_inv_iff.mpr (Or.inr fun h0 => by
                rw [Set.uIcc_of_le hw_lt.le] at h0; linarith [h0.1])
            rw [← ofReal_integral_eq_lintegral_ofReal hint_real.1
                (ae_restrict_mem measurableSet_Ioc |>.mono fun h hh =>
                  inv_nonneg.mpr (hv_pos.trans hh.1).le),
              ← intervalIntegral.integral_of_le hw_lt.le,
              integral_inv_of_pos hv_pos zero_lt_one,
              one_div_one_div]
        _ ≤ ∫⁻ h in Set.Ioc (1 / (32 * (k + 1 : ℝ))) 1,
              (⨆ (v' : E n) (_ : ‖v'‖ ≤ h),
                eLpNorm (fun x => fderiv ℝ (gK n k) (x + v') - fderiv ℝ (gK n k) x) p volume) ^ q.toReal /
                ENNReal.ofReal h := by
            refine setLIntegral_mono' measurableSet_Ioc fun h hh => ?_
            rw [div_eq_mul_inv]
            gcongr
            refine le_trans h_eLp_lb ?_
            exact le_iSup_of_le v (le_iSup_of_le (by rw [hv_norm]; exact hh.1.le) le_rfl)
        _ ≤ ∫⁻ h in Set.Ioc (0 : ℝ) 1,
              (⨆ (v' : E n) (_ : ‖v'‖ ≤ h),
                eLpNorm (fun x => fderiv ℝ (gK n k) (x + v') - fderiv ℝ (gK n k) x) p volume) ^ q.toReal /
                ENNReal.ofReal h :=
            lintegral_mono_set (Set.Ioc_subset_Ioc_left hv_pos.le)
    calc c₀ * (ENNReal.ofReal (Real.log (32 * (k + 1 : ℝ)))) ^ (1 / q.toReal)
        = (c₀ ^ q.toReal * ENNReal.ofReal (Real.log (32 * (k + 1 : ℝ)))) ^ (1 / q.toReal) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
      _ ≤ (∫⁻ h in Set.Ioc (0 : ℝ) 1, _) ^ (1 / q.toReal) := by gcongr
  exact h_semi_lb.trans le_add_self

end OMA.P_mo_421572

theorem OMA.solution : type_of% @OMA.S_mo_421572.main := by
  intro d hd p q hp hq
  rcases d with _ | n
  · omega
  constructor
  · rintro ⟨C, hC⟩
    by_cases hq_top : q = ⊤
    · subst hq_top
      obtain ⟨C_top, hC_top0, hC_top⟩ := OMA.P_mo_421572.besovNorm_fN_top_le n
      let A : ℝ := OMA.P_mo_421572.alpha * (1 / 8 : ℝ) ^ n * (1 / 64 : ℝ) * Real.sqrt (1 / 3 : ℝ)
      have hA_pos : 0 < A := by
        dsimp [A]
        have := OMA.P_mo_421572.alpha_pos
        positivity
      let B : ℝ := (C : ℝ) * (C_top * (5 / 2 : ℝ) ^ (n + 1)) + 1
      have hB0 : 0 ≤ B := add_nonneg (mul_nonneg (NNReal.coe_nonneg C) (mul_nonneg hC_top0 (by positivity))) zero_le_one
      let M : ℝ := max 1 ((B + 1) / A)
      let N : ℕ := Nat.ceil (M ^ 2)
      have hN1 : 1 ≤ N := by
        have : (1 : ℝ) ≤ M ^ 2 := by
          have : 1 ≤ M := le_max_left _ _
          nlinarith
        exact_mod_cast this.trans (Nat.le_ceil _)
      have hsqrtN : M ≤ Real.sqrt N := by
        have hM0 : 0 ≤ M := (le_max_left _ _).trans' zero_le_one
        rw [← Real.sqrt_sq hM0]
        exact Real.sqrt_le_sqrt (Nat.le_ceil _)
      have hB_lt : B < A * Real.sqrt N := by
        have hM_ge : (B + 1) / A ≤ M := le_max_right _ _
        have : B + 1 ≤ M * A := (div_le_iff₀ hA_pos).mp hM_ge
        nlinarith
      have h_ub := hC (OMA.P_mo_421572.fN n N) (OMA.P_mo_421572.fN_contDiff n N)
        (OMA.P_mo_421572.fN_hasCompactSupport n N)
      have h_lb := OMA.P_mo_421572.besovNorm0_fN_top_lower n N hN1 hp
      have h_top_ub := hC_top N p hp
      have h_lhs : ENNReal.ofReal (A * Real.sqrt N) =
          ENNReal.ofReal OMA.P_mo_421572.alpha * (ENNReal.ofReal (1 / 8 : ℝ)) ^ n *
            ENNReal.ofReal ((1 / 64 : ℝ) * Real.sqrt (1 / 3 : ℝ) * Real.sqrt N) := by
        dsimp [A]
        rw [← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_mul OMA.P_mo_421572.alpha_pos.le,
          ← ENNReal.ofReal_mul (mul_nonneg OMA.P_mo_421572.alpha_pos.le (by positivity))]
        congr 1; ring
      have h_rhs : (C : ℝ≥0∞) * (ENNReal.ofReal C_top * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1)) + 1 =
          ENNReal.ofReal B := by
        dsimp [B]
        rw [← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_mul hC_top0,
          ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg C),
          ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg C) (mul_nonneg hC_top0 (by positivity))) zero_le_one]
      have h_contr : ENNReal.ofReal (A * Real.sqrt N) ≤ ENNReal.ofReal B := by
        calc ENNReal.ofReal (A * Real.sqrt N)
            = ENNReal.ofReal OMA.P_mo_421572.alpha * (ENNReal.ofReal (1 / 8 : ℝ)) ^ n *
                ENNReal.ofReal ((1 / 64 : ℝ) * Real.sqrt (1 / 3 : ℝ) * Real.sqrt N) := h_lhs
          _ ≤ besovNorm0 (n + 1) p ⊤ (OMA.P_mo_421572.fN n N) + 1 := h_lb
          _ ≤ (C : ℝ≥0∞) * besovNorm (n + 1) p ⊤ (OMA.P_mo_421572.fN n N) + 1 := by gcongr
          _ ≤ (C : ℝ≥0∞) * (ENNReal.ofReal C_top * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1)) + 1 := by
              gcongr
          _ = ENNReal.ofReal B := h_rhs
      have h_real_le := (ENNReal.ofReal_le_ofReal_iff hB0).mp h_contr
      linarith
    · have hle := hC (OMA.P_mo_421572.eta n) (OMA.P_mo_421572.eta_contDiff n)
        (OMA.P_mo_421572.eta_hasCompactSupport n)
      rw [OMA.P_mo_421572.besovNorm0_eta_eq_top hp hq hq_top] at hle
      have hlt : (C : ℝ≥0∞) * besovNorm (n + 1) p q (OMA.P_mo_421572.eta n) < ⊤ :=
        ENNReal.mul_lt_top ENNReal.coe_lt_top (OMA.P_mo_421572.besovNorm_eta_lt_top hp hq hq_top)
      exact absurd hle (not_le_of_gt hlt)
  · rintro ⟨C, hC⟩
    by_cases hq_top : q = ⊤
    · subst hq_top
      obtain ⟨C_top, hC_top0, hC_top⟩ := OMA.P_mo_421572.besovNorm_fN_top_le n
      let A : ℝ := OMA.P_mo_421572.alpha * (1 / 8 : ℝ) ^ n * (1 / 64 : ℝ) * Real.sqrt (1 / 3 : ℝ)
      have hA_pos : 0 < A := by
        dsimp [A]
        have := OMA.P_mo_421572.alpha_pos
        positivity
      let B : ℝ := (C : ℝ) * (C_top * (5 / 2 : ℝ) ^ (n + 1))
      have hB0 : 0 ≤ B := mul_nonneg (NNReal.coe_nonneg C) (mul_nonneg hC_top0 (by positivity))
      let M : ℝ := max 1 ((B + 1) / A)
      let N : ℕ := Nat.ceil (M ^ 2)
      have hN1 : 1 ≤ N := by
        have : (1 : ℝ) ≤ M ^ 2 := by
          have : 1 ≤ M := le_max_left _ _
          nlinarith
        exact_mod_cast this.trans (Nat.le_ceil _)
      have hsqrtN : M ≤ Real.sqrt N := by
        have hM0 : 0 ≤ M := (le_max_left _ _).trans' zero_le_one
        rw [← Real.sqrt_sq hM0]
        exact Real.sqrt_le_sqrt (Nat.le_ceil _)
      have hB_lt : B < A * Real.sqrt N := by
        have hM_ge : (B + 1) / A ≤ M := le_max_right _ _
        have : B + 1 ≤ M * A := (div_le_iff₀ hA_pos).mp hM_ge
        nlinarith
      have h_ub := hC (OMA.P_mo_421572.fN n N) (OMA.P_mo_421572.fN_contDiff n N)
        (OMA.P_mo_421572.fN_hasCompactSupport n N)
      have h_lb := OMA.P_mo_421572.besovNorm2_fN_top_lower n N hN1 hp
      have h_top_ub := hC_top N p hp
      have h_lhs : ENNReal.ofReal (A * Real.sqrt N) =
          ENNReal.ofReal OMA.P_mo_421572.alpha * (ENNReal.ofReal (1 / 8 : ℝ)) ^ n *
            ENNReal.ofReal ((1 / 64 : ℝ) * Real.sqrt (1 / 3 : ℝ) * Real.sqrt N) := by
        dsimp [A]
        rw [← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_mul OMA.P_mo_421572.alpha_pos.le,
          ← ENNReal.ofReal_mul (mul_nonneg OMA.P_mo_421572.alpha_pos.le (by positivity))]
        congr 1; ring
      have h_rhs : (C : ℝ≥0∞) * (ENNReal.ofReal C_top * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1)) =
          ENNReal.ofReal B := by
        dsimp [B]
        rw [← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_mul hC_top0,
          ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
      have h_contr : ENNReal.ofReal (A * Real.sqrt N) ≤ ENNReal.ofReal B := by
        calc ENNReal.ofReal (A * Real.sqrt N)
            = ENNReal.ofReal OMA.P_mo_421572.alpha * (ENNReal.ofReal (1 / 8 : ℝ)) ^ n *
                ENNReal.ofReal ((1 / 64 : ℝ) * Real.sqrt (1 / 3 : ℝ) * Real.sqrt N) := h_lhs
          _ ≤ besovNorm2 (n + 1) p ⊤ (OMA.P_mo_421572.fN n N) := h_lb
          _ ≤ (C : ℝ≥0∞) * besovNorm (n + 1) p ⊤ (OMA.P_mo_421572.fN n N) := h_ub
          _ ≤ (C : ℝ≥0∞) * (ENNReal.ofReal C_top * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1)) := by gcongr
          _ = ENNReal.ofReal B := h_rhs
      have h_real_le := (ENNReal.ofReal_le_ofReal_iff hB0).mp h_contr
      linarith
    · obtain ⟨C_fin, hC_fin0, hC_fin⟩ := OMA.P_mo_421572.besovNorm_gK_fin_le n
      have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_top
      let c₀ : ℝ := (1 / 8 : ℝ) ^ n * (1 / 16 : ℝ)
      have hc0_pos : 0 < c₀ := by positivity
      let B : ℝ := (C : ℝ) * (C_fin * (5 / 2 : ℝ) ^ (n + 1))
      have hB0 : 0 ≤ B := mul_nonneg (NNReal.coe_nonneg C) (mul_nonneg hC_fin0 (by positivity))
      let M : ℝ := max 1 (((B + 1) / c₀) ^ q.toReal)
      let k : ℕ := Nat.ceil (Real.exp M)
      have hlog_ge : M < Real.log (32 * (k + 1 : ℝ)) := by
        have hk_ge : Real.exp M ≤ k := Nat.le_ceil _
        have hexp_lt : Real.exp M < 32 * (k + 1 : ℝ) := by
          have : 0 < (k : ℝ) + 1 := by positivity
          linarith [Real.exp_pos M]
        calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
          _ < Real.log (32 * (k + 1 : ℝ)) := Real.log_lt_log (Real.exp_pos M) hexp_lt
      have h_ub := hC (OMA.P_mo_421572.gK n k) (OMA.P_mo_421572.gK_contDiff n k)
        (OMA.P_mo_421572.gK_hasCompactSupport n k)
      have h_lb := OMA.P_mo_421572.besovNorm2_gK_fin_lower n k hp hq hq_top
      have h_fin_ub := hC_fin k p q hp hq hq_top
      have h_lhs : ENNReal.ofReal (c₀ * (Real.log (32 * (k + 1 : ℝ))) ^ (1 / q.toReal)) =
          ((ENNReal.ofReal (1 / 8 : ℝ)) ^ n * ENNReal.ofReal (1 / 16 : ℝ)) *
            (ENNReal.ofReal (Real.log (32 * (k + 1 : ℝ)))) ^ (1 / q.toReal) := by
        have hlog0 : 0 ≤ Real.log (32 * (k + 1 : ℝ)) := by
          have : 0 ≤ M := (le_max_left _ _).trans' zero_le_one
          linarith
        rw [ENNReal.ofReal_mul hc0_pos.le,
          ← ENNReal.ofReal_rpow_of_nonneg hlog0 (by positivity)]
        congr 1
        dsimp [c₀]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      have h_rhs : (C : ℝ≥0∞) * (ENNReal.ofReal C_fin * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1)) =
          ENNReal.ofReal B := by
        dsimp [B]
        rw [← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_mul hC_fin0,
          ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
      have h_contr : ENNReal.ofReal (c₀ * (Real.log (32 * (k + 1 : ℝ))) ^ (1 / q.toReal)) ≤
          ENNReal.ofReal B := by
        calc ENNReal.ofReal (c₀ * (Real.log (32 * (k + 1 : ℝ))) ^ (1 / q.toReal))
            = ((ENNReal.ofReal (1 / 8 : ℝ)) ^ n * ENNReal.ofReal (1 / 16 : ℝ)) *
                (ENNReal.ofReal (Real.log (32 * (k + 1 : ℝ)))) ^ (1 / q.toReal) := h_lhs
          _ ≤ besovNorm2 (n + 1) p q (OMA.P_mo_421572.gK n k) := h_lb
          _ ≤ (C : ℝ≥0∞) * besovNorm (n + 1) p q (OMA.P_mo_421572.gK n k) := h_ub
          _ ≤ (C : ℝ≥0∞) * (ENNReal.ofReal C_fin * (ENNReal.ofReal (5 / 2 : ℝ)) ^ (n + 1)) := by gcongr
          _ = ENNReal.ofReal B := h_rhs
      have h_real_le := (ENNReal.ofReal_le_ofReal_iff hB0).mp h_contr
      have h_rpow_gt : (B + 1) / c₀ < (Real.log (32 * (k + 1 : ℝ))) ^ (1 / q.toReal) := by
        have hM_ge : ((B + 1) / c₀) ^ q.toReal ≤ M := le_max_right _ _
        have h1 : ((B + 1) / c₀) ^ q.toReal < Real.log (32 * (k + 1 : ℝ)) := hM_ge.trans_lt hlog_ge
        have h_pow := Real.rpow_lt_rpow (by positivity) h1 (by positivity : (0 : ℝ) < 1 / q.toReal)
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one] at h_pow
        exact h_pow
      have : B + 1 < (Real.log (32 * (k + 1 : ℝ))) ^ (1 / q.toReal) * c₀ :=
        (div_lt_iff₀ hc0_pos).mp h_rpow_gt
      linarith

