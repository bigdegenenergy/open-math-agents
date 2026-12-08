import OMAStatements.S_mo_292482

open OMA.S_mo_292482 MeasureTheory Filter Topology
open scoped ENNReal

namespace OMA.P_mo_292482

noncomputable def e1 : ℝ ≃ₗᵢ[ℝ] E 1 where
  toFun t := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => t)
  invFun x := x 0
  map_add' x y := by ext i; fin_cases i; rfl
  map_smul' c x := by ext i; fin_cases i; rfl
  left_inv t := rfl
  right_inv x := by ext i; fin_cases i; rfl
  norm_map' t := by
    simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

lemma e1_apply_zero (t : ℝ) : e1 t 0 = t := rfl

lemma e1_symm_apply (x : E 1) : e1.symm x = x 0 := rfl

lemma e1_norm (x : E 1) : ‖x‖ = |x 0| := by
  have h := e1.norm_map (x 0)
  rw [show e1 (x 0) = x from e1.right_inv x] at h
  simpa [Real.norm_eq_abs] using h

lemma inner_e1_one (x : E 1) : inner ℝ x (e1 1) = x 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, e1_apply_zero]

lemma fderiv_comp_e1_symm {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (t : ℝ) :
    (fderiv ℝ (φ ∘ e1.symm) (e1 t)) (e1 1) = deriv φ t := by
  have h1 : HasFDerivAt (φ ∘ e1.symm) (fderiv ℝ (φ ∘ e1.symm) (e1 t)) (e1 t) :=
    ((hφ.comp e1.symm.toContinuousLinearMap.differentiable).differentiableAt).hasFDerivAt
  have h2 : HasDerivAt e1 (e1 1) t := by
    simpa using (e1.toContinuousLinearMap.hasFDerivAt (x := t)).hasDerivAt
  have h3 : HasDerivAt ((φ ∘ e1.symm) ∘ e1) ((fderiv ℝ (φ ∘ e1.symm) (e1 t)) (e1 1)) t :=
    h1.comp_hasDerivAt t h2
  have hcomp : (φ ∘ e1.symm) ∘ e1 = φ := by
    ext s; simp
  rw [hcomp] at h3
  exact h3.deriv.symm

lemma weakDeriv_1d {u : E 1 → ℝ} {g : E 1 → E 1}
    (hwg : IsWeakGradient Set.univ u g)
    {φ : ℝ → ℝ} (hφ_diff : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) φ)
    (hφ_supp : HasCompactSupport φ) :
    (∫ t, u (e1 t) * deriv φ t) = -(∫ t, (g (e1 t)) 0 * φ t) := by
  let Φ : E 1 → ℝ := φ ∘ e1.symm
  have hΦ_diff : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) Φ :=
    hφ_diff.comp e1.symm.toContinuousLinearMap.contDiff
  have hΦ_supp : HasCompactSupport Φ :=
    hφ_supp.comp_homeomorph e1.toHomeomorph.symm
  have h := hwg (e1 1) Φ hΦ_diff hΦ_supp (Set.subset_univ _)
  simp only [Measure.restrict_univ] at h
  have hmp : MeasurePreserving e1 volume volume := e1.measurePreserving
  have hlhs : (∫ x, u x * (fderiv ℝ Φ x) (e1 1)) = ∫ t, u (e1 t) * deriv φ t := by
    rw [← hmp.integral_comp e1.toHomeomorph.measurableEmbedding
      (fun x => u x * (fderiv ℝ Φ x) (e1 1))]
    congr 1; ext t
    rw [fderiv_comp_e1_symm (hφ_diff.differentiable (by simp)) t]
  have hrhs : (∫ x, inner ℝ (g x) (e1 1) * Φ x) = ∫ t, (g (e1 t)) 0 * φ t := by
    rw [← hmp.integral_comp e1.toHomeomorph.measurableEmbedding
      (fun x => inner ℝ (g x) (e1 1) * Φ x)]
    congr 1; ext t
    simp [Φ, inner_e1_one]
  rw [hlhs, hrhs] at h
  exact h

lemma antideriv_eq_add_intervalIntegral {G : ℝ → ℝ} (hG : Integrable G volume) (x : ℝ) :
    (∫ t in Set.Iic x, G t) = (∫ t in Set.Iic (0 : ℝ), G t) + ∫ t in (0 : ℝ)..x, G t := by
  rcases le_total 0 x with hx | hx
  · rw [intervalIntegral.integral_of_le hx]
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 x) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => not_lt.mpr ht1 ht2.1
    have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioc 0 x = Set.Iic x := Set.Iic_union_Ioc_eq_Iic hx
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hG.integrableOn hG.integrableOn]
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx]
    have hdisj : Disjoint (Set.Iic x) (Set.Ioc x 0) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => not_lt.mpr ht1 ht2.1
    have hunion : Set.Iic x ∪ Set.Ioc x 0 = Set.Iic (0 : ℝ) := Set.Iic_union_Ioc_eq_Iic hx
    have hsum := setIntegral_union hdisj measurableSet_Ioc hG.integrableOn hG.integrableOn
    rw [hunion] at hsum
    linarith

lemma continuous_antideriv {G : ℝ → ℝ} (hG : Integrable G volume) :
    Continuous (fun x => ∫ t in Set.Iic x, G t) := by
  have heq : (fun x => ∫ t in Set.Iic x, G t) =
      fun x => (∫ t in Set.Iic (0 : ℝ), G t) + ∫ t in (0 : ℝ)..x, G t := by
    ext x; exact antideriv_eq_add_intervalIntegral hG x
  rw [heq]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b => hG.intervalIntegrable) 0)

lemma abs_antideriv_le {G : ℝ → ℝ} (hG : Integrable G volume) (x : ℝ) :
    |∫ t in Set.Iic x, G t| ≤ ∫ t, |G t| := by
  calc |∫ t in Set.Iic x, G t|
      = ‖∫ t in Set.Iic x, G t‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Set.Iic x, ‖G t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, ‖G t‖ :=
        setIntegral_le_integral hG.norm (ae_of_all _ fun t => norm_nonneg _)
    _ = ∫ t, |G t| := by simp [Real.norm_eq_abs]

lemma antideriv_tendsto_zero {G : ℝ → ℝ} (hG : Integrable G volume) :
    ∀ ε > 0, ∃ N : ℕ, ∀ x ≤ -(N : ℝ), |∫ t in Set.Iic x, G t| ≤ ε := by
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => ∫ t, Set.indicator (Set.Iic (-(n : ℝ))) (fun s => |G s|) t)
      atTop (nhds (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun t => |G t|) ?_ hG.abs ?_ ?_
    · intro n
      exact hG.abs.aestronglyMeasurable.indicator measurableSet_Iic
    · intro n
      refine ae_of_all _ fun t => ?_
      rw [Real.norm_eq_abs]
      by_cases ht : t ∈ Set.Iic (-(n : ℝ))
      · simp [Set.indicator_of_mem ht]
      · simp [Set.indicator_of_notMem ht]
    · refine ae_of_all _ fun t => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (Nat.floor (max 0 (-t)) + 1)] with n hn
      have hnt : ¬ t ≤ -(n : ℝ) := by
        have h1 : (Nat.floor (max 0 (-t)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn.le
        have h2 : -t < (Nat.floor (max 0 (-t)) : ℝ) + 1 :=
          lt_of_le_of_lt (le_max_right 0 (-t)) (Nat.lt_floor_add_one _)
        linarith
      simp [Set.indicator_of_notMem, hnt]
  simp only [integral_zero] at hlim
  have hev := (Metric.tendsto_atTop.mp hlim) ε hε
  rcases hev with ⟨N, hN⟩
  refine ⟨N, fun x hx => ?_⟩
  have hN' := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun t => by
    by_cases ht : t ∈ Set.Iic (-(N : ℝ))
    · simp [Set.indicator_of_mem ht]
    · simp [Set.indicator_of_notMem ht])] at hN'
  calc |∫ t in Set.Iic x, G t|
      = ‖∫ t in Set.Iic x, G t‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Set.Iic x, |G t| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := G) (μ := volume.restrict (Set.Iic x))
    _ ≤ ∫ t in Set.Iic (-(N : ℝ)), |G t| := by
        refine setIntegral_mono_set hG.abs.integrableOn (ae_of_all _ fun t => abs_nonneg _) ?_
        exact Eventually.of_forall (Set.Iic_subset_Iic.mpr hx)
    _ = ∫ t, Set.indicator (Set.Iic (-(N : ℝ))) (fun s => |G s|) t :=
        (integral_indicator measurableSet_Iic).symm
    _ ≤ ε := hN'.le

lemma integral_Ici_deriv_eq_neg {φ : ℝ → ℝ}
    (hφ_diff : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) φ)
    (hφ_supp : HasCompactSupport φ) (t : ℝ) :
    (∫ x in Set.Ici t, deriv φ x) = -φ t := by
  have hbd : Bornology.IsBounded (tsupport φ) := hφ_supp.isBounded
  rcases hbd.subset_closedBall 0 with ⟨R₀, hR₀⟩
  let R : ℝ := max (max R₀ 0) t + 1
  have htR : t ≤ R := by
    have : t ≤ max (max R₀ 0) t := le_max_right _ _
    linarith
  have hzero_ge : ∀ x, R ≤ x → φ x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ tsupport φ := subset_tsupport φ hne
    have hle : dist x 0 ≤ R₀ := hR₀ hmem
    rw [Real.dist_eq, sub_zero] at hle
    have h1 : R₀ ≤ max (max R₀ 0) t := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : 0 ≤ max (max R₀ 0) t := le_trans (le_max_right _ _) (le_max_left _ _)
    have : x ≤ |x| := le_abs_self x
    linarith
  have hderiv_zero : ∀ x, R < x → deriv φ x = 0 := by
    intro x hx
    have hev : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact hzero_ge y hy.le
    simpa using hev.deriv_eq
  have hint_deriv : Integrable (deriv φ) volume :=
    (hφ_diff.continuous_deriv (by simp)).integrable_of_hasCompactSupport hφ_supp.deriv
  have hsplit : Set.Ici t = Set.Icc t R ∪ Set.Ioi R :=
    (Set.Icc_union_Ioi_eq_Ici htR).symm
  have hdisj : Disjoint (Set.Icc t R) (Set.Ioi R) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr hx1.2 hx2
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_deriv.integrableOn hint_deriv.integrableOn]
  have htail : (∫ x in Set.Ioi R, deriv φ x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => hderiv_zero x hx
  rw [htail, add_zero, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le htR]
  have hftc := intervalIntegral.integral_deriv_eq_sub
    (a := t) (b := R) (f := φ)
    (fun x _ => hφ_diff.differentiable (by simp) x)
    ((hφ_diff.continuous_deriv (by simp)).intervalIntegrable t R)
  rw [hftc, hzero_ge R le_rfl, zero_sub]

lemma antideriv_weakDeriv {G : ℝ → ℝ} (hG : Integrable G volume)
    {φ : ℝ → ℝ} (hφ_diff : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) φ)
    (hφ_supp : HasCompactSupport φ) :
    (∫ x, (∫ t in Set.Iic x, G t) * deriv φ x) = -(∫ t, G t * φ t) := by
  have hint_deriv : Integrable (deriv φ) volume :=
    (hφ_diff.continuous_deriv (by simp)).integrable_of_hasCompactSupport hφ_supp.deriv
  let H : ℝ → ℝ → ℝ := fun x t =>
    Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1} (fun q => G q.2 * deriv φ q.1) (x, t)
  have hS_meas : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hprod_int : Integrable (fun q : ℝ × ℝ => G q.2 * deriv φ q.1) (volume.prod volume) := by
    simpa [mul_comm] using hint_deriv.mul_prod hG
  have hH_int : Integrable (Function.uncurry H) (volume.prod volume) := hprod_int.indicator hS_meas
  have hswap := MeasureTheory.integral_integral_swap hH_int
  have hlhs : (∫ x, ∫ t, H x t) = ∫ x, (∫ t in Set.Iic x, G t) * deriv φ x := by
    congr 1; ext x
    have hinner : (fun t => H x t) = Set.indicator (Set.Iic x) (fun t => G t * deriv φ x) := by
      ext t
      by_cases h : t ≤ x
      · simp [H, Set.indicator_of_mem, h]
      · simp [H, Set.indicator_of_notMem, h]
    rw [hinner, integral_indicator measurableSet_Iic, integral_mul_const]
  have hrhs : (∫ t, ∫ x, H x t) = -(∫ t, G t * φ t) := by
    rw [← integral_neg]
    congr 1; ext t
    have hinner : (fun x => H x t) = Set.indicator (Set.Ici t) (fun x => G t * deriv φ x) := by
      ext x
      by_cases h : t ≤ x
      · simp [H, Set.indicator_of_mem, h]
      · simp [H, Set.indicator_of_notMem, h]
    rw [hinner, integral_indicator measurableSet_Ici, integral_const_mul,
      integral_Ici_deriv_eq_neg hφ_diff hφ_supp t, mul_neg]
  rw [← hlhs, hswap, hrhs]

lemma ae_eq_const_of_weakDeriv_zero {h : ℝ → ℝ} (hh : LocallyIntegrable h volume)
    (hzero : ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) φ → HasCompactSupport φ →
      (∫ x, h x * deriv φ x) = 0) :
    ∃ K : ℝ, ∀ᵐ x ∂volume, h x = K := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let ψ₀ : ℝ → ℝ := b.normed volume
  have hψ₀_diff : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) ψ₀ := b.contDiff_normed
  have hψ₀_supp : HasCompactSupport ψ₀ := b.hasCompactSupport_normed
  have hψ₀_int : (∫ x, ψ₀ x) = 1 := b.integral_normed
  let K : ℝ := ∫ x, h x * ψ₀ x
  refine ⟨K, ?_⟩
  have hsub : LocallyIntegrable (fun x => h x - K) volume := hh.sub (locallyIntegrable_const K)
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero hsub (fun ψ hψ_diff hψ_supp => ?_)
  · filter_upwards [hae] with x hx
    linarith
  · let c : ℝ := ∫ t, ψ t
    let η : ℝ → ℝ := fun x => ψ x - c * ψ₀ x
    have hη_diff : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) η :=
      hψ_diff.sub (contDiff_const.mul hψ₀_diff)
    have hη_supp : HasCompactSupport η :=
      hψ_supp.sub (hψ₀_supp.mul_left)
    have hη_int : Integrable η volume :=
      hη_diff.continuous.integrable_of_hasCompactSupport hη_supp
    have hη_zero_int : (∫ t, η t) = 0 := by
      have hψ_int : Integrable ψ volume :=
        hψ_diff.continuous.integrable_of_hasCompactSupport hψ_supp
      have hψ₀_int' : Integrable ψ₀ volume := b.integrable_normed
      simp only [η]
      rw [integral_sub hψ_int (hψ₀_int'.const_mul c), integral_const_mul, hψ₀_int, mul_one, sub_self]
    rcases hη_supp.isBounded.subset_closedBall 0 with ⟨R₀, hR₀⟩
    let M : ℝ := max R₀ 0 + 1
    have hM_pos : 0 < M := by linarith [le_max_right R₀ 0]
    have hη_zero_out : ∀ t, M ≤ |t| → η t = 0 := by
      intro t ht
      by_contra hne
      have hle : dist t 0 ≤ R₀ := hR₀ (subset_tsupport η hne)
      rw [Real.dist_eq, sub_zero] at hle
      linarith [le_max_left R₀ 0]
    let φ : ℝ → ℝ := fun x => ∫ t in (-M)..x, η t
    have hφ_hasDeriv : ∀ x, HasDerivAt φ (η x) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right (hη_int.intervalIntegrable)
        (hη_diff.continuous.stronglyMeasurableAtFilter _ _) hη_diff.continuous.continuousAt
    have hφ_deriv : deriv φ = η := by
      ext x; exact (hφ_hasDeriv x).deriv
    have hφ_diff : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) φ := by
      rw [contDiff_infty_iff_deriv]
      exact ⟨fun x => (hφ_hasDeriv x).differentiableAt, hφ_deriv ▸ hη_diff⟩
    have hφ_supp : HasCompactSupport φ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) ?_
      intro x hx
      by_contra hnot
      rw [Function.mem_support] at hx
      apply hx
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with hlt | hgt
      · simp only [φ]
        rw [intervalIntegral.integral_symm, neg_eq_zero, intervalIntegral.integral_of_le hlt.le]
        exact setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
          hη_zero_out t (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
      · simp only [φ]
        rw [intervalIntegral.integral_of_le (by linarith)]
        have h1 : (∫ t in Set.Ioc (-M) x, η t) = ∫ t, η t := by
          rw [← integral_indicator measurableSet_Ioc]
          congr 1; ext t
          by_cases ht : t ∈ Set.Ioc (-M) x
          · simp [Set.indicator_of_mem ht]
          · simp only [Set.indicator_of_notMem ht]
            symm
            apply hη_zero_out t
            simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
            rcases ht with hle | hlt'
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_nonneg (by linarith)]; linarith
        rw [h1, hη_zero_int]
    have h0 := hzero φ hφ_diff hφ_supp
    rw [hφ_deriv] at h0
    have hint1 : Integrable (fun x => h x * ψ x) volume :=
      LocallyIntegrable.integrable_smul_right_of_hasCompactSupport hh hψ_diff.continuous hψ_supp
    have hint2 : Integrable (fun x => h x * ψ₀ x) volume :=
      LocallyIntegrable.integrable_smul_right_of_hasCompactSupport hh hψ₀_diff.continuous hψ₀_supp
    have hintK : Integrable (fun x => ψ x * K) volume :=
      (hψ_diff.continuous.integrable_of_hasCompactSupport hψ_supp).mul_const K
    have hcalc : (∫ x, ψ x • (h x - K)) = ∫ x, h x * η x := by
      have hsub1 : (∫ x, ψ x • (h x - K)) = (∫ x, h x * ψ x) - c * K := by
        simp only [smul_eq_mul, mul_sub]
        rw [integral_sub (by simpa [mul_comm] using hint1) hintK, integral_mul_const]
        simp only [mul_comm, c]
      have hsub2 : (∫ x, h x * η x) = (∫ x, h x * ψ x) - c * K := by
        have heq : (fun x => h x * η x) = fun x => h x * ψ x - c * (h x * ψ₀ x) := by
          ext x; simp only [η]; ring
        rw [heq, integral_sub hint1 (hint2.const_mul c), integral_const_mul]
      rw [hsub1, hsub2]
    rw [hcalc, h0]

lemma ae_abs_le_integral_norm_1d {u : E 1 → ℝ} {g : E 1 → E 1}
    (hu : Integrable u volume) (hg : Integrable g volume)
    (hwg : IsWeakGradient Set.univ u g) :
    ∀ᵐ x ∂volume, |u x| ≤ ∫ y, ‖g y‖ := by
  let U : ℝ → ℝ := fun t => u (e1 t)
  let G : ℝ → ℝ := fun t => (g (e1 t)) 0
  have hmp : MeasurePreserving e1 volume volume := e1.measurePreserving
  have hU_int : Integrable U volume :=
    (hmp.integrable_comp_emb e1.toHomeomorph.measurableEmbedding).mpr hu
  have hG_norm : ∀ t, |G t| = ‖g (e1 t)‖ := fun t => (e1_norm (g (e1 t))).symm
  have hG_int : Integrable G volume := by
    have hg_comp : Integrable (fun t => g (e1 t)) volume :=
      (hmp.integrable_comp_emb e1.toHomeomorph.measurableEmbedding).mpr hg
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearMap |>.integrable_comp hg_comp
  let F : ℝ → ℝ := fun x => ∫ t in Set.Iic x, G t
  have hF_loc : LocallyIntegrable F volume := (continuous_antideriv hG_int).locallyIntegrable
  have hh_loc : LocallyIntegrable (fun x => U x - F x) volume :=
    hU_int.locallyIntegrable.sub hF_loc
  have hh_zero : ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) φ → HasCompactSupport φ →
      (∫ x, (U x - F x) * deriv φ x) = 0 := by
    intro φ hφ_diff hφ_supp
    have h1 : Integrable (fun x => U x * deriv φ x) volume :=
      LocallyIntegrable.integrable_smul_right_of_hasCompactSupport hU_int.locallyIntegrable
        (hφ_diff.continuous_deriv (by simp)) hφ_supp.deriv
    have h2 : Integrable (fun x => F x * deriv φ x) volume :=
      LocallyIntegrable.integrable_smul_right_of_hasCompactSupport hF_loc
        (hφ_diff.continuous_deriv (by simp)) hφ_supp.deriv
    have heq : (fun x => (U x - F x) * deriv φ x) = fun x => U x * deriv φ x - F x * deriv φ x := by
      ext x; ring
    rw [heq, integral_sub h1 h2, weakDeriv_1d hwg hφ_diff hφ_supp,
      antideriv_weakDeriv hG_int hφ_diff hφ_supp, sub_self]
  rcases ae_eq_const_of_weakDeriv_zero hh_loc hh_zero with ⟨K, hK⟩
  have hK_zero : K = 0 := by
    by_contra hKne
    have hKpos : 0 < |K| / 2 := by positivity
    rcases antideriv_tendsto_zero hG_int (|K| / 2) hKpos with ⟨N, hN⟩
    have hle : ∀ᵐ t ∂(volume.restrict (Set.Iic (-(N : ℝ)))), ENNReal.ofReal (|K| / 2) ≤ ‖U t‖ₑ := by
      have hae1 : ∀ᵐ t ∂(volume.restrict (Set.Iic (-(N : ℝ)))), U t - F t = K :=
        ae_restrict_of_ae hK
      have hae2 : ∀ᵐ t ∂(volume.restrict (Set.Iic (-(N : ℝ)))), t ≤ -(N : ℝ) :=
        ae_restrict_mem measurableSet_Iic
      filter_upwards [hae1, hae2] with t ht1 ht2
      have hFt : |F t| ≤ |K| / 2 := hN t ht2
      have hUt : |K| / 2 ≤ |U t| := by
        have : U t = K + F t := by linarith
        rw [this]
        have := abs_sub_abs_le_abs_sub K (-F t)
        simp only [sub_neg_eq_add, abs_neg] at this
        linarith
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hUt
    have hlint : ∫⁻ t in Set.Iic (-(N : ℝ)), ENNReal.ofReal (|K| / 2) ≤
        ∫⁻ t in Set.Iic (-(N : ℝ)), ‖U t‖ₑ := lintegral_mono_ae hle
    rw [setLIntegral_const, Real.volume_Iic, ENNReal.mul_top (by positivity)] at hlint
    have hfin : (∫⁻ t in Set.Iic (-(N : ℝ)), ‖U t‖ₑ) < ⊤ :=
      lt_of_le_of_lt (by simpa using lintegral_mono_set (Set.subset_univ _)) hU_int.2
    exact not_top_lt (lt_of_le_of_lt hlint hfin)
  have hU_le : ∀ᵐ t ∂volume, |U t| ≤ ∫ s, |G s| := by
    filter_upwards [hK] with t ht
    have hUt : U t = F t := by linarith
    rw [hUt]
    exact abs_antideriv_le hG_int t
  have hint_eq : (∫ s, |G s|) = ∫ y, ‖g y‖ := by
    rw [← hmp.integral_comp e1.toHomeomorph.measurableEmbedding (fun y => ‖g y‖)]
    congr 1; ext s
    exact hG_norm s
  rw [hint_eq] at hU_le
  have hmp_symm : MeasurePreserving e1.symm volume volume := e1.symm.measurePreserving
  have hres := hmp_symm.quasiMeasurePreserving.ae hU_le
  filter_upwards [hres] with x hx
  simpa [U] using hx

lemma gn_univ_1d : GNOn (Set.univ : Set (E 1)) 1 1 2 (1 / 2) id := by
  refine ⟨1, by norm_num, fun u g hu _ hg hwg => ?_⟩
  simp only [Measure.restrict_univ, id_eq, ENNReal.ofReal_one, one_mul]
  have hu_int : Integrable u volume := (memLp_one_iff_integrable).mp (by simpa using hu)
  have hg_int : Integrable g volume := (memLp_one_iff_integrable).mp (by simpa using hg)
  have hbound : ∀ᵐ x ∂volume, |u x| ≤ ∫ y, ‖g y‖ := ae_abs_le_integral_norm_1d hu_int hg_int hwg
  set M : ℝ := ∫ y, ‖g y‖
  have hM_nonneg : 0 ≤ M := integral_nonneg fun y => norm_nonneg _
  have hM_eq : ENNReal.ofReal M = eLpNorm g 1 volume := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    exact ofReal_integral_norm_eq_lintegral_enorm hg_int
  have h2_eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  rw [h2_eq, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have htoReal2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [htoReal2]
  have hle_lint : (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ)) ≤ ENNReal.ofReal M * eLpNorm u 1 volume := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hbound] with x hx
    rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      ENNReal.rpow_one]
    gcongr
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hx
  calc (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
      ≤ (ENNReal.ofReal M * eLpNorm u 1 volume) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow hle_lint (by norm_num)
    _ = (ENNReal.ofReal M) ^ (1 / (2 : ℝ)) * (eLpNorm u 1 volume) ^ (1 / (2 : ℝ)) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ = (eLpNorm g 1 volume) ^ (1 / (2 : ℝ)) * (eLpNorm u 1 volume) ^ (1 - 1 / (2 : ℝ)) := by
        rw [hM_eq]; norm_num

lemma not_gn_annulus_1d :
    let D : Set (E 1) := {x | 1 < ‖x‖ ∧ ‖x‖ < 2}
    ¬ GNOn D 1 1 2 (1 / 2) (fun u x => u x - average (volume.restrict D) u) := by
  intro D hGN
  rcases hGN with ⟨C, _, hC⟩
  let μ := (volume : Measure (E 1)).restrict D
  let u : E 1 → ℝ := fun x => if 0 < x 0 then 1 else -1
  let g : E 1 → E 1 := fun _ => 0
  have hmp : MeasurePreserving e1 volume volume := e1.measurePreserving
  have hD_pre : e1 ⁻¹' D = Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2 := by
    ext t
    simp only [Set.mem_preimage, D, Set.mem_setOf_eq, e1_norm, e1_apply_zero, Set.mem_union,
      Set.mem_Ioo]
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      constructor
      · intro h; right; exact h
      · rintro (⟨_, h2⟩ | h)
        · linarith
        · exact h
    · rw [abs_of_neg ht]
      constructor
      · intro h; left; constructor <;> linarith
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · constructor <;> linarith
        · linarith
  have hD_meas : MeasurableSet D := by
    have h1 : D = (fun x : E 1 => ‖x‖) ⁻¹' Set.Ioo 1 2 := by
      ext x; simp [D]
    rw [h1]
    exact measurableSet_Ioo.preimage continuous_norm.measurable
  have hvolD : volume D = 2 := by
    rw [← hmp.measure_preimage hD_meas.nullMeasurableSet, hD_pre]
    rw [measure_union (Set.disjoint_left.mpr fun t ht1 ht2 => by linarith [ht1.2, ht2.1])
      measurableSet_Ioo]
    simp [Real.volume_Ioo]
    norm_num
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ, hvolD]
  have hu_meas : Measurable u :=
    Measurable.ite (measurableSet_lt measurable_const e1.symm.continuous.measurable)
      measurable_const measurable_const
  have hu_mem : MemLp u (ENNReal.ofReal 1) μ := by
    refine MemLp.of_bound hu_meas.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    simp only [u]
    split_ifs <;> norm_num
  have hg_mem : MemLp g (ENNReal.ofReal 1) μ := MemLp.zero
  have hwg : IsWeakGradient D u g := by
    intro v φ hφ_diff hφ_supp hφ_sub
    have hrhs : -(∫ x in D, inner ℝ (g x) v * φ x) = 0 := by simp [g]
    rw [hrhs]
    let ψ : ℝ → ℝ := fun t => φ (e1 t)
    have hψ_diff : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) ψ :=
      hφ_diff.comp e1.toContinuousLinearMap.contDiff
    have hfderiv : ∀ t, (fderiv ℝ φ (e1 t)) v = (v 0) * deriv ψ t := by
      intro t
      have hv : v = (v 0) • e1 1 := by
        ext i; fin_cases i; simp [e1_apply_zero]
      conv_lhs => rw [hv]
      rw [map_smul, smul_eq_mul]
      congr 1
      have h1 : HasFDerivAt φ (fderiv ℝ φ (e1 t)) (e1 t) :=
        (hφ_diff.differentiable (by simp) (e1 t)).hasFDerivAt
      have h2 : HasDerivAt e1 (e1 1) t := by
        simpa using (e1.toContinuousLinearMap.hasFDerivAt (x := t)).hasDerivAt
      exact (h1.comp_hasDerivAt t h2).deriv.symm
    have hψ_zero : ∀ t, t ∉ Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2 → ψ t = 0 := by
      intro t ht
      by_contra hne
      have hmem : e1 t ∈ tsupport φ := subset_tsupport φ hne
      have hmemD : e1 t ∈ D := hφ_sub hmem
      have : t ∈ e1 ⁻¹' D := hmemD
      rw [hD_pre] at this
      exact ht this
    have hlhs : (∫ x in D, u x * (fderiv ℝ φ x) v) =
        ∫ t in Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2, u (e1 t) * ((v 0) * deriv ψ t) := by
      rw [← hD_pre, ← hmp.setIntegral_preimage_emb e1.toHomeomorph.measurableEmbedding]
      congr 1; ext t
      rw [hfderiv t]
    rw [hlhs]
    have hdisj : Disjoint (Set.Ioo (-2 : ℝ) (-1)) (Set.Ioo 1 2) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => by linarith [ht1.2, ht2.1]
    have hint_deriv : IntegrableOn (fun t => u (e1 t) * ((v 0) * deriv ψ t))
        (Set.Ioo (-2 : ℝ) (-1)) volume := by
      have hcont : ContinuousOn (fun t => (-1 : ℝ) * ((v 0) * deriv ψ t)) (Set.Icc (-2) (-1)) :=
        (continuous_const.mul (continuous_const.mul (hψ_diff.continuous_deriv (by simp)))).continuousOn
      refine (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
      intro t ht
      simp only [u, e1_apply_zero, show ¬ (0 < t) by linarith [ht.2], ↓reduceIte]
    have hint_deriv2 : IntegrableOn (fun t => u (e1 t) * ((v 0) * deriv ψ t))
        (Set.Ioo 1 2) volume := by
      have hcont : ContinuousOn (fun t => (1 : ℝ) * ((v 0) * deriv ψ t)) (Set.Icc 1 2) :=
        (continuous_const.mul (continuous_const.mul (hψ_diff.continuous_deriv (by simp)))).continuousOn
      refine (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
      intro t ht
      simp only [u, e1_apply_zero, show 0 < t by linarith [ht.1], ↓reduceIte]
    rw [setIntegral_union hdisj measurableSet_Ioo hint_deriv hint_deriv2]
    have hI1 : (∫ t in Set.Ioo (-2 : ℝ) (-1), u (e1 t) * ((v 0) * deriv ψ t)) = 0 := by
      have hcongr : Set.EqOn (fun t => u (e1 t) * ((v 0) * deriv ψ t))
          (fun t => -(v 0) * deriv ψ t) (Set.Ioo (-2) (-1)) := by
        intro t ht
        simp only [u, e1_apply_zero, show ¬ (0 < t) by linarith [ht.2], ↓reduceIte]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
      have hftc := intervalIntegral.integral_deriv_eq_sub
        (a := (-2 : ℝ)) (b := (-1 : ℝ)) (f := ψ)
        (fun x _ => hψ_diff.differentiable (by simp) x)
        ((hψ_diff.continuous_deriv (by simp)).intervalIntegrable (-2) (-1))
      rw [hftc, hψ_zero (-1) (by simp), hψ_zero (-2) (by simp; norm_num), sub_self, mul_zero]
    have hI2 : (∫ t in Set.Ioo (1 : ℝ) 2, u (e1 t) * ((v 0) * deriv ψ t)) = 0 := by
      have hcongr : Set.EqOn (fun t => u (e1 t) * ((v 0) * deriv ψ t))
          (fun t => (v 0) * deriv ψ t) (Set.Ioo 1 2) := by
        intro t ht
        simp only [u, e1_apply_zero, show 0 < t by linarith [ht.1], ↓reduceIte, one_mul]
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
      have hftc := intervalIntegral.integral_deriv_eq_sub
        (a := (1 : ℝ)) (b := (2 : ℝ)) (f := ψ)
        (fun x _ => hψ_diff.differentiable (by simp) x)
        ((hψ_diff.continuous_deriv (by simp)).intervalIntegrable 1 2)
      rw [hftc, hψ_zero 2 (by simp; norm_num), hψ_zero 1 (by simp), sub_self, mul_zero]
    rw [hI1, hI2, add_zero]
  have havg : average μ u = 0 := by
    rw [average_eq, smul_eq_mul]
    have hint_u : (∫ x in D, u x) = 0 := by
      rw [← hmp.setIntegral_preimage_emb e1.toHomeomorph.measurableEmbedding, hD_pre]
      have hdisj : Disjoint (Set.Ioo (-2 : ℝ) (-1)) (Set.Ioo 1 2) :=
        Set.disjoint_left.mpr fun t ht1 ht2 => by linarith [ht1.2, ht2.1]
      have h1 : IntegrableOn (fun t => u (e1 t)) (Set.Ioo (-2 : ℝ) (-1)) volume := by
        refine (integrableOn_const (C := (-1 : ℝ)) (hs := by simp [Real.volume_Ioo])).congr_fun ?_
          measurableSet_Ioo
        intro t ht
        simp [u, e1_apply_zero, show ¬ (0 < t) by linarith [ht.2]]
      have h2 : IntegrableOn (fun t => u (e1 t)) (Set.Ioo (1 : ℝ) 2) volume := by
        refine (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Ioo])).congr_fun ?_
          measurableSet_Ioo
        intro t ht
        simp [u, e1_apply_zero, show 0 < t by linarith [ht.1]]
      rw [setIntegral_union hdisj measurableSet_Ioo h1 h2]
      have hI1 : (∫ t in Set.Ioo (-2 : ℝ) (-1), u (e1 t)) = -1 := by
        rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht => by
          show u (e1 t) = -1
          simp [u, e1_apply_zero, show ¬ (0 < t) by linarith [ht.2]]),
          setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo]
        norm_num
      have hI2 : (∫ t in Set.Ioo (1 : ℝ) 2, u (e1 t)) = 1 := by
        rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht => by
          show u (e1 t) = 1
          simp [u, e1_apply_zero, show 0 < t by linarith [ht.1]]),
          setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo]
        norm_num
      rw [hI1, hI2]
      norm_num
    rw [show ∫ x, u x ∂μ = ∫ x in D, u x from rfl, hint_u, mul_zero]
  have hineq := hC u g hu_mem hu_mem hg_mem hwg
  have hsub_eq : (fun x => u x - average (volume.restrict D) u) = u := by
    ext x
    change u x - average μ u = u x
    rw [havg, sub_zero]
  have hg_norm : eLpNorm g (ENNReal.ofReal 1) (volume.restrict D) = 0 := by
    simp [g]
  have h0pow : ENNReal.rpow 0 (1 / 2 : ℝ) = 0 := ENNReal.zero_rpow_of_pos (by norm_num)
  dsimp only at hineq
  rw [hsub_eq, hg_norm, h0pow, mul_zero, zero_mul] at hineq
  have hu_zero : eLpNorm u (ENNReal.ofReal 2) μ = 0 := nonpos_iff_eq_zero.mp hineq
  have hae_zero : u =ᵐ[μ] 0 :=
    (eLpNorm_eq_zero_iff hu_meas.aestronglyMeasurable (by norm_num)).mp hu_zero
  have hne_zero : ∀ x, u x ≠ 0 := by
    intro x; simp only [u]; split_ifs <;> norm_num
  have hμ_zero : μ Set.univ = 0 := by
    have : μ {x | u x ≠ 0} = 0 := by
      simpa [Filter.EventuallyEq, ae_iff] using hae_zero
    simpa [hne_zero] using this
  simp [μ, hvolD] at hμ_zero

end OMA.P_mo_292482

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292482.main) := by
  intro hmain
  have h := hmain 1 le_rfl 1 1 2 (1 / 2) 1 2 le_rfl le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) OMA.P_mo_292482.gn_univ_1d
  exact OMA.P_mo_292482.not_gn_annulus_1d h.1
