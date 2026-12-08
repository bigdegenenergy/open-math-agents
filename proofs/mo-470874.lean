import OMAStatements.S_mo_470874

open OMA.S_mo_470874

namespace OMA.P_mo_470874

open scoped Topology ComplexConjugate
open Filter Metric Set MeasureTheory Complex

-- Section 1: Disk Mobius automorphisms

noncomputable def mobiusDisk (w z : ℂ) : ℂ := (z - w) / (1 - conj w * z)

lemma mobiusDisk_denom_ne_zero {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj w * z ≠ 0 := by
  intro h
  have h1 : conj w * z = 1 := (sub_eq_zero.mp h).symm
  have h2 : ‖conj w * z‖ = 1 := by rw [h1, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h2
  have h3 : ‖w‖ * ‖z‖ < 1 := by
    calc ‖w‖ * ‖z‖ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg w)
    _ = ‖w‖ := mul_one _
    _ < 1 := hw
  linarith

lemma mobiusDisk_norm_sq_sub {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - ‖mobiusDisk w z‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj w * z‖ ^ 2 := by
  have hd : 1 - conj w * z ≠ 0 := mobiusDisk_denom_ne_zero hw hz
  have hdn : ‖1 - conj w * z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  rw [mobiusDisk, norm_div, div_pow, eq_div_iff hdn, sub_mul, one_mul, div_mul_cancel₀ _ hdn]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [sub_re, sub_im, one_re, one_im, mul_re, mul_im, conj_re, conj_im]
  ring

lemma mobiusDisk_mem_ball {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    mobiusDisk w z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  have h1 : 0 < 1 - ‖mobiusDisk w z‖ ^ 2 := by
    rw [mobiusDisk_norm_sq_sub hw hz.le]
    apply div_pos
    · apply mul_pos <;> nlinarith [norm_nonneg w, norm_nonneg z]
    · exact sq_pos_of_pos (norm_pos_iff.mpr (mobiusDisk_denom_ne_zero hw hz.le))
  nlinarith [norm_nonneg (mobiusDisk w z)]

lemma mobiusDisk_self {w : ℂ} : mobiusDisk w w = 0 := by
  simp [mobiusDisk]

lemma mobiusDisk_zero {w : ℂ} : mobiusDisk w 0 = -w := by
  simp [mobiusDisk]

lemma mobiusDisk_invol {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    mobiusDisk (-w) (mobiusDisk w z) = z := by
  have hd1 : 1 - conj w * z ≠ 0 := mobiusDisk_denom_ne_zero hw hz.le
  have hd2 : 1 - conj (-w) * mobiusDisk w z ≠ 0 :=
    mobiusDisk_denom_ne_zero (by simpa using hw) (mem_ball_zero_iff.mp (mobiusDisk_mem_ball hw hz)).le
  have h1w : (1 : ℂ) - conj w * w ≠ 0 := by
    have hcw : conj w * w = ((‖w‖ : ℂ) ^ 2) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hcw]
    intro h
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub] at h
    have h0 : 1 - ‖w‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp h
    nlinarith [norm_nonneg w]
  have hnum : (z - w) / (1 - conj w * z) + w = z * (1 - conj w * w) / (1 - conj w * z) := by
    rw [div_add' _ _ _ hd1]; congr 1; ring
  have hden : 1 + conj w * ((z - w) / (1 - conj w * z)) = (1 - conj w * w) / (1 - conj w * z) := by
    rw [add_comm, mul_div_assoc', div_add' _ _ _ hd1]; congr 1; ring
  simp only [mobiusDisk, map_neg, neg_mul, sub_neg_eq_add]
  rw [hnum, hden, div_div_div_cancel_right₀ hd1, mul_div_cancel_right₀ _ h1w]

lemma hasDerivAt_mobiusDisk {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (mobiusDisk w) ((1 - conj w * w) / (1 - conj w * z) ^ 2) z := by
  have hd : 1 - conj w * z ≠ 0 := mobiusDisk_denom_ne_zero hw hz.le
  have hnum : HasDerivAt (fun t : ℂ => t - w) 1 z := (hasDerivAt_id z).sub_const w
  have hden : HasDerivAt (fun t : ℂ => 1 - conj w * t) (-conj w) z :=
    ((hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).const_mul (conj w))).congr_deriv (by ring)
  exact (hnum.fun_div hden hd).congr_deriv (by ring)

lemma differentiableOn_mobiusDisk {w : ℂ} (hw : ‖w‖ < 1) :
    DifferentiableOn ℂ (mobiusDisk w) (ball 0 1) :=
  fun z hz => (hasDerivAt_mobiusDisk hw (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt

lemma deriv_mobiusDisk_self {w : ℂ} (hw : ‖w‖ < 1) :
    deriv (mobiusDisk w) w = (1 - (‖w‖ : ℂ) ^ 2)⁻¹ := by
  rw [(hasDerivAt_mobiusDisk hw hw).deriv]
  have hcw : conj w * w = ((‖w‖ : ℂ) ^ 2) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hcw]
  have hne : (1 : ℂ) - (‖w‖ : ℂ) ^ 2 ≠ 0 := by
    intro h
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub] at h
    have h0 : 1 - ‖w‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp h
    nlinarith [norm_nonneg w]
  field_simp [hne]

lemma deriv_mobiusDisk_zero {w : ℂ} (hw : ‖w‖ < 1) :
    deriv (mobiusDisk w) 0 = 1 - (‖w‖ : ℂ) ^ 2 := by
  rw [(hasDerivAt_mobiusDisk hw (by simpa using zero_lt_one)).deriv]
  have hcw : conj w * w = ((‖w‖ : ℂ) ^ 2) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp [hcw]

lemma deriv2_mobiusDisk_zero {w : ℂ} (hw : ‖w‖ < 1) :
    deriv (deriv (mobiusDisk w)) 0 = 2 * conj w * (1 - (‖w‖ : ℂ) ^ 2) := by
  have heq : deriv (mobiusDisk w) =ᶠ[𝓝 (0 : ℂ)]
      fun z => (1 - conj w * w) / (1 - conj w * z) ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    exact (hasDerivAt_mobiusDisk hw (mem_ball_zero_iff.mp hz)).deriv
  rw [heq.deriv_eq]
  have hd : HasDerivAt (fun z : ℂ => (1 - conj w * z) ^ 2)
      (2 * (1 - conj w * 0) ^ 1 * (-conj w)) 0 := by
    have h1 : HasDerivAt (fun z : ℂ => 1 - conj w * z) (-conj w) 0 :=
      ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub ((hasDerivAt_id 0).const_mul (conj w))).congr_deriv (by ring)
    exact h1.pow 2
  have hdiv : HasDerivAt (fun z : ℂ => (1 - conj w * w) / (1 - conj w * z) ^ 2)
      ((0 * (1 - conj w * 0) ^ 2 - (1 - conj w * w) * (2 * (1 - conj w * 0) ^ 1 * (-conj w))) /
        ((1 - conj w * 0) ^ 2) ^ 2) 0 :=
    (hasDerivAt_const (0 : ℂ) (1 - conj w * w)).fun_div hd (by norm_num)
  rw [hdiv.deriv]
  have hcw : conj w * w = ((‖w‖ : ℂ) ^ 2) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hcw]
  ring

lemma injOn_mobiusDisk {w : ℂ} (hw : ‖w‖ < 1) : InjOn (mobiusDisk w) (ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ h
  have h1 := mobiusDisk_invol hw (mem_ball_zero_iff.mp hz₁)
  have h2 := mobiusDisk_invol hw (mem_ball_zero_iff.mp hz₂)
  rw [← h1, ← h2, h]

-- Section 2: Hurwitz, Montel, Riemann Mapping Theorem, and inverse map

lemma hurwitz_injOn {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U)
    (hFinj : ∀ᶠ i in l, InjOn (F i) U)
    (htend : TendstoLocallyUniformlyOn F f l U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hderiv : deriv f z₀ ≠ 0) :
    InjOn f U := by
  have hf_diff : DifferentiableOn ℂ f U := htend.differentiableOn hF hUo
  have hf_an : AnalyticOnNhd ℂ f U := hf_diff.analyticOnNhd hUo
  intro a ha b hb hab
  by_contra hne
  have hnotconst : ¬ (∀ z ∈ U, f z = f a) := by
    intro hconst
    have hEq : f =ᶠ[𝓝 z₀] fun _ => f a := by
      filter_upwards [hUo.mem_nhds hz₀] with z hz using hconst z hz
    have h0 : deriv f z₀ = 0 := by rw [hEq.deriv_eq, deriv_const]
    exact hderiv h0
  have h_iso : ∀ᶠ z in 𝓝[≠] b, f z - f a ≠ 0 := by
    rcases ((hf_an b hb).sub analyticAt_const).eventually_eq_zero_or_eventually_ne_zero with h0 | hne0
    · exfalso
      have heq : EqOn (fun z => f z - f a) (fun _ => 0) U :=
        (hf_an.sub analyticOnNhd_const).eqOn_of_preconnected_of_eventuallyEq
          analyticOnNhd_const hUc hb h0
      exact hnotconst fun z hz => sub_eq_zero.mp (heq hz)
    · exact hne0
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_iso
  rcases h_iso with ⟨ε₁, hε₁, h_iso⟩
  rcases Metric.isOpen_iff.mp hUo b hb with ⟨ε₂, hε₂, hball₂⟩
  set r : ℝ := min (min (ε₁ / 2) (ε₂ / 2)) (dist a b / 2)
  have hr_pos : 0 < r := by
    simp only [r, lt_min_iff]
    exact ⟨⟨half_pos hε₁, half_pos hε₂⟩, half_pos (dist_pos.mpr hne)⟩
  have hcb_sub : closedBall b r ⊆ U := by
    intro z hz
    apply hball₂
    rw [mem_ball]
    calc dist z b ≤ r := mem_closedBall.mp hz
    _ ≤ ε₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    _ < ε₂ := half_lt_self hε₂
  have ha_not_cb : a ∉ closedBall b r := by
    intro hmem
    have : dist a b ≤ r := mem_closedBall.mp hmem
    have hr_le : r ≤ dist a b / 2 := min_le_right _ _
    linarith [dist_pos.mpr hne]
  have hf_ne_sph : ∀ z ∈ sphere b r, f z - f a ≠ 0 := by
    intro z hz
    apply h_iso
    · rw [mem_sphere.mp hz]
      calc r ≤ ε₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      _ < ε₁ := half_lt_self hε₁
    · intro hzb
      rw [mem_singleton_iff] at hzb
      rw [hzb, mem_sphere, dist_self] at hz
      exact hr_pos.ne hz
  have hsph_comp : IsCompact (sphere b r) := isCompact_sphere b r
  have hsph_ne : (sphere b r).Nonempty := NormedSpace.sphere_nonempty.mpr hr_pos.le
  have hcont_norm : ContinuousOn (fun z => ‖f z - f a‖) (sphere b r) :=
    ((hf_diff.continuousOn.mono (sphere_subset_closedBall.trans hcb_sub)).sub continuousOn_const).norm
  rcases hsph_comp.exists_isMinOn hsph_ne hcont_norm with ⟨w₀, hw₀, hw₀_min⟩
  set m : ℝ := ‖f w₀ - f a‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hf_ne_sph w₀ hw₀)
  have htend_cb : TendstoUniformlyOn F f l (closedBall b r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hUo).mp htend (closedBall b r) hcb_sub
      (isCompact_closedBall b r)
  have htend_a : Tendsto (fun i => F i a) l (𝓝 (f a)) := htend.tendsto_at ha
  have htend_b : Tendsto (fun i => F i b) l (𝓝 (f b)) := htend.tendsto_at hb
  have hev_unif : ∀ᶠ i in l, ∀ z ∈ closedBall b r, ‖F i z - f z‖ < m / 4 := by
    rw [Metric.tendstoUniformlyOn_iff] at htend_cb
    filter_upwards [htend_cb (m / 4) (by linarith)] with i hi z hz
    have h := hi z hz
    rwa [dist_comm, dist_eq_norm] at h
  have hev_a : ∀ᶠ i in l, ‖F i a - f a‖ < m / 4 := by
    rw [Metric.tendsto_nhds] at htend_a
    filter_upwards [htend_a (m / 4) (by linarith)] with i hi
    rwa [dist_eq_norm] at hi
  have hev_b : ∀ᶠ i in l, ‖F i b - f b‖ < m / 4 := by
    rw [Metric.tendsto_nhds] at htend_b
    filter_upwards [htend_b (m / 4) (by linarith)] with i hi
    rwa [dist_eq_norm] at hi
  have hcomb := hF.and (hFinj.and (hev_unif.and (hev_a.and hev_b)))
  rcases hcomb.exists with ⟨i, hFi_diff, hFi_inj, hFi_unif, hFi_a, hFi_b⟩
  have hne_cb : ∀ z ∈ closedBall b r, F i z - F i a ≠ 0 := by
    intro z hz h0
    have hza : z = a := hFi_inj (hcb_sub hz) ha (sub_eq_zero.mp h0)
    exact ha_not_cb (hza ▸ hz)
  have hinv_dc : DiffContOnCl ℂ (fun z => (F i z - F i a)⁻¹) (ball b r) := by
    have hsub : closure (ball b r) ⊆ closedBall b r := closure_ball_subset_closedBall
    constructor
    · intro z hz
      exact (((hFi_diff z (hcb_sub (ball_subset_closedBall hz))).sub
        (differentiableWithinAt_const _)).inv (hne_cb z (ball_subset_closedBall hz))).mono
        (ball_subset_closedBall.trans hcb_sub)
    · intro z hz
      exact (((hFi_diff.continuousOn z (hcb_sub (hsub hz))).sub continuousWithinAt_const).inv₀
        (hne_cb z (hsub hz))).mono (hsub.trans hcb_sub)
  have hbd_fr : ∀ z ∈ frontier (ball b r), ‖(F i z - F i a)⁻¹‖ ≤ (m / 2)⁻¹ := by
    intro z hz
    have hzs : z ∈ sphere b r := frontier_ball_subset_sphere hz
    have h1 : m ≤ ‖f z - f a‖ := hw₀_min hzs
    have h2 : ‖F i z - f z‖ < m / 4 := hFi_unif z (sphere_subset_closedBall hzs)
    have h3 : m / 2 ≤ ‖F i z - F i a‖ := by
      have htri : ‖f z - f a‖ ≤ ‖F i z - F i a‖ + ‖F i z - f z‖ + ‖F i a - f a‖ := by
        have : f z - f a = (F i z - F i a) - (F i z - f z) + (F i a - f a) := by ring
        rw [this]
        calc ‖(F i z - F i a) - (F i z - f z) + (F i a - f a)‖
            ≤ ‖(F i z - F i a) - (F i z - f z)‖ + ‖F i a - f a‖ := norm_add_le _ _
          _ ≤ ‖F i z - F i a‖ + ‖F i z - f z‖ + ‖F i a - f a‖ := by
              linarith [norm_sub_le (F i z - F i a) (F i z - f z)]
      linarith
    rw [norm_inv]
    exact inv_anti₀ (by linarith) h3
  have hmax : ‖(F i b - F i a)⁻¹‖ ≤ (m / 2)⁻¹ :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv_dc hbd_fr
      (subset_closure (mem_ball_self hr_pos))
  rw [norm_inv] at hmax
  have hlb : m / 2 ≤ ‖F i b - F i a‖ := by
    have hpos : 0 < ‖F i b - F i a‖ := norm_pos_iff.mpr (hne_cb b (mem_closedBall_self hr_pos.le))
    exact (inv_le_inv₀ hpos (by linarith)).mp hmax
  have hub : ‖F i b - F i a‖ < m / 2 := by
    have : F i b - F i a = (F i b - f b) - (F i a - f a) := by rw [hab]; ring
    rw [this]
    calc ‖(F i b - f b) - (F i a - f a)‖
        ≤ ‖F i b - f b‖ + ‖F i a - f a‖ := norm_sub_le _ _
      _ < m / 4 + m / 4 := add_lt_add hFi_b hFi_a
      _ = m / 2 := by ring
  linarith

lemma montel_exists_limit {U : Set ℂ} (hUo : IsOpen U) {f : ℕ → ℂ → ℂ}
    (hdiff : ∀ n, DifferentiableOn ℂ (f n) U)
    (hmaps : ∀ n, MapsTo (f n) U (ball 0 1)) :
    ∃ (g : ℂ → ℂ) (l : Filter ℕ), l.NeBot ∧ l ≤ atTop ∧ TendstoLocallyUniformlyOn f g l U := by
  classical
  let F : ℕ → C(↥U, ℂ) := fun n =>
    ⟨fun x => f n x.1, (hdiff n).continuousOn.comp_continuous continuous_subtype_val (fun x => x.2)⟩
  have h_eqcont : Equicontinuous (fun (p : Set.range F) => (p.1 : ↥U → ℂ)) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    rcases Metric.isOpen_iff.mp hUo x.1 x.2 with ⟨r, hr, hball⟩
    refine ⟨min (r / 2) (ε * r / 4), lt_min (half_pos hr) (by positivity), ?_⟩
    intro y hy p
    rcases p.2 with ⟨n, hn⟩
    rw [dist_comm]
    change dist (p.1 y) (p.1 x) < ε
    rw [← hn]
    change dist (f n y.1) (f n x.1) < ε
    have hyb : y.1 ∈ ball x.1 r := by
      rw [mem_ball]
      calc dist y.1 x.1 < min (r / 2) (ε * r / 4) := hy
        _ ≤ r / 2 := min_le_left _ _
        _ < r := half_lt_self hr
    have hmaps_ball : MapsTo (f n) (ball x.1 r) (closedBall (f n x.1) 2) := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm]
      have hz1 : ‖f n z‖ < 1 := mem_ball_zero_iff.mp (hmaps n (hball hz))
      have hx1 : ‖f n x.1‖ < 1 := mem_ball_zero_iff.mp (hmaps n x.2)
      calc ‖f n z - f n x.1‖ ≤ ‖f n z‖ + ‖f n x.1‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by linarith
        _ = 2 := by norm_num
    have hdist : dist (f n y.1) (f n x.1) ≤ (2 / r) * dist y.1 x.1 := by
      have := Complex.dist_le_div_mul_dist_of_mapsTo_ball
        ((hdiff n).mono hball) hmaps_ball hyb
      simpa using this
    have hy2 : dist y.1 x.1 < ε * r / 4 := lt_of_lt_of_le hy (min_le_right _ _)
    calc dist (f n y.1) (f n x.1) ≤ (2 / r) * dist y.1 x.1 := hdist
      _ < (2 / r) * (ε * r / 4) := mul_lt_mul_of_pos_left hy2 (by positivity)
      _ = ε / 2 := by field_simp; ring
      _ < ε := half_lt_self hε
  haveI : LocallyCompactSpace ↥U := hUo.locallyCompactSpace
  have hcomp : IsCompact (closure (Set.range F)) := by
    have hclemb : Topology.IsClosedEmbedding
        (UniformOnFun.ofFun {K : Set ↥U | IsCompact K} ∘ fun (g : C(↥U, ℂ)) => (g : ↥U → ℂ)) :=
      { ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding with
        isClosed_range := by
          rw [show (UniformOnFun.ofFun {K : Set ↥U | IsCompact K} ∘ fun (g : C(↥U, ℂ)) => (g : ↥U → ℂ)) =
              ContinuousMap.toUniformOnFunIsCompact from rfl, ContinuousMap.range_toUniformOnFunIsCompact]
          rw [isClosed_iff_forall_filter]
          intro g l hl hmem hltend
          have hlu : TendstoLocallyUniformly
              (fun (f : UniformOnFun ↥U ℂ {K : Set ↥U | IsCompact K}) =>
                UniformOnFun.toFun {K : Set ↥U | IsCompact K} f)
              (UniformOnFun.toFun {K : Set ↥U | IsCompact K} g) l := by
            rw [tendstoLocallyUniformly_iff_forall_isCompact]
            intro K hK
            exact (UniformOnFun.tendsto_iff_tendstoUniformlyOn.mp hltend) K hK
          exact hlu.continuous (Eventually.mono (le_principal_iff.mp hmem) fun f hf => hf).frequently }
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (𝔖 := {K : Set ↥U | IsCompact K}) (F := fun (g : C(↥U, ℂ)) => (g : ↥U → ℂ))
      (fun K hK => hK)
      hclemb
      (fun K _ => h_eqcont.equicontinuousOn K)
      (fun K _ x _ => ⟨closedBall (0 : ℂ) 1, isCompact_closedBall 0 1, ?_⟩)
    rintro _ ⟨n, rfl⟩
    exact ball_subset_closedBall (hmaps n x.2)
  rcases hcomp.exists_clusterPt (f := map F atTop) (by
    rw [le_principal_iff, Filter.mem_map]
    exact Eventually.of_forall fun n => subset_closure ⟨n, rfl⟩) with ⟨g₀, -, hcl⟩
  let l : Filter ℕ := atTop ⊓ comap F (𝓝 g₀)
  have hl_ne : l.NeBot := by
    rw [Filter.inf_neBot_iff]
    intro s hs t ht
    rcases Filter.mem_comap.mp ht with ⟨v, hv, hvt⟩
    have hmem : v ∩ F '' s ∈ 𝓝 g₀ ⊓ map F atTop :=
      Filter.inter_mem_inf hv (Filter.image_mem_map hs)
    rcases hcl.nonempty_of_mem hmem with ⟨_, hxv, ⟨n, hns, rfl⟩⟩
    exact ⟨n, hns, hvt hxv⟩
  have hl_le : l ≤ atTop := inf_le_left
  have hF_tend : Tendsto F l (𝓝 g₀) := tendsto_comap.mono_left inf_le_right
  have hlu : TendstoLocallyUniformly (fun n (x : ↥U) => F n x) g₀ l :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hF_tend
  let g : ℂ → ℂ := fun z => if hz : z ∈ U then g₀ ⟨z, hz⟩ else 0
  refine ⟨g, l, hl_ne, hl_le, ?_⟩
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  rw [Metric.tendstoLocallyUniformly_iff] at hlu
  rcases hlu ε hε ⟨x, hx⟩ with ⟨t, ht, hev⟩
  rw [nhds_induced] at ht
  rcases Filter.mem_comap.mp ht with ⟨V, hV, hVt⟩
  refine ⟨V ∩ U, Filter.inter_mem (nhdsWithin_le_nhds hV) self_mem_nhdsWithin, ?_⟩
  filter_upwards [hev] with n hn y hy
  have hyU : y ∈ U := hy.2
  have hyt : ⟨y, hyU⟩ ∈ t := hVt hy.1
  simpa [g, hyU, F] using hn ⟨y, hyU⟩ hyt

lemma riemann_mapping_bounded {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩsc : SimplyConnectedSpace ↥Ω) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Ω ∧ Set.BijOn φ Ω (ball 0 1) ∧ φ z₀ = 0 := by
  have hΩisc : IsSimplyConnected Ω := hΩsc
  have hΩconn : IsPreconnected Ω := hΩisc.isPathConnected.isConnected.isPreconnected
  let ℱ : Set (ℂ → ℂ) :=
    {f | DifferentiableOn ℂ f Ω ∧ MapsTo f Ω (ball 0 1) ∧ InjOn f Ω ∧ f z₀ = 0}
  -- Nonempty: linear rescaling into ball 0 1
  rcases hΩb.subset_ball z₀ with ⟨R, hRsub⟩
  set R₁ : ℝ := max R 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hf₀_mem : (fun z => (z - z₀) / (R₁ : ℂ)) ∈ ℱ := by
    refine ⟨?_, ?_, ?_, by simp⟩
    · exact ((differentiableOn_id.sub (differentiableOn_const z₀)).div_const (R₁ : ℂ))
    · intro z hz
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hR₁_pos.le,
        div_lt_one hR₁_pos]
      have hlt : dist z z₀ < R := mem_ball.mp (hRsub hz)
      rw [dist_eq_norm] at hlt
      exact lt_of_lt_of_le hlt (le_max_left R 1)
    · intro z₁ _ z₂ _ h
      have hne : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁_pos.ne'
      have := (div_left_inj' hne).mp h
      exact sub_left_inj.mp this
  -- Upper bound on ‖deriv f z₀‖
  rcases Metric.isOpen_iff.mp hΩo z₀ hz₀ with ⟨r₀, hr₀, hball₀⟩
  let S : Set ℝ := (fun f => ‖deriv f z₀‖) '' ℱ
  have hS_ne : S.Nonempty := ⟨‖deriv (fun z => (z - z₀) / (R₁ : ℂ)) z₀‖, _, hf₀_mem, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨1 / r₀, ?_⟩
    rintro _ ⟨f, ⟨hf_diff, hf_maps, -, hf_z₀⟩, rfl⟩
    have hmaps_ball : MapsTo f (ball z₀ r₀) (closedBall (f z₀) 1) := by
      intro z hz
      rw [hf_z₀, mem_closedBall_zero_iff]
      exact (mem_ball_zero_iff.mp (hf_maps (hball₀ hz))).le
    have := Complex.norm_deriv_le_div_of_mapsTo_ball (hf_diff.mono hball₀) hmaps_ball hr₀
    simpa using this
  set M : ℝ := sSup S
  have hM_pos : 0 < M := by
    have hd₀ : deriv (fun z => (z - z₀) / (R₁ : ℂ)) z₀ = (R₁ : ℂ)⁻¹ := by
      have h1 : HasDerivAt (fun z : ℂ => (z - z₀) / (R₁ : ℂ)) (1 / (R₁ : ℂ)) z₀ :=
        ((hasDerivAt_id z₀).sub_const z₀).div_const (R₁ : ℂ)
      simpa using h1.deriv
    have hmem : ‖deriv (fun z => (z - z₀) / (R₁ : ℂ)) z₀‖ ∈ S := ⟨_, hf₀_mem, rfl⟩
    have hpos : 0 < ‖deriv (fun z => (z - z₀) / (R₁ : ℂ)) z₀‖ := by
      rw [hd₀, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR₁_pos.le]
      exact inv_pos.mpr hR₁_pos
    exact lt_of_lt_of_le hpos (le_csSup hS_bdd hmem)
  -- Maximizing sequence
  have hex_seq : ∀ n : ℕ, ∃ f ∈ ℱ, M - 1 / ((n : ℝ) + 1) < ‖deriv f z₀‖ := by
    intro n
    have hlt : M - 1 / ((n : ℝ) + 1) < M := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rcases exists_lt_of_lt_csSup hS_ne hlt with ⟨y, ⟨f, hf, rfl⟩, hy⟩
    exact ⟨f, hf, hy⟩
  choose f hf_mem hf_gt using hex_seq
  rcases montel_exists_limit hΩo (fun n => (hf_mem n).1) (fun n => (hf_mem n).2.1) with
    ⟨φ, l, hl_ne, hl_le, hlu⟩
  have hφ_diff : DifferentiableOn ℂ φ Ω :=
    hlu.differentiableOn (Eventually.of_forall fun n => (hf_mem n).1) hΩo
  have hφ_z₀ : φ z₀ = 0 := by
    have ht : Tendsto (fun n => f n z₀) l (𝓝 (φ z₀)) := hlu.tendsto_at hz₀
    have h0 : (fun n => f n z₀) = fun _ => 0 := funext fun n => (hf_mem n).2.2.2
    rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hφ_deriv : ‖deriv φ z₀‖ = M := by
    have hd_lu : TendstoLocallyUniformlyOn (fun n => deriv (f n)) (deriv φ) l Ω :=
      hlu.deriv (Eventually.of_forall fun n => (hf_mem n).1) hΩo
    have hd_t : Tendsto (fun n => ‖deriv (f n) z₀‖) l (𝓝 ‖deriv φ z₀‖) :=
      (hd_lu.tendsto_at hz₀).norm
    have hle : ∀ n, ‖deriv (f n) z₀‖ ≤ M := fun n => le_csSup hS_bdd ⟨f n, hf_mem n, rfl⟩
    have h_to_M : Tendsto (fun n => ‖deriv (f n) z₀‖) atTop (𝓝 M) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun n : ℕ => M - 1 / ((n : ℝ) + 1)) (h := fun _ => M) ?_ tendsto_const_nhds
        (fun n => (hf_gt n).le) hle
      have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub hinv
    exact tendsto_nhds_unique hd_t (h_to_M.mono_left hl_le)
  have hφ_deriv_ne : deriv φ z₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hφ_deriv
    linarith
  have hφ_inj : InjOn φ Ω :=
    hurwitz_injOn hΩo hΩconn (Eventually.of_forall fun n => (hf_mem n).1)
      (Eventually.of_forall fun n => (hf_mem n).2.2.1) hlu hz₀ hφ_deriv_ne
  -- φ maps Ω into ball 0 1 (using Open Mapping Theorem)
  have hφ_maps_cb : MapsTo φ Ω (closedBall 0 1) := by
    intro z hz
    have ht : Tendsto (fun n => f n z) l (𝓝 (φ z)) := hlu.tendsto_at hz
    exact isClosed_closedBall.mem_of_tendsto ht
      (Eventually.of_forall fun n => ball_subset_closedBall ((hf_mem n).2.1 hz))
  have hφ_maps : MapsTo φ Ω (ball 0 1) := by
    intro z hz
    have hle1 : ‖φ z‖ ≤ 1 := mem_closedBall_zero_iff.mp (hφ_maps_cb hz)
    rw [mem_ball_zero_iff]
    rcases lt_or_eq_of_le hle1 with hlt | heq
    · exact hlt
    · exfalso
      -- On a ball around z inside Ω, φ is analytic and nonconstant, so open
      rcases Metric.isOpen_iff.mp hΩo z hz with ⟨r, hr, hball⟩
      have h_an : AnalyticOnNhd ℂ φ (ball z r) :=
        (hφ_diff.mono hball).analyticOnNhd isOpen_ball
      have h_nc : ¬ (∀ w ∈ ball z r, φ w = φ z) := by
        intro hc
        have h1 : z + (r / 2 : ℂ) ∈ ball z r := by
          rw [mem_ball, dist_eq_norm]
          simp [abs_of_pos hr]
          linarith
        have h2 := hφ_inj (hball h1) hz (hc _ h1)
        have : (r / 2 : ℂ) = 0 := by linear_combination h2
        have : r / 2 = 0 := by exact_mod_cast this
        linarith
      -- Actually easier: Maximum Modulus Principle (eqOn_of_isPreconnected_of_isMaxOn_norm)
      have hmax : IsMaxOn (norm ∘ φ) Ω z := by
        intro w hw
        show ‖φ w‖ ≤ ‖φ z‖
        rw [heq]
        exact mem_closedBall_zero_iff.mp (hφ_maps_cb hw)
      have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hΩconn hΩo hφ_diff hz hmax
      have h0 : φ z₀ = φ z := hconst hz₀
      rw [hφ_z₀] at h0
      have : ‖φ z‖ = 0 := by rw [← h0, norm_zero]
      linarith
  -- Surjectivity: if w ∈ ball 0 1 \ φ '' Ω, construct g ∈ ℱ with ‖deriv g z₀‖ > M
  have hφ_surj : SurjOn φ Ω (ball 0 1) := by
    intro w hw
    by_contra hw_not
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hw_ne0 : w ≠ 0 := by
      intro h0
      subst h0
      exact hw_not ⟨z₀, hz₀, hφ_z₀⟩
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne0
    let T₁ : ℂ → ℂ := fun z => mobiusDisk w (φ z)
    have hT₁_diff : DifferentiableOn ℂ T₁ Ω :=
      (differentiableOn_mobiusDisk hw_lt).comp hφ_diff hφ_maps
    have hT₁_ne0 : 0 ∉ T₁ '' Ω := by
      rintro ⟨z, hz, h0⟩
      have hzw : φ z = w := by
        have h1 := mobiusDisk_invol hw_lt (mem_ball_zero_iff.mp (hφ_maps hz))
        rw [show mobiusDisk w (φ z) = 0 from h0, mobiusDisk_zero, neg_neg] at h1
        exact h1.symm
      exact hw_not ⟨z, hz, hzw⟩
    rcases Complex.exists_continuousOn_pow_eq hΩisc hΩo hT₁_diff.continuousOn hT₁_ne0 two_ne_zero
      with ⟨h, hh_cont, hh_sq⟩
    have hh_ne0 : ∀ z ∈ Ω, h z ≠ 0 := by
      intro z hz h0
      apply hT₁_ne0
      exact ⟨z, hz, by rw [← hh_sq z, h0]; norm_num⟩
    have hh_deriv : ∀ z ∈ Ω, HasDerivAt h (deriv T₁ z / (2 * h z)) z := by
      intro z hz
      have hT₁_at : HasDerivAt T₁ (deriv T₁ z) z :=
        (hT₁_diff.differentiableAt (hΩo.mem_nhds hz)).hasDerivAt
      have hsq_at : HasStrictDerivAt (fun u : ℂ => u ^ 2) (2 * h z) (h z) := by
        simpa using hasStrictDerivAt_pow 2 (h z)
      have hloc : HasStrictDerivAt (fun u => h u) (deriv T₁ z * (2 * h z)⁻¹) z := by
        have hne : 2 * h z ≠ 0 := mul_ne_zero two_ne_zero (hh_ne0 z hz)
        have hinv : HasStrictDerivAt (hsq_at.localInverse (fun u : ℂ => u ^ 2) (2 * h z) (h z) hne)
            (2 * h z)⁻¹ (T₁ z) := by
          simpa [hh_sq z] using hsq_at.to_localInverse (hf' := hne)
        have hev : h =ᶠ[𝓝 z] fun u => hsq_at.localInverse (fun v : ℂ => v ^ 2) (2 * h z) (h z) hne (T₁ u) := by
          filter_upwards [(hh_cont.continuousAt (hΩo.mem_nhds hz)).eventually
            (hsq_at.eventually_left_inverse (hf' := hne))] with u hu
          simpa [hh_sq u] using hu.symm
        have hcomp : HasStrictDerivAt
            (fun u => hsq_at.localInverse (fun v : ℂ => v ^ 2) (2 * h z) (h z) hne (T₁ u))
            ((2 * h z)⁻¹ * deriv T₁ z) z :=
          hinv.comp z ((hT₁_diff.analyticAt (hΩo.mem_nhds hz)).hasStrictDerivAt)
        simpa [mul_comm] using hcomp.congr_of_eventuallyEq hev.symm
      simpa [div_eq_mul_inv] using hloc.hasDerivAt
    have hh_diff : DifferentiableOn ℂ h Ω :=
      fun z hz => (hh_deriv z hz).differentiableAt.differentiableWithinAt
    have hh_maps : MapsTo h Ω (ball 0 1) := by
      intro z hz
      rw [mem_ball_zero_iff]
      have h1 : ‖h z‖ ^ 2 < 1 := by
        rw [← norm_pow, hh_sq z]
        exact mem_ball_zero_iff.mp (mobiusDisk_mem_ball hw_lt (mem_ball_zero_iff.mp (hφ_maps hz)))
      nlinarith [norm_nonneg (h z)]
    have hh_inj : InjOn h Ω := by
      intro z₁ hz₁ z₂ hz₂ heq
      have h1 : T₁ z₁ = T₁ z₂ := by rw [← hh_sq z₁, ← hh_sq z₂, heq]
      have h2 : φ z₁ = φ z₂ := injOn_mobiusDisk hw_lt (hφ_maps hz₁) (hφ_maps hz₂) h1
      exact hφ_inj hz₁ hz₂ h2
    set a : ℂ := h z₀
    have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp (hh_maps hz₀)
    have ha_sq : a ^ 2 = -w := by
      have := hh_sq z₀
      simpa [a, T₁, hφ_z₀, mobiusDisk_zero] using this
    have ha_norm_sq : ‖a‖ ^ 2 = ‖w‖ := by
      rw [← norm_pow, ha_sq, norm_neg]
    let g : ℂ → ℂ := fun z => mobiusDisk a (h z)
    have hg_mem : g ∈ ℱ := by
      refine ⟨(differentiableOn_mobiusDisk ha_lt).comp hh_diff hh_maps,
        fun z hz => mobiusDisk_mem_ball ha_lt (mem_ball_zero_iff.mp (hh_maps hz)),
        (injOn_mobiusDisk ha_lt).comp hh_inj hh_maps, ?_⟩
      simp [g, a, mobiusDisk_self]
    have hg_deriv : deriv g z₀ = deriv (mobiusDisk a) a * deriv h z₀ := by
      have hM : HasDerivAt (mobiusDisk a) (deriv (mobiusDisk a) a) (h z₀) := by
        have h1 := hasDerivAt_mobiusDisk ha_lt ha_lt
        rw [h1.deriv]; exact h1
      have hH : HasDerivAt h (deriv h z₀) z₀ := by
        have h1 := hh_deriv z₀ hz₀
        rw [h1.deriv]; exact h1
      exact (hM.comp z₀ hH).deriv
    have hT₁_deriv : deriv T₁ z₀ = deriv (mobiusDisk w) 0 * deriv φ z₀ := by
      have hφ_at : HasDerivAt φ (deriv φ z₀) z₀ :=
        (hφ_diff.differentiableAt (hΩo.mem_nhds hz₀)).hasDerivAt
      have h0_lt : ‖(0 : ℂ)‖ < 1 := by simp
      have hM_at : HasDerivAt (mobiusDisk w) (deriv (mobiusDisk w) 0) (φ z₀) := by
        rw [hφ_z₀]
        have h1 := hasDerivAt_mobiusDisk hw_lt h0_lt
        rw [h1.deriv]; exact h1
      exact (hM_at.comp z₀ hφ_at).deriv
    have hg_norm : ‖deriv g z₀‖ = ((1 + ‖w‖) / (2 * ‖a‖)) * M := by
      rw [hg_deriv, (hh_deriv z₀ hz₀).deriv, hT₁_deriv, deriv_mobiusDisk_self ha_lt,
        deriv_mobiusDisk_zero hw_lt]
      simp only [norm_mul, norm_div, norm_inv, hφ_deriv]
      have h1 : ‖(1 : ℂ) - (‖a‖ : ℂ) ^ 2‖ = 1 - ‖w‖ := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_of_nonneg (by nlinarith [ha_norm_sq]), ha_norm_sq]
      have h2 : ‖(1 : ℂ) - (‖w‖ : ℂ) ^ 2‖ = 1 - ‖w‖ ^ 2 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg w])]
      rw [h1, h2]
      have ha_pos : 0 < ‖a‖ := by nlinarith [norm_nonneg a]
      have h1w_pos : 0 < 1 - ‖w‖ := by linarith
      have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2norm, show h z₀ = a from rfl]
      field_simp [ha_pos.ne', h1w_pos.ne']
      ring
    have hgt : M < ‖deriv g z₀‖ := by
      rw [hg_norm]
      have ha_pos : 0 < ‖a‖ := by nlinarith [norm_nonneg a]
      have hfactor : 1 < (1 + ‖w‖) / (2 * ‖a‖) := by
        rw [one_lt_div (by positivity)]
        have : (1 - ‖a‖) ^ 2 > 0 := sq_pos_of_pos (by linarith)
        nlinarith [ha_norm_sq]
      nlinarith
    have hle : ‖deriv g z₀‖ ≤ M := le_csSup hS_bdd ⟨g, hg_mem, rfl⟩
    linarith
  exact ⟨φ, hφ_diff, ⟨hφ_maps, hφ_inj, hφ_surj⟩, hφ_z₀⟩

lemma deriv_ne_zero_of_injOn {U : Set ℂ} (hUo : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    deriv f z₀ ≠ 0 := by
  intro hderiv0
  let g : ℂ → ℂ := fun z => f z - f z₀
  have hg_an : AnalyticAt ℂ g z₀ := (hf.analyticAt (hUo.mem_nhds hz₀)).sub analyticAt_const
  have hg_ne : ¬ (∀ᶠ z in 𝓝 z₀, g z = 0) := by
    intro hev
    rw [Metric.eventually_nhds_iff] at hev
    rcases Metric.isOpen_iff.mp hUo z₀ hz₀ with ⟨r₁, hr₁, hball₁⟩
    rcases hev with ⟨r₂, hr₂, hr₂eq⟩
    set r := min r₁ r₂ / 2
    have hr : 0 < r := half_pos (lt_min hr₁ hr₂)
    have hmem : z₀ + (r : ℂ) ∈ U := hball₁ (by
      rw [mem_ball, dist_eq_norm]; simp [abs_of_pos hr]
      exact lt_of_lt_of_le (half_lt_self (lt_min hr₁ hr₂)) (min_le_left _ _))
    have h0 : g (z₀ + (r : ℂ)) = 0 := hr₂eq (by
      rw [dist_eq_norm]; simp [abs_of_pos hr]
      exact lt_of_lt_of_le (half_lt_self (lt_min hr₁ hr₂)) (min_le_right _ _))
    have heqz : z₀ + (r : ℂ) = z₀ := hinj hmem hz₀ (sub_eq_zero.mp h0)
    have : (r : ℂ) = 0 := by linear_combination heqz
    have : r = 0 := by exact_mod_cast this
    linarith
  rcases hg_an.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hg_ne with ⟨n, h, hh_an, hh_ne0, hfac⟩
  have hn_ge2 : 2 ≤ n := by
    rcases lt_or_ge n 2 with hlt | hge
    · exfalso
      interval_cases n
      · have h0 := hfac.self_of_nhds
        simp [g] at h0
        exact hh_ne0 h0.symm
      · have hd1 : HasDerivAt (fun z => (z - z₀) ^ 1 • h z) (h z₀) z₀ := by
          have h1 : HasDerivAt (fun z : ℂ => z - z₀) 1 z₀ := (hasDerivAt_id z₀).sub_const z₀
          have h2 : HasDerivAt h (deriv h z₀) z₀ := hh_an.differentiableAt.hasDerivAt
          simpa using h1.fun_mul h2
        have hdg : deriv g z₀ = 0 := by
          have : deriv g z₀ = deriv f z₀ := deriv_sub_const (f z₀)
          rw [this, hderiv0]
        have hfac_eq : g =ᶠ[𝓝 z₀] fun z => (z - z₀) ^ 1 • h z := hfac
        rw [hfac_eq.deriv_eq, hd1.deriv] at hdg
        exact hh_ne0 hdg
    · exact hge
  -- Find a small ball around z₀ where h is analytic, nonzero, and hfac holds
  have hev_all : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ g z = (z - z₀) ^ n * h z ∧ h z ≠ 0 ∧ AnalyticAt ℂ h z := by
    have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ U := hUo.mem_nhds hz₀
    have h2 : ∀ᶠ z in 𝓝 z₀, h z ≠ 0 := hh_an.continuousAt.eventually_ne hh_ne0
    have h3 : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ h z := hh_an.eventually_analyticAt
    filter_upwards [h1, hfac, h2, h3] with z hz1 hz2 hz3 hz4
    exact ⟨hz1, by simpa using hz2, hz3, hz4⟩
  rw [Metric.eventually_nhds_iff] at hev_all
  rcases hev_all with ⟨r, hr, hball⟩
  have hBsc : IsSimplyConnected (ball z₀ r) := by
    haveI := (convex_ball z₀ r).contractibleSpace (Metric.nonempty_ball.mpr hr)
    exact SimplyConnectedSpace.ofContractible _
  have hh_diff_B : DifferentiableOn ℂ h (ball z₀ r) :=
    fun z hz => (hball (mem_ball.mp hz)).2.2.2.differentiableAt.differentiableWithinAt
  have hh_ne0_B : 0 ∉ h '' ball z₀ r := by
    rintro ⟨z, hz, h0⟩
    exact (hball (mem_ball.mp hz)).2.2.1 h0
  rcases Complex.exists_continuousOn_pow_eq hBsc isOpen_ball hh_diff_B.continuousOn hh_ne0_B
    (by omega : n ≠ 0) with ⟨u, hu_cont, hu_pow⟩
  have hu_ne0 : u z₀ ≠ 0 := by
    intro h0
    have := hu_pow z₀
    rw [h0, zero_pow (by omega)] at this
    exact hh_ne0 this.symm
  have hu_diff : HasStrictDerivAt u (deriv h z₀ / (n * u z₀ ^ (n - 1))) z₀ := by
    have hp : HasStrictDerivAt (fun v : ℂ => v ^ n) (n * u z₀ ^ (n - 1)) (u z₀) :=
      hasStrictDerivAt_pow n (u z₀)
    have hne : (n : ℂ) * u z₀ ^ (n - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hu_ne0)
    have hinv : HasStrictDerivAt (hp.localInverse (fun v : ℂ => v ^ n) _ (u z₀) hne)
        ((n : ℂ) * u z₀ ^ (n - 1))⁻¹ (h z₀) := by
      simpa [hu_pow z₀] using hp.to_localInverse (hf' := hne)
    have hev : u =ᶠ[𝓝 z₀] fun z => hp.localInverse (fun v : ℂ => v ^ n) _ (u z₀) hne (h z) := by
      filter_upwards [(hu_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))).eventually
        (hp.eventually_left_inverse (hf' := hne))] with z hz
      simpa [hu_pow z] using hz.symm
    simpa [div_eq_mul_inv, mul_comm] using
      (hinv.comp z₀ hh_an.hasStrictDerivAt).congr_of_eventuallyEq hev.symm
  let w : ℂ → ℂ := fun z => (z - z₀) * u z
  have hw_deriv : HasStrictDerivAt w (u z₀) z₀ := by
    have h1 : HasStrictDerivAt (fun z : ℂ => z - z₀) 1 z₀ := (hasStrictDerivAt_id z₀).sub_const z₀
    simpa [w] using h1.fun_mul hu_diff
  have hw_nhds : w '' ball z₀ r ∈ 𝓝 (w z₀) := by
    rw [← hw_deriv.map_nhds_eq hu_ne0]
    exact Filter.image_mem_map (isOpen_ball.mem_nhds (mem_ball_self hr))
  rw [show w z₀ = 0 by simp [w]] at hw_nhds
  rcases Metric.mem_nhds_iff.mp hw_nhds with ⟨ε, hε, hεsub⟩
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hζ_pow : ζ ^ n = 1 := by
    rw [← Complex.exp_nat_mul]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel₀ _ hn0, Complex.exp_two_pi_mul_I]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hk1 : (k : ℂ) * (n : ℂ) = 1 := by
      have : (2 * Real.pi * Complex.I : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) * (n : ℂ) := by
        have := congrArg (· * (n : ℂ)) hk
        simpa [div_mul_cancel₀ _ hn0] using this
      have : (2 * Real.pi * Complex.I : ℂ) * (1 - (k : ℂ) * (n : ℂ)) = 0 := by
        linear_combination this
      rcases mul_eq_zero.mp this with h0 | h0
      · exact (hpi h0).elim
      · exact (sub_eq_zero.mp h0).symm
    have hk_int : k * (n : ℤ) = 1 := by exact_mod_cast hk1
    have hkn : (n : ℤ) ∣ 1 := ⟨k, by linarith⟩
    have := Int.le_of_dvd zero_lt_one hkn
    omega
  have hζ_norm : ‖ζ‖ = 1 := by
    have : 2 * Real.pi * Complex.I / (n : ℂ) = ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show ζ = Complex.exp (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) by exact congrArg Complex.exp this]
    exact Complex.norm_exp_ofReal_mul_I _
  have ht1 : ((ε / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
    exact half_lt_self hε
  have ht2 : ζ * ((ε / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, norm_mul, hζ_norm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hε).le]
    exact half_lt_self hε
  rcases hεsub ht1 with ⟨z₁, hz₁, hw₁⟩
  rcases hεsub ht2 with ⟨z₂, hz₂, hw₂⟩
  have hz_ne : z₁ ≠ z₂ := by
    intro heq
    rw [heq] at hw₁
    have h2 : ζ * ((ε / 2 : ℝ) : ℂ) = ((ε / 2 : ℝ) : ℂ) := hw₂.symm.trans hw₁
    have hε0 : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hε).ne'
    exact hζ_ne1 (mul_right_cancel₀ hε0 (by simpa using h2))
  have hg_eq : g z₁ = g z₂ := by
    have h1 : g z₁ = (w z₁) ^ n := by
      rw [(hball (mem_ball.mp hz₁)).2.1, ← hu_pow z₁]
      simp [w, mul_pow]
    have h2 : g z₂ = (w z₂) ^ n := by
      rw [(hball (mem_ball.mp hz₂)).2.1, ← hu_pow z₂]
      simp [w, mul_pow]
    rw [h1, h2, hw₁, hw₂, mul_pow, hζ_pow, one_mul]
  exact hz_ne (hinj (hball (mem_ball.mp hz₁)).1 (hball (mem_ball.mp hz₂)).1 (sub_left_inj.mp hg_eq))

lemma riemann_mapping_inv {Ω : Set ℂ} (hΩo : IsOpen Ω) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ Ω) (hφ_bij : Set.BijOn φ Ω (ball 0 1)) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) ∧ Set.BijOn ψ (ball 0 1) Ω ∧
      (∀ z ∈ Ω, ψ (φ z) = z) ∧ (∀ w ∈ ball 0 1, φ (ψ w) = w) ∧
      (∀ w ∈ ball 0 1, deriv ψ w ≠ 0) := by
  classical
  let ψ : ℂ → ℂ := fun w => if hw : w ∈ ball (0 : ℂ) 1 then (hφ_bij.2.2 hw).choose else 0
  have hψ_mem : ∀ w ∈ ball (0 : ℂ) 1, ψ w ∈ Ω := fun w hw => by
    simp only [ψ, hw, dite_true]
    exact (hφ_bij.2.2 hw).choose_spec.1
  have hφψ : ∀ w ∈ ball (0 : ℂ) 1, φ (ψ w) = w := fun w hw => by
    simp only [ψ, hw, dite_true]
    exact (hφ_bij.2.2 hw).choose_spec.2
  have hψφ : ∀ z ∈ Ω, ψ (φ z) = z := fun z hz => by
    have hw : φ z ∈ ball (0 : ℂ) 1 := hφ_bij.1 hz
    exact hφ_bij.2.1 (hψ_mem (φ z) hw) hz (hφψ (φ z) hw)
  have hψ_bij : Set.BijOn ψ (ball 0 1) Ω := by
    refine ⟨hψ_mem, fun w₁ hw₁ w₂ hw₂ h => ?_, fun z hz => ⟨φ z, hφ_bij.1 hz, hψφ z hz⟩⟩
    rw [← hφψ w₁ hw₁, ← hφψ w₂ hw₂, h]
  have hψ_deriv : ∀ w ∈ ball (0 : ℂ) 1, HasStrictDerivAt ψ (deriv φ (ψ w))⁻¹ w := by
    intro w hw
    set z := ψ w
    have hz : z ∈ Ω := hψ_mem w hw
    have hd_ne : deriv φ z ≠ 0 := deriv_ne_zero_of_injOn hΩo hφ_diff hφ_bij.2.1 hz
    have hφ_sd : HasStrictDerivAt φ (deriv φ z) z :=
      (hφ_diff.analyticAt (hΩo.mem_nhds hz)).hasStrictDerivAt
    have hφz : φ z = w := hφψ w hw
    have hinv : HasStrictDerivAt (hφ_sd.localInverse φ (deriv φ z) z hd_ne) (deriv φ z)⁻¹ w := by
      simpa [hφz] using hφ_sd.to_localInverse (hf' := hd_ne)
    have hev : ψ =ᶠ[𝓝 w] hφ_sd.localInverse φ (deriv φ z) z hd_ne := by
      have hsrc : {u | hφ_sd.localInverse φ (deriv φ z) z hd_ne (φ u) = u} ∩ Ω ∈ 𝓝 z :=
        Filter.inter_mem (hφ_sd.eventually_left_inverse (hf' := hd_ne)) (hΩo.mem_nhds hz)
      have htgt : φ '' ({u | hφ_sd.localInverse φ (deriv φ z) z hd_ne (φ u) = u} ∩ Ω) ∈ 𝓝 w := by
        rw [← hφz, ← hφ_sd.map_nhds_eq hd_ne]
        exact Filter.image_mem_map hsrc
      filter_upwards [htgt] with y hy
      rcases hy with ⟨u, ⟨hu_inv, huΩ⟩, rfl⟩
      rw [hψφ u huΩ]
      exact hu_inv.symm
    exact hinv.congr_of_eventuallyEq hev.symm
  refine ⟨ψ, fun w hw => (hψ_deriv w hw).hasDerivAt.differentiableAt.differentiableWithinAt,
    hψ_bij, hψφ, hφψ, fun w hw => ?_⟩
  rw [(hψ_deriv w hw).hasDerivAt.deriv]
  exact inv_ne_zero (deriv_ne_zero_of_injOn hΩo hφ_diff hφ_bij.2.1 (hψ_mem w hw))

-- Section 3: Complex Jacobian and Weak Bieberbach bound

lemma abs_det_complex_fderiv {f : ℂ → ℂ} {c z : ℂ} (hf : HasDerivAt f c z) :
    |(fderiv ℝ f z).det| = ‖c‖ ^ 2 := by
  have hfr : HasFDerivAt f ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ) z :=
    hf.hasFDerivAt.restrictScalars ℝ
  rw [hfr.fderiv]
  have hdet : LinearMap.det (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).toLinearMap) =
      ‖c‖ ^ 2 := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
      Complex.coe_basisOneI_repr, Complex.coe_basisOneI, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change (1 * c).re * (Complex.I * c).im - (Complex.I * c).re * (1 * c).im = c.re * c.re + c.im * c.im
    simp
  rw [ContinuousLinearMap.det, hdet, abs_of_nonneg (sq_nonneg ‖c‖)]

lemma circle_integral_neg_pow_eq_zero {T : ℂ → ℂ} (hT : DifferentiableOn ℂ T (ball 0 1))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∫ θ in Ioo (-Real.pi) Real.pi,
      Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) *
        T ((s : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) = 0 := by
  -- Change variable θ ↦ -θ on (-π, π), then relate to circleIntegral of w^(k-1) * T w
  have hper : Function.Periodic
      (fun θ : ℝ => Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
        T ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (2 * Real.pi) := by
    intro θ
    have h1 : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have h2 : Complex.exp ((k : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
      have : (k : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          (k : ℂ) * (θ : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
    dsimp only
    rw [h1, h2]
  have hneg : (∫ θ in Ioo (-Real.pi) Real.pi,
      Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) *
        T ((s : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))) =
      ∫ θ in Ioo (-Real.pi) Real.pi,
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
          T ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
      (f := fun θ : ℝ => Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
        T ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    simpa [neg_neg, Complex.ofReal_neg, mul_neg, neg_mul] using hcomp
  rw [hneg, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hshift : (∫ θ in (-Real.pi)..Real.pi,
      Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
        T ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
          T ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    have := hper.intervalIntegral_add_eq (-Real.pi) 0
    have hadd : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [hadd, zero_add] at this
    exact this
  rw [hshift]
  -- Now compare with circleIntegral (fun w => w^(k-1) * T w) 0 s = 0
  have hcb_sub : closedBall (0 : ℂ) s ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hs1
  have hdc : DiffContOnCl ℂ (fun w : ℂ => w ^ (k - 1) * T w) (ball 0 s) := by
    have hd : DifferentiableOn ℂ (fun w : ℂ => w ^ (k - 1) * T w) (closedBall 0 s) :=
      (differentiableOn_id.pow (k - 1)).mul (hT.mono hcb_sub)
    exact ⟨hd.mono ball_subset_closedBall, hd.continuousOn.mono closure_ball_subset_closedBall⟩
  have hci : (∮ w in C(0, s), w ^ (k - 1) * T w) = 0 := hdc.circleIntegral_eq_zero hs0.le
  rw [circleIntegral] at hci
  have hfactor : ∀ θ : ℝ,
      deriv (circleMap 0 s) θ • (circleMap 0 s θ ^ (k - 1) * T (circleMap 0 s θ)) =
        (Complex.I * (s : ℂ) ^ k) *
          (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
            T ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
    intro θ
    rw [deriv_circleMap, circleMap, zero_add, smul_eq_mul]
    have hpow : ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (k - 1) *
        ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (s : ℂ) ^ k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [← pow_succ, Nat.sub_add_cancel hk, mul_pow, ← Complex.exp_nat_mul]
      ring_nf
    calc (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
          (((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (k - 1) *
            T ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        = Complex.I * (((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (k - 1) *
            ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            T ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by ring
      _ = Complex.I * ((s : ℂ) ^ k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) *
            T ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by rw [hpow]
      _ = (Complex.I * (s : ℂ) ^ k) *
            (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
              T ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by ring
  simp_rw [hfactor] at hci
  rw [intervalIntegral.integral_const_mul] at hci
  have hc_ne : Complex.I * (s : ℂ) ^ k ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hs0.ne'))
  exact (mul_eq_zero.mp hci).resolve_left hc_ne

set_option maxHeartbeats 1600000 in
lemma weak_bieberbach {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (ball 0 1))
    (hf_inj : InjOn f (ball 0 1)) (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1) :
    ‖deriv (deriv f) 0 / 2‖ ≤ 6 := by
  -- Step 1: q(w) = dslope f 0 w is holomorphic and nonzero on ball 0 1, q(0) = 1
  let q : ℂ → ℂ := dslope f 0
  have hq_diff : DifferentiableOn ℂ q (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hf_diff
  have hq0 : q 0 = 1 := by simp [q, dslope_same, hf'0]
  have hq_ne0 : ∀ w ∈ ball (0 : ℂ) 1, q w ≠ 0 := by
    intro w hw
    by_cases h0 : w = 0
    · rw [h0, hq0]; exact one_ne_zero
    · rw [show q w = (f w - f 0) / (w - 0) by simp [q, dslope_of_ne _ h0, slope_def_field]]
      apply div_ne_zero
      · intro heq
        exact h0 (hf_inj hw (mem_ball_self zero_lt_one) (sub_eq_zero.mp heq))
      · simpa using h0
  -- Step 2: holomorphic square root u of w ↦ q (w^2) on ball 0 1 with u(0) = 1
  have hBsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
    have := (convex_ball (0 : ℂ) 1).contractibleSpace (Metric.nonempty_ball.mpr zero_lt_one)
    exact SimplyConnectedSpace.ofContractible _
  have hq2_diff : DifferentiableOn ℂ (fun w => q (w ^ 2)) (ball 0 1) :=
    hq_diff.comp (differentiableOn_id.pow 2) (fun w hw => by
      rw [mem_ball_zero_iff, norm_pow]
      have h1 := mem_ball_zero_iff.mp hw
      nlinarith [norm_nonneg w])
  have hq2_ne0 : 0 ∉ (fun w => q (w ^ 2)) '' ball (0 : ℂ) 1 := by
    rintro ⟨w, hw, h0⟩
    have hw2 : w ^ 2 ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow]; nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
    exact hq_ne0 (w ^ 2) hw2 h0
  rcases Complex.exists_continuousOn_pow_eq hBsc isOpen_ball hq2_diff.continuousOn hq2_ne0
    two_ne_zero with ⟨u₀, hu₀_cont, hu₀_sq⟩
  have hu₀_0 : u₀ 0 = 1 ∨ u₀ 0 = -1 := by
    have hsq : u₀ 0 ^ 2 = 1 := by simpa [hq0] using hu₀_sq 0
    exact sq_eq_one_iff.mp hsq
  let u : ℂ → ℂ := fun w => if u₀ 0 = 1 then u₀ w else -u₀ w
  have hu_cont : ContinuousOn u (ball 0 1) := by
    by_cases h1 : u₀ 0 = 1
    · simpa [u, h1] using hu₀_cont
    · simp only [u, h1, ite_false]; exact hu₀_cont.neg
  have hu_sq : ∀ w, u w ^ 2 = q (w ^ 2) := by
    intro w
    by_cases h1 : u₀ 0 = 1 <;> simp [u, h1, hu₀_sq w]
  have hu0 : u 0 = 1 := by
    rcases hu₀_0 with h1 | h1
    · simp [u, h1]
    · simp [u, h1]
  have hu_ne0 : ∀ w ∈ ball (0 : ℂ) 1, u w ≠ 0 := by
    intro w hw h0
    have hw2 : w ^ 2 ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow]; nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
    have := hu_sq w
    rw [h0, zero_pow two_ne_zero] at this
    exact hq_ne0 (w ^ 2) hw2 this.symm
  have hu_diff : DifferentiableOn ℂ u (ball 0 1) := by
    intro w hw
    have hp : HasStrictDerivAt (fun v : ℂ => v ^ 2) (2 * u w) (u w) := by
      simpa using hasStrictDerivAt_pow 2 (u w)
    have hne : 2 * u w ≠ 0 := mul_ne_zero two_ne_zero (hu_ne0 w hw)
    have hinv : HasStrictDerivAt (hp.localInverse (fun v : ℂ => v ^ 2) _ (u w) hne)
        (2 * u w)⁻¹ (q (w ^ 2)) := by
      simpa [hu_sq w] using hp.to_localInverse (hf' := hne)
    have hev : u =ᶠ[𝓝 w] fun z => hp.localInverse (fun v : ℂ => v ^ 2) _ (u w) hne (q (z ^ 2)) := by
      filter_upwards [(hu_cont.continuousAt (isOpen_ball.mem_nhds hw)).eventually
        (hp.eventually_left_inverse (hf' := hne))] with z hz
      simpa [hu_sq z] using hz.symm
    have hcomp : HasStrictDerivAt (fun z => hp.localInverse (fun v : ℂ => v ^ 2) _ (u w) hne (q (z ^ 2)))
        ((2 * u w)⁻¹ * deriv (fun z => q (z ^ 2)) w) w :=
      hinv.comp w (hq2_diff.analyticAt (isOpen_ball.mem_nhds hw)).hasStrictDerivAt
    exact (hcomp.congr_of_eventuallyEq hev.symm).hasDerivAt.differentiableAt.differentiableWithinAt
  -- u is even on ball 0 1
  have hu_even : ∀ w ∈ ball (0 : ℂ) 1, u (-w) = u w := by
    let p : ℂ → ℂ := fun w => u (-w) / u w
    have hp_cont : ContinuousOn p (ball 0 1) := by
      refine (hu_cont.comp continuousOn_neg (fun w hw => by simpa using hw)).div hu_cont hu_ne0
    have hp_val : ∀ w ∈ ball (0 : ℂ) 1, p w = 1 ∨ p w = -1 := by
      intro w hw
      apply sq_eq_one_iff.mp
      simp only [p, div_pow, hu_sq (-w), hu_sq w, neg_sq]
      exact div_self (by
        have hw2 : w ^ 2 ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_pow]; nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
        exact hq_ne0 (w ^ 2) hw2)
    have hconn : IsPreconnected (p '' ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).isPreconnected.image p hp_cont
    have h1mem : (1 : ℂ) ∈ p '' ball (0 : ℂ) 1 :=
      ⟨0, mem_ball_self zero_lt_one, by simp [p, hu0]⟩
    intro w hw
    have hpw : p w = 1 := by
      rcases hp_val w hw with h1 | hm1
      · exact h1
      · exfalso
        have hsub : p '' ball (0 : ℂ) 1 ⊆ ({1} : Set ℂ) ∪ {-1} := by
          rintro _ ⟨z, hz, rfl⟩; exact hp_val z hz
        have hdisj : Disjoint (Metric.ball (1 : ℂ) 1) (Metric.ball (-1 : ℂ) 1) := by
          rw [Set.disjoint_left]
          intro z hz1 hz2
          have d1 : ‖z - 1‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz1
          have d2 : ‖z - (-1)‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz2
          have : (2 : ℝ) = ‖(z - (-1)) - (z - 1)‖ := by
            have : (z - (-1)) - (z - 1) = 2 := by ring
            rw [this]; norm_num
          linarith [norm_sub_le (z - (-1)) (z - 1)]
        have hne1 : (p '' ball (0 : ℂ) 1 ∩ ball 1 1).Nonempty :=
          ⟨1, h1mem, mem_ball_self zero_lt_one⟩
        have hne2 : (p '' ball (0 : ℂ) 1 ∩ ball (-1) 1).Nonempty :=
          ⟨-1, ⟨w, hw, hm1⟩, mem_ball_self zero_lt_one⟩
        have hcov : p '' ball (0 : ℂ) 1 ⊆ ball 1 1 ∪ ball (-1) 1 := by
          intro z hz
          rcases hsub hz with rfl | rfl
          · left; exact mem_ball_self zero_lt_one
          · right; exact mem_ball_self zero_lt_one
        rcases hconn (ball 1 1) (ball (-1) 1) isOpen_ball isOpen_ball hcov hne1 hne2 with ⟨z, -, hz1, hz2⟩
        exact Set.disjoint_left.mp hdisj hz1 hz2
    exact (div_eq_one_iff_eq (hu_ne0 w hw)).mp hpw
  -- Step 3: F(w) = (u w)⁻¹ on ball 0 1, F(0) = 1, F'(0) = 0, F''(0)/2 = -a₂/2
  let F : ℂ → ℂ := fun w => (u w)⁻¹
  have hF_diff : DifferentiableOn ℂ F (ball 0 1) := hu_diff.inv hu_ne0
  have hF0 : F 0 = 1 := by simp [F, hu0]
  have hF_even : ∀ w ∈ ball (0 : ℂ) 1, F (-w) = F w := fun w hw => by simp [F, hu_even w hw]
  have hF'0 : deriv F 0 = 0 := by
    have h1 : HasDerivAt (fun w => F (-w)) (-deriv F 0) 0 := by
      have hF_at : HasDerivAt F (deriv F 0) (-0) := by
        simpa using (hF_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
      simpa [Function.comp_def] using hF_at.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
    have heq : (fun w => F (-w)) =ᶠ[𝓝 (0 : ℂ)] F := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw using hF_even w hw
    have h2 : -deriv F 0 = deriv F 0 := by rw [← h1.deriv, heq.deriv_eq]
    linear_combination -h2 / 2
  -- Compute deriv (deriv F) 0 = - deriv (deriv f) 0 / 2
  set a₂ : ℂ := deriv (deriv f) 0 / 2
  set b₁ : ℂ := -a₂ / 2
  have hq'0 : deriv q 0 = a₂ := by
    have hf_an : AnalyticAt ℂ f 0 := hf_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hps := hf_an.hasFPowerSeriesAt
    -- Directly: f w = w * q w on ball 0 1, differentiate twice at 0
    have heq_f : f =ᶠ[𝓝 (0 : ℂ)] fun w => w * q w := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w _
      by_cases h0 : w = 0
      · simp [h0, hf0]
      · simp [q, dslope_of_ne _ h0, slope_def_field, hf0, mul_div_cancel₀ _ h0]
    have hq_an : AnalyticAt ℂ q 0 := hq_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hd1 : deriv f =ᶠ[𝓝 (0 : ℂ)] fun w => q w + w * deriv q w := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw
      have hloc : f =ᶠ[𝓝 w] fun z => z * q z := by
        filter_upwards [isOpen_ball.mem_nhds hw] with z _
        by_cases h0 : z = 0
        · simp [h0, hf0]
        · simp [q, dslope_of_ne _ h0, slope_def_field, hf0, mul_div_cancel₀ _ h0]
      rw [hloc.deriv_eq]
      have hqw : HasDerivAt q (deriv q w) w := (hq_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      simpa using ((hasDerivAt_id w).fun_mul hqw).deriv
    rw [show a₂ = deriv (deriv f) 0 / 2 from rfl, hd1.deriv_eq]
    have hq0_at : HasDerivAt q (deriv q 0) 0 := hq_an.differentiableAt.hasDerivAt
    have hq'0_at : HasDerivAt (deriv q) (deriv (deriv q) 0) 0 := hq_an.deriv.differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (fun w => q w + w * deriv q w) (deriv q 0 + (1 * deriv q 0 + 0 * deriv (deriv q) 0)) 0 :=
      hq0_at.fun_add ((hasDerivAt_id 0).fun_mul hq'0_at)
    rw [hd2.deriv]
    ring
  have hF''0 : deriv (deriv F) 0 / 2 = b₁ := by
    -- F(w)^2 * q(w^2) = 1 on ball 0 1, differentiate twice at 0
    have heq1 : (fun w => F w ^ 2 * q (w ^ 2)) =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw
      rw [show F w ^ 2 = (u w ^ 2)⁻¹ by simp [F, inv_pow], hu_sq w]
      have hw2 : w ^ 2 ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_pow]; nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
      exact inv_mul_cancel₀ (hq_ne0 (w ^ 2) hw2)
    have hF_an : AnalyticAt ℂ F 0 := hF_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hq_an : AnalyticAt ℂ q 0 := hq_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hd1 : deriv (fun w => F w ^ 2 * q (w ^ 2)) =ᶠ[𝓝 (0 : ℂ)]
        fun w => 2 * F w * deriv F w * q (w ^ 2) + F w ^ 2 * (2 * w * deriv q (w ^ 2)) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw
      have hw2 : w ^ 2 ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_pow]; nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
      have hFw : HasDerivAt F (deriv F w) w := (hF_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have hqw2 : HasDerivAt q (deriv q (w ^ 2)) (w ^ 2) := (hq_diff.differentiableAt (isOpen_ball.mem_nhds hw2)).hasDerivAt
      have hsq : HasDerivAt (fun z : ℂ => z ^ 2) (2 * w) w := by simpa using hasDerivAt_pow 2 w
      have h1 : HasDerivAt (fun z => F z ^ 2) (2 * F w ^ 1 * deriv F w) w := hFw.pow 2
      have h2 : HasDerivAt (fun z => q (z ^ 2)) (deriv q (w ^ 2) * (2 * w)) w := hqw2.comp w hsq
      have hprod := h1.fun_mul h2
      rw [hprod.deriv]; ring
    have h0 : deriv (deriv (fun w => F w ^ 2 * q (w ^ 2))) 0 = 0 := by
      have : deriv (fun w => F w ^ 2 * q (w ^ 2)) =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℂ) := by
        filter_upwards [heq1.eventuallyEq_nhds] with w hw
        rw [hw.deriv_eq, deriv_const]
      rw [this.deriv_eq, deriv_const]
    rw [hd1.deriv_eq] at h0
    have hF0_at : HasDerivAt F (deriv F 0) 0 := hF_an.differentiableAt.hasDerivAt
    have hF'0_at : HasDerivAt (deriv F) (deriv (deriv F) 0) 0 := hF_an.deriv.differentiableAt.hasDerivAt
    have hq2_at : HasDerivAt (fun w => q (w ^ 2)) (deriv q 0 * (2 * 0)) 0 := by
      have hsq : HasDerivAt (fun z : ℂ => z ^ 2) (2 * (0 : ℂ)) 0 := by simpa using hasDerivAt_pow 2 (0 : ℂ)
      have hq0_sq : HasDerivAt q (deriv q 0) ((0 : ℂ) ^ 2) := by simpa using hq_an.differentiableAt.hasDerivAt
      simpa [Function.comp_def] using hq0_sq.comp (0 : ℂ) hsq
    have hq'2_at : HasDerivAt (fun w => deriv q (w ^ 2)) (deriv (deriv q) 0 * (2 * 0)) 0 := by
      have hsq : HasDerivAt (fun z : ℂ => z ^ 2) (2 * (0 : ℂ)) 0 := by simpa using hasDerivAt_pow 2 (0 : ℂ)
      have hq'0_sq : HasDerivAt (deriv q) (deriv (deriv q) 0) ((0 : ℂ) ^ 2) := by
        simpa using hq_an.deriv.differentiableAt.hasDerivAt
      simpa [Function.comp_def] using hq'0_sq.comp (0 : ℂ) hsq
    have ht1 : HasDerivAt (fun w => 2 * F w * deriv F w * q (w ^ 2))
        (((2 * deriv F 0) * deriv F 0 + 2 * F 0 * deriv (deriv F) 0) * q (0 ^ 2) +
          (2 * F 0 * deriv F 0) * (deriv q 0 * (2 * 0))) 0 :=
      (((hF0_at.const_mul 2).fun_mul hF'0_at).fun_mul hq2_at)
    have ht2 : HasDerivAt (fun w => F w ^ 2 * (2 * w * deriv q (w ^ 2)))
        ((2 * F 0 ^ 1 * deriv F 0) * (2 * 0 * deriv q (0 ^ 2)) +
          F 0 ^ 2 * ((2 * 1) * deriv q (0 ^ 2) + 2 * 0 * (deriv (deriv q) 0 * (2 * 0)))) 0 :=
      (hF0_at.pow 2).fun_mul (((hasDerivAt_id (0 : ℂ)).const_mul 2).fun_mul hq'2_at)
    rw [(ht1.fun_add ht2).deriv] at h0
    simp only [hF0, hF'0, hq0, hq'0, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero, zero_add,
      one_pow, mul_one, one_mul] at h0
    -- h0 : 2 * deriv (deriv F) 0 + 2 * a₂ = 0
    have : deriv (deriv F) 0 = -a₂ := by linear_combination h0 / 2
    rw [this]
  -- Step 4: Write F(w) = 1 + b₁ * w^2 + w^3 * R(w) with R differentiable on ball 0 1
  let F₁ : ℂ → ℂ := dslope F 0
  have hF₁_diff : DifferentiableOn ℂ F₁ (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hF_diff
  have hF₁0 : F₁ 0 = 0 := by simp [F₁, dslope_same, hF'0]
  let F₂ : ℂ → ℂ := dslope F₁ 0
  have hF₂_diff : DifferentiableOn ℂ F₂ (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hF₁_diff
  have hF₂0 : F₂ 0 = b₁ := by
    have heq : F =ᶠ[𝓝 (0 : ℂ)] fun w => 1 + w * F₁ w := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w _
      by_cases h0 : w = 0
      · simp [h0, hF0]
      · simp [F₁, dslope_of_ne _ h0, slope_def_field, hF0, mul_div_cancel₀ _ h0]
    have hd1 : deriv F =ᶠ[𝓝 (0 : ℂ)] fun w => F₁ w + w * deriv F₁ w := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw
      have hloc : F =ᶠ[𝓝 w] fun z => 1 + z * F₁ z := by
        filter_upwards [isOpen_ball.mem_nhds hw] with z _
        by_cases h0 : z = 0
        · simp [h0, hF0]
        · simp [F₁, dslope_of_ne _ h0, slope_def_field, hF0, mul_div_cancel₀ _ h0]
      rw [hloc.deriv_eq]
      have h1 : HasDerivAt F₁ (deriv F₁ w) w := (hF₁_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      simpa using ((hasDerivAt_const w (1 : ℂ)).fun_add ((hasDerivAt_id w).fun_mul h1)).deriv
    have hF₁_an : AnalyticAt ℂ F₁ 0 := hF₁_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hd2 : deriv (deriv F) 0 = 2 * deriv F₁ 0 := by
      rw [hd1.deriv_eq]
      have h1 := hF₁_an.differentiableAt.hasDerivAt
      have h2 := hF₁_an.deriv.differentiableAt.hasDerivAt
      simpa [two_mul] using (h1.fun_add ((hasDerivAt_id 0).fun_mul h2)).deriv
    rw [← hF''0, hd2]
    simp [F₂, dslope_same]
  let R : ℂ → ℂ := dslope F₂ 0
  have hR_diff : DifferentiableOn ℂ R (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hF₂_diff
  have hF_expand : ∀ w, F w = 1 + b₁ * w ^ 2 + w ^ 3 * R w := by
    intro w
    by_cases h0 : w = 0
    · simp [h0, hF0]
    · have h1 : F w = 1 + w * F₁ w := by
        simp [F₁, dslope_of_ne _ h0, slope_def_field, hF0, mul_div_cancel₀ _ h0]
      have h2 : F₁ w = w * F₂ w := by
        simp [F₂, dslope_of_ne _ h0, slope_def_field, hF₁0, mul_div_cancel₀ _ h0]
      have h3 : F₂ w = b₁ + w * R w := by
        simp [R, dslope_of_ne _ h0, slope_def_field, hF₂0, mul_div_cancel₀ _ h0]
      rw [h1, h2, h3]; ring
  -- Step 5: Define g(z) = z * F(z⁻¹) on {1 < ‖z‖} and check injectivity
  let g : ℂ → ℂ := fun z => z * F z⁻¹
  have hg_inj : InjOn g {z : ℂ | 1 < ‖z‖} := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hz₁_ne : z₁ ≠ 0 := by intro h; rw [Set.mem_ofPred_eq, h, norm_zero] at hz₁; linarith
    have hz₂_ne : z₂ ≠ 0 := by intro h; rw [Set.mem_ofPred_eq, h, norm_zero] at hz₂; linarith
    have hw₁ : z₁⁻¹ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hz₁
    have hw₂ : z₂⁻¹ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hz₂
    have hh_eq : z₁⁻¹ * u z₁⁻¹ = z₂⁻¹ * u z₂⁻¹ := by
      have h1 : g z₁ = (z₁⁻¹ * u z₁⁻¹)⁻¹ := by simp [g, F, inv_inv, mul_comm]
      have h2 : g z₂ = (z₂⁻¹ * u z₂⁻¹)⁻¹ := by simp [g, F, inv_inv, mul_comm]
      rw [h1, h2] at heq
      exact inv_injective heq
    have hf_eq : f ((z₁⁻¹) ^ 2) = f ((z₂⁻¹) ^ 2) := by
      have hsq : (z₁⁻¹ * u z₁⁻¹) ^ 2 = (z₂⁻¹ * u z₂⁻¹) ^ 2 := congrArg (· ^ 2) hh_eq
      have h1 : (z₁⁻¹ * u z₁⁻¹) ^ 2 = f ((z₁⁻¹) ^ 2) := by
        rw [mul_pow, hu_sq z₁⁻¹]
        have := sub_smul_dslope f 0 (z₁⁻¹ ^ 2)
        simp only [sub_zero, smul_eq_mul, hf0] at this
        exact this
      have h2 : (z₂⁻¹ * u z₂⁻¹) ^ 2 = f ((z₂⁻¹) ^ 2) := by
        rw [mul_pow, hu_sq z₂⁻¹]
        have := sub_smul_dslope f 0 (z₂⁻¹ ^ 2)
        simp only [sub_zero, smul_eq_mul, hf0] at this
        exact this
      rw [← h1, ← h2, hsq]
    have hsq_eq : (z₁⁻¹) ^ 2 = (z₂⁻¹) ^ 2 :=
      hf_inj (by rw [mem_ball_zero_iff, norm_pow]; nlinarith [mem_ball_zero_iff.mp hw₁, norm_nonneg z₁⁻¹])
        (by rw [mem_ball_zero_iff, norm_pow]; nlinarith [mem_ball_zero_iff.mp hw₂, norm_nonneg z₂⁻¹])
        hf_eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
    · exact inv_injective hpos
    · exfalso
      rw [hneg, hu_even z₂⁻¹ hw₂, neg_mul] at hh_eq
      have h0 : z₂⁻¹ * u z₂⁻¹ = 0 := by linear_combination -hh_eq / 2
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact inv_ne_zero hz₂_ne h1
      · exact hu_ne0 z₂⁻¹ hw₂ h2
  -- Derivative of g on {1 < ‖z‖}: g'(z) = 1 - b₁ * z⁻² + z⁻³ * S(z⁻¹)
  let S_fn : ℂ → ℂ := fun w => -2 * R w - w * deriv R w
  have hS_diff : DifferentiableOn ℂ S_fn (ball 0 1) := by
    have hR_an : AnalyticOnNhd ℂ R (ball 0 1) := hR_diff.analyticOnNhd isOpen_ball
    have hR'_diff : DifferentiableOn ℂ (deriv R) (ball 0 1) :=
      fun w hw => (hR_an w hw).deriv.differentiableAt.differentiableWithinAt
    exact (hR_diff.const_mul (-2)).sub (differentiableOn_id.mul hR'_diff)
  have hg_deriv : ∀ z : ℂ, 1 < ‖z‖ →
      HasDerivAt g (1 - b₁ * z⁻¹ ^ 2 + z⁻¹ ^ 3 * S_fn z⁻¹) z := by
    intro z hz
    have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
    have hw : z⁻¹ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hz
    have hR_at : HasDerivAt R (deriv R z⁻¹) z⁻¹ :=
      (hR_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hF_at : HasDerivAt F (2 * b₁ * z⁻¹ + (3 * z⁻¹ ^ 2 * R z⁻¹ + z⁻¹ ^ 3 * deriv R z⁻¹)) z⁻¹ := by
      have heq : F = fun w => 1 + b₁ * w ^ 2 + w ^ 3 * R w := funext hF_expand
      rw [heq]
      have h1 : HasDerivAt (fun w : ℂ => b₁ * w ^ 2) (b₁ * (2 * z⁻¹ ^ 1)) z⁻¹ :=
        (hasDerivAt_pow 2 z⁻¹).const_mul b₁
      have h2 : HasDerivAt (fun w : ℂ => w ^ 3 * R w) (3 * z⁻¹ ^ 2 * R z⁻¹ + z⁻¹ ^ 3 * deriv R z⁻¹) z⁻¹ :=
        (hasDerivAt_pow 3 z⁻¹).fun_mul hR_at
      exact (((hasDerivAt_const z⁻¹ (1 : ℂ)).fun_add h1).fun_add h2).congr_deriv (by ring)
    have hinv : HasDerivAt (fun t : ℂ => t⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz_ne
    have hcomp : HasDerivAt g (1 * F z⁻¹ + z * ((2 * b₁ * z⁻¹ + (3 * z⁻¹ ^ 2 * R z⁻¹ + z⁻¹ ^ 3 * deriv R z⁻¹)) * -(z ^ 2)⁻¹)) z :=
      (hasDerivAt_id z).fun_mul (hF_at.comp z hinv)
    refine hcomp.congr_deriv ?_
    rw [hF_expand z⁻¹]
    simp only [S_fn]
    field_simp [hz_ne]
    ring
  -- Step 6: Area comparison on annulus A_{r, R₀} for any r > 1 and large R₀ > r
  -- Bound R on closedBall 0 (1/2)
  have hR_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ closedBall (0 : ℂ) (1 / 2), ‖R w‖ ≤ C := by
    have hcomp : IsCompact (closedBall (0 : ℂ) (1 / 2)) := isCompact_closedBall 0 (1 / 2)
    have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num)
    rcases hcomp.exists_bound_of_continuousOn (hR_diff.continuousOn.mono hsub) with ⟨C, hC⟩
    exact ⟨max C 0, le_max_right _ _, fun w hw => (hC w hw).trans (le_max_left _ _)⟩
  rcases hR_bdd with ⟨C, hC0, hC_bd⟩
  -- For any r ∈ (1, 2) and any R₀ ≥ max 2 (M_r + 1)
  have hmain_r : ∀ r : ℝ, 1 < r → r < 2 →
      ‖b₁‖ ^ 2 * r⁻¹ ^ 2 - r ^ 2 ≤ 2 * ‖b₁‖ := by
    intro r hr1 hr2
    -- Bound ‖g z‖ on sphere 0 r
    have hsph_comp : IsCompact (sphere (0 : ℂ) r) := isCompact_sphere 0 r
    have hg_cont_sph : ContinuousOn g (sphere 0 r) := by
      intro z hz
      have hz1 : 1 < ‖z‖ := by rw [mem_sphere_zero_iff_norm.mp hz]; exact hr1
      exact (hg_deriv z hz1).continuousAt.continuousWithinAt
    rcases hsph_comp.exists_bound_of_continuousOn hg_cont_sph with ⟨M_r, hM_r⟩
    have hR_ineq : ∀ R₀ : ℝ, max (max 2 r) (max M_r 0 + 1) < R₀ →
        (R₀ ^ 2 - r ^ 2) + ‖b₁‖ ^ 2 * (r⁻¹ ^ 2 - R₀⁻¹ ^ 2) ≤
          (R₀ + ‖b₁‖ / R₀ + C / R₀ ^ 2) ^ 2 := by
      intro R₀ hR₀
      have hR₀_gt2 : 2 < R₀ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hR₀
      have hR₀_gtr : r < R₀ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hR₀
      have hR₀_gtMr : M_r < R₀ := by
        have := lt_of_le_of_lt (le_max_right _ _) hR₀
        linarith [le_max_left M_r 0]
      have hR₀_pos : 0 < R₀ := by linarith
      set B : ℝ := R₀ + ‖b₁‖ / R₀ + C / R₀ ^ 2
      have hB_pos : 0 < B := by positivity
      let A : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R₀}
      have hAo : IsOpen A :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have hAb : Bornology.IsBounded A :=
        isBounded_ball.subset fun z hz => by rw [mem_ball_zero_iff]; exact hz.2
      -- g(A) ⊆ closedBall 0 B by Maximum Modulus Principle
      have hg_maps : MapsTo g A (closedBall 0 B) := by
        have hcl_sub : closure A ⊆ {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R₀} := by
          refine closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩) ?_
          exact (isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const)
        have hfr_sub : frontier A ⊆ sphere 0 r ∪ sphere 0 R₀ := by
          intro z hz
          have h1 := hcl_sub hz.1
          have h2 : ¬ (r < ‖z‖ ∧ ‖z‖ < R₀) := fun h => hz.2 (hAo.interior_eq.symm ▸ h)
          by_cases heq : ‖z‖ = r
          · left; exact mem_sphere_zero_iff_norm.mpr heq
          · right
            rw [mem_sphere_zero_iff_norm]
            have hlt : r < ‖z‖ := lt_of_le_of_ne h1.1 (Ne.symm heq)
            have hge : R₀ ≤ ‖z‖ := not_lt.mp fun h => h2 ⟨hlt, h⟩
            exact le_antisymm h1.2 hge
        have hg_dc : DiffContOnCl ℂ g A := by
          refine ⟨fun z hz => (hg_deriv z (hr1.trans hz.1)).differentiableAt.differentiableWithinAt,
            fun z hz => (hg_deriv z (lt_of_lt_of_le hr1 (hcl_sub hz).1)).continuousAt.continuousWithinAt⟩
        have hfr_bd : ∀ z ∈ frontier A, ‖g z‖ ≤ B := by
          intro z hz
          rcases hfr_sub hz with hzr | hzR
          · have h1 : ‖g z‖ ≤ M_r := hM_r z hzr
            have : M_r ≤ B := by
              have : 0 ≤ ‖b₁‖ / R₀ + C / R₀ ^ 2 := by positivity
              linarith
            exact h1.trans this
          · have hzn : ‖z‖ = R₀ := mem_sphere_zero_iff_norm.mp hzR
            have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hzn; linarith
            have hzinv : z⁻¹ ∈ closedBall (0 : ℂ) (1 / 2) := by
              rw [mem_closedBall_zero_iff, norm_inv, hzn]
              rw [inv_le_comm₀ hR₀_pos (by norm_num)]
              linarith
            have hge : g z = z + b₁ * z⁻¹ + z⁻¹ ^ 2 * R z⁻¹ := by
              simp only [g, hF_expand z⁻¹]; field_simp [hz_ne]
            rw [hge]
            calc ‖z + b₁ * z⁻¹ + z⁻¹ ^ 2 * R z⁻¹‖
                ≤ ‖z + b₁ * z⁻¹‖ + ‖z⁻¹ ^ 2 * R z⁻¹‖ := norm_add_le _ _
              _ ≤ ‖z‖ + ‖b₁ * z⁻¹‖ + ‖z⁻¹ ^ 2 * R z⁻¹‖ := by linarith [norm_add_le z (b₁ * z⁻¹)]
              _ = R₀ + ‖b₁‖ / R₀ + ‖R z⁻¹‖ / R₀ ^ 2 := by
                  simp [norm_pow, norm_inv, hzn, div_eq_mul_inv, mul_comm]
              _ ≤ R₀ + ‖b₁‖ / R₀ + C / R₀ ^ 2 := by
                  gcongr; exact hC_bd z⁻¹ hzinv
        intro z hz
        rw [mem_closedBall_zero_iff]
        exact Complex.norm_le_of_forall_mem_frontier_norm_le hAb hg_dc hfr_bd (subset_closure hz)
      -- Area upper bound: volume (g '' A) ≤ volume (closedBall 0 B) = π B²
      have hvol_le : volume (g '' A) ≤ ENNReal.ofReal (Real.pi * B ^ 2) := by
        calc volume (g '' A) ≤ volume (closedBall (0 : ℂ) B) := measure_mono hg_maps.image_subset
          _ = ENNReal.ofReal B ^ 2 * ↑NNReal.pi := Complex.volume_closedBall 0 B
          _ = ENNReal.ofReal B ^ 2 * ENNReal.ofReal Real.pi := by
              congr 1; rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl
          _ = ENNReal.ofReal (Real.pi * B ^ 2) := by
              rw [← ENNReal.ofReal_pow hB_pos.le, ← ENNReal.ofReal_mul (sq_nonneg B), mul_comm]
      -- Area exact formula via Jacobian change of variables
      have hvol_eq : volume (g '' A) = ∫⁻ z in A, ENNReal.ofReal (‖deriv g z‖ ^ 2) := by
        have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
          hAo.measurableSet
          (fun z hz => ((hg_deriv z (hr1.trans hz.1)).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
          (hg_inj.mono fun z hz => hr1.trans hz.1) (fun _ => (1 : ENNReal))
        simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one] at hjac
        rw [hjac]
        refine setLIntegral_congr_fun hAo.measurableSet (fun z hz => ?_)
        rw [abs_det_complex_fderiv (hg_deriv z (hr1.trans hz.1)), (hg_deriv z (hr1.trans hz.1)).deriv]
      -- Lower bound via polar coordinates + 2-term orthogonality
      have hvol_ge : ENNReal.ofReal (Real.pi * (R₀ ^ 2 - r ^ 2) +
          Real.pi * ‖b₁‖ ^ 2 * (r⁻¹ ^ 2 - R₀⁻¹ ^ 2)) ≤ ∫⁻ z in A, ENNReal.ofReal (‖deriv g z‖ ^ 2) := by
        rw [← lintegral_indicator hAo.measurableSet]
        rw [← Complex.lintegral_comp_polarCoord_symm]
        -- Restrict to Ioo r R₀ ×ˢ Ioo (-π) π ⊆ polarCoord.target
        have hsub_t : Ioo r R₀ ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
          intro p hp
          exact ⟨lt_trans (by linarith) hp.1.1, hp.2⟩
        refine le_trans ?_ (lintegral_mono_set hsub_t)
        -- On Ioo r R₀ ×ˢ Ioo (-π) π, indicator is active
        have hcongr : (∫⁻ p in Ioo r R₀ ×ˢ Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal p.1 •
              (A.indicator (fun z => ENNReal.ofReal (‖deriv g z‖ ^ 2))) (Complex.polarCoord.symm p)) =
            ∫⁻ p in Ioo r R₀ ×ˢ Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal (p.1 * ‖deriv g (Complex.polarCoord.symm p)‖ ^ 2) := by
          refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) (fun p hp => ?_)
          have hp_pos : 0 < p.1 := lt_trans (by linarith) hp.1.1
          have hmem : Complex.polarCoord.symm p ∈ A := by
            rw [show A = {z | r < ‖z‖ ∧ ‖z‖ < R₀} from rfl, Set.mem_ofPred_eq,
              Complex.norm_polarCoord_symm, abs_of_pos hp_pos]
            exact hp.1
          rw [Set.indicator_of_mem hmem, smul_eq_mul, ENNReal.ofReal_mul hp_pos.le]
        rw [hcongr]
        -- Fubini on product measure
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
        · -- Inner integral over θ ∈ Ioo (-π) π
          have hinner : ∀ ρ ∈ Ioo r R₀,
              ENNReal.ofReal (2 * Real.pi * ρ * (1 + ‖b₁‖ ^ 2 * ρ⁻¹ ^ 4)) ≤
                ∫⁻ θ in Ioo (-Real.pi) Real.pi,
                  ENNReal.ofReal (ρ * ‖deriv g (Complex.polarCoord.symm (ρ, θ))‖ ^ 2) := by
            intro ρ hρ
            have hρ1 : 1 < ρ := hr1.trans hρ.1
            have hρ0 : 0 < ρ := by linarith
            have hs0 : 0 < ρ⁻¹ := inv_pos.mpr hρ0
            have hs1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
            -- Express deriv g (ρ e^{iθ}) = (1 - b₁ ρ⁻² e^{-2iθ}) + ρ⁻³ e^{-3iθ} S_fn (ρ⁻¹ e^{-iθ})
            let P : ℝ → ℂ := fun θ => 1 - b₁ * ((ρ : ℂ)⁻¹ ^ 2 * Complex.exp (-((2 : ℂ) * (θ : ℂ) * Complex.I)))
            let E : ℝ → ℂ := fun θ => (ρ : ℂ)⁻¹ ^ 3 * Complex.exp (-((3 : ℂ) * (θ : ℂ) * Complex.I)) *
                S_fn ((ρ⁻¹ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))
            have hsplit : ∀ θ : ℝ, deriv g (Complex.polarCoord.symm (ρ, θ)) = P θ + E θ := by
              intro θ
              have hpc : Complex.polarCoord.symm (ρ, θ) = (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
                rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
                simp
              have hzn : 1 < ‖Complex.polarCoord.symm (ρ, θ)‖ := by
                rw [Complex.norm_polarCoord_symm, abs_of_pos hρ0]; exact hρ1
              rw [(hg_deriv _ hzn).deriv, hpc]
              have hinv_pc : ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
                  (ρ : ℂ)⁻¹ * Complex.exp (-((θ : ℂ) * Complex.I)) := by
                rw [mul_inv, Complex.exp_neg]
              rw [hinv_pc]
              have hexp2 : Complex.exp (-((θ : ℂ) * Complex.I)) ^ 2 =
                  Complex.exp (-((2 : ℂ) * (θ : ℂ) * Complex.I)) := by
                rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
              have hexp3 : Complex.exp (-((θ : ℂ) * Complex.I)) ^ 3 =
                  Complex.exp (-((3 : ℂ) * (θ : ℂ) * Complex.I)) := by
                rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
              simp only [P, E, mul_pow, hexp2, hexp3]
            have hpoint : ∀ θ : ℝ,
                ‖P θ‖ ^ 2 + 2 * (conj (P θ) * E θ).re ≤ ‖deriv g (Complex.polarCoord.symm (ρ, θ))‖ ^ 2 := by
              intro θ
              rw [hsplit θ]
              have hsq : ‖P θ + E θ‖ ^ 2 = ‖P θ‖ ^ 2 + ‖E θ‖ ^ 2 + 2 * (conj (P θ) * E θ).re := by
                simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.mul_re,
                  Complex.conj_re, Complex.conj_im]
                ring
              linarith [sq_nonneg ‖E θ‖]
            -- Continuity on closed interval [-π, π] for integrability
            have hS_cont : Continuous (fun θ : ℝ => S_fn ((ρ⁻¹ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))) := by
              refine hS_diff.continuousOn.comp_continuous (by fun_prop) (fun θ => ?_)
              rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
              have : ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
                rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
                exact Complex.norm_exp_ofReal_mul_I (-θ)
              rw [this, mul_one]; exact hs1
            have hP_cont : Continuous P := by fun_prop
            have hE_cont : Continuous E :=
              (continuous_const.mul (by fun_prop : Continuous (fun θ : ℝ => Complex.exp (-((3 : ℂ) * (θ : ℂ) * Complex.I))))).mul hS_cont
            have hdg_cont : Continuous (fun θ : ℝ => ‖deriv g (Complex.polarCoord.symm (ρ, θ))‖ ^ 2) := by
              have : (fun θ : ℝ => ‖deriv g (Complex.polarCoord.symm (ρ, θ))‖ ^ 2) =
                  fun θ => ‖P θ + E θ‖ ^ 2 := funext fun θ => by rw [hsplit θ]
              rw [this]; fun_prop
            -- Convert lintegral to Bochner integral
            have hint_dg : IntegrableOn (fun θ => ρ * ‖deriv g (Complex.polarCoord.symm (ρ, θ))‖ ^ 2)
                (Ioo (-Real.pi) Real.pi) :=
              (continuous_const.mul hdg_cont).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
            rw [← ofReal_integral_eq_lintegral_ofReal hint_dg
              (Eventually.of_forall fun θ => mul_nonneg hρ0.le (sq_nonneg _))]
            apply ENNReal.ofReal_le_ofReal
            rw [MeasureTheory.integral_const_mul]
            have hint_lb : IntegrableOn (fun θ => ‖P θ‖ ^ 2 + 2 * (conj (P θ) * E θ).re)
                (Ioo (-Real.pi) Real.pi) :=
              (by fun_prop : Continuous (fun θ => ‖P θ‖ ^ 2 + 2 * (conj (P θ) * E θ).re)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
            have hle_int : (∫ θ in Ioo (-Real.pi) Real.pi, (‖P θ‖ ^ 2 + 2 * (conj (P θ) * E θ).re)) ≤
                ∫ θ in Ioo (-Real.pi) Real.pi, ‖deriv g (Complex.polarCoord.symm (ρ, θ))‖ ^ 2 :=
              MeasureTheory.setIntegral_mono_on hint_lb
                (hdg_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
                measurableSet_Ioo (fun θ _ => hpoint θ)
            -- Compute ∫ ‖P θ‖² = 2π (1 + ‖b₁‖² ρ⁻⁴) and ∫ conj(P θ) * E θ = 0
            have hP_int : (∫ θ in Ioo (-Real.pi) Real.pi, ‖P θ‖ ^ 2) =
                2 * Real.pi * (1 + ‖b₁‖ ^ 2 * ρ⁻¹ ^ 4) := by
              have hP_sq : ∀ θ : ℝ, ‖P θ‖ ^ 2 = (1 + ‖b₁‖ ^ 2 * ρ⁻¹ ^ 4) -
                  2 * (b₁ * (ρ : ℂ)⁻¹ ^ 2 * Complex.exp (-((2 : ℂ) * (θ : ℂ) * Complex.I))).re := by
                intro θ
                simp only [P, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one]
                have hexp : ‖Complex.exp (-((2 : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 := by
                  rw [show -((2 : ℂ) * (θ : ℂ) * Complex.I) = (((-2 * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring]
                  exact Complex.norm_exp_ofReal_mul_I (-2 * θ)
                have hns : Complex.normSq (b₁ * ((ρ : ℂ)⁻¹ ^ 2 * Complex.exp (-((2 : ℂ) * (θ : ℂ) * Complex.I)))) =
                    ‖b₁‖ ^ 2 * ρ⁻¹ ^ 4 := by
                  rw [Complex.normSq_eq_norm_sq, norm_mul, norm_mul, norm_pow, norm_inv,
                    Complex.norm_real, Real.norm_of_nonneg hρ0.le, hexp, mul_one, mul_pow, ← pow_mul]
                rw [hns]
                have hre1 : (1 * (starRingEnd ℂ) (b₁ * ((ρ : ℂ)⁻¹ ^ 2 * Complex.exp (-((2 : ℂ) * (θ : ℂ) * Complex.I))))).re =
                    (b₁ * (ρ : ℂ)⁻¹ ^ 2 * Complex.exp (-((2 : ℂ) * (θ : ℂ) * Complex.I))).re := by
                  rw [one_mul, Complex.conj_re, ← mul_assoc]
                rw [hre1, Complex.normSq_eq_norm_sq]
                try ring
              simp_rw [hP_sq]
              have hc_int : IntegrableOn (fun _ : ℝ => 1 + ‖b₁‖ ^ 2 * ρ⁻¹ ^ 4) (Ioo (-Real.pi) Real.pi) :=
                integrableOn_const (by simp [Real.volume_Ioo])
              have hosc_int : IntegrableOn
                  (fun θ : ℝ => 2 * (b₁ * (ρ : ℂ)⁻¹ ^ 2 * Complex.exp (-((2 : ℂ) * (θ : ℂ) * Complex.I))).re)
                  (Ioo (-Real.pi) Real.pi) :=
                (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
              rw [MeasureTheory.integral_sub hc_int hosc_int, MeasureTheory.setIntegral_const,
                Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),
                smul_eq_mul]
              have hosc0 : (∫ θ in Ioo (-Real.pi) Real.pi,
                  2 * (b₁ * (ρ : ℂ)⁻¹ ^ 2 * Complex.exp (-((2 : ℂ) * (θ : ℂ) * Complex.I))).re) = 0 := by
                rw [MeasureTheory.integral_const_mul]
                have hre : (∫ θ in Ioo (-Real.pi) Real.pi,
                    (b₁ * (ρ : ℂ)⁻¹ ^ 2 * Complex.exp (-((2 : ℂ) * (θ : ℂ) * Complex.I))).re) =
                    (∫ θ in Ioo (-Real.pi) Real.pi,
                      b₁ * (ρ : ℂ)⁻¹ ^ 2 * Complex.exp (-((2 : ℂ) * (θ : ℂ) * Complex.I))).re :=
                  Complex.reCLM.integral_comp_comm
                    ((by fun_prop : Continuous (fun θ : ℝ => b₁ * (ρ : ℂ)⁻¹ ^ 2 *
                      Complex.exp (-((2 : ℂ) * (θ : ℂ) * Complex.I)))).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
                rw [hre, MeasureTheory.integral_const_mul]
                have hexp0 : (∫ θ in Ioo (-Real.pi) Real.pi,
                    Complex.exp (-((2 : ℂ) * (θ : ℂ) * Complex.I))) = 0 := by
                  simpa using circle_integral_neg_pow_eq_zero (T := fun _ => (1 : ℂ))
                    (differentiableOn_const (1 : ℂ)) hs0 hs1 (k := 2) (by omega)
                rw [hexp0, mul_zero, Complex.zero_re, mul_zero]
              rw [hosc0, sub_zero]
              ring
            have hcross0 : (∫ θ in Ioo (-Real.pi) Real.pi, 2 * (conj (P θ) * E θ).re) = 0 := by
              rw [MeasureTheory.integral_const_mul]
              have hre : (∫ θ in Ioo (-Real.pi) Real.pi, (conj (P θ) * E θ).re) =
                  (∫ θ in Ioo (-Real.pi) Real.pi, conj (P θ) * E θ).re :=
                Complex.reCLM.integral_comp_comm
                  (((Complex.continuous_conj.comp hP_cont).mul hE_cont).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
              rw [hre]
              have hCE : ∀ θ : ℝ, conj (P θ) * E θ =
                  (ρ : ℂ)⁻¹ ^ 3 * (Complex.exp (-((3 : ℂ) * (θ : ℂ) * Complex.I)) *
                    S_fn ((ρ⁻¹ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))) -
                  (conj b₁ * (ρ : ℂ)⁻¹ ^ 5) * (Complex.exp (-((1 : ℂ) * (θ : ℂ) * Complex.I)) *
                    S_fn ((ρ⁻¹ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))) := by
                intro θ
                have hconj_exp : conj (Complex.exp (-((2 : ℂ) * (θ : ℂ) * Complex.I))) =
                    Complex.exp ((2 : ℂ) * (θ : ℂ) * Complex.I) := by
                  rw [← Complex.exp_conj]; congr 1
                  simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
                have hexp_mul : Complex.exp ((2 : ℂ) * (θ : ℂ) * Complex.I) *
                    Complex.exp (-((3 : ℂ) * (θ : ℂ) * Complex.I)) =
                    Complex.exp (-((1 : ℂ) * (θ : ℂ) * Complex.I)) := by
                  rw [← Complex.exp_add]; congr 1; ring
                simp only [P, E, map_sub, map_one, map_mul, map_pow, map_inv₀, Complex.conj_ofReal,
                  hconj_exp]
                calc (1 - conj b₁ * ((ρ : ℂ)⁻¹ ^ 2 * Complex.exp ((2 : ℂ) * (θ : ℂ) * Complex.I))) *
                      ((ρ : ℂ)⁻¹ ^ 3 * Complex.exp (-((3 : ℂ) * (θ : ℂ) * Complex.I)) *
                        S_fn ((ρ⁻¹ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))))
                    = (ρ : ℂ)⁻¹ ^ 3 * (Complex.exp (-((3 : ℂ) * (θ : ℂ) * Complex.I)) *
                        S_fn ((ρ⁻¹ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))) -
                      (conj b₁ * (ρ : ℂ)⁻¹ ^ 5) *
                        ((Complex.exp ((2 : ℂ) * (θ : ℂ) * Complex.I) *
                          Complex.exp (-((3 : ℂ) * (θ : ℂ) * Complex.I))) *
                          S_fn ((ρ⁻¹ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))) := by ring
                  _ = _ := by rw [hexp_mul]
              simp_rw [hCE]
              have hi1 : IntegrableOn
                  (fun θ : ℝ => (ρ : ℂ)⁻¹ ^ 3 * (Complex.exp (-((3 : ℂ) * (θ : ℂ) * Complex.I)) *
                    S_fn ((ρ⁻¹ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))))
                  (Ioo (-Real.pi) Real.pi) :=
                (continuous_const.mul ((by fun_prop : Continuous _).mul hS_cont)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
              have hi2 : IntegrableOn
                  (fun θ : ℝ => (conj b₁ * (ρ : ℂ)⁻¹ ^ 5) * (Complex.exp (-((1 : ℂ) * (θ : ℂ) * Complex.I)) *
                    S_fn ((ρ⁻¹ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))))
                  (Ioo (-Real.pi) Real.pi) :=
                (continuous_const.mul ((by fun_prop : Continuous _).mul hS_cont)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
              rw [MeasureTheory.integral_sub hi1 hi2, MeasureTheory.integral_const_mul,
                MeasureTheory.integral_const_mul]
              have hz3 : (∫ θ in Ioo (-Real.pi) Real.pi,
                  Complex.exp (-((3 : ℂ) * (θ : ℂ) * Complex.I)) *
                    S_fn ((ρ⁻¹ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))) = 0 := by
                simpa using circle_integral_neg_pow_eq_zero hS_diff hs0 hs1 (k := 3) (by omega)
              have hz1 : (∫ θ in Ioo (-Real.pi) Real.pi,
                  Complex.exp (-((1 : ℂ) * (θ : ℂ) * Complex.I)) *
                    S_fn ((ρ⁻¹ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))) = 0 := by
                simpa using circle_integral_neg_pow_eq_zero hS_diff hs0 hs1 (k := 1) (by omega)
              rw [hz3, hz1, mul_zero, mul_zero, sub_self, Complex.zero_re, mul_zero]
            have hsum_int : (∫ θ in Ioo (-Real.pi) Real.pi, (‖P θ‖ ^ 2 + 2 * (conj (P θ) * E θ).re)) =
                2 * Real.pi * (1 + ‖b₁‖ ^ 2 * ρ⁻¹ ^ 4) := by
              rw [MeasureTheory.integral_add
                ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
                ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self),
                hP_int, hcross0, add_zero]
            rw [hsum_int] at hle_int
            calc 2 * Real.pi * ρ * (1 + ‖b₁‖ ^ 2 * ρ⁻¹ ^ 4)
                = ρ * (2 * Real.pi * (1 + ‖b₁‖ ^ 2 * ρ⁻¹ ^ 4)) := by ring
              _ ≤ ρ * ∫ θ in Ioo (-Real.pi) Real.pi, ‖deriv g (Complex.polarCoord.symm (ρ, θ))‖ ^ 2 :=
                  mul_le_mul_of_nonneg_left hle_int hρ0.le
          calc ENNReal.ofReal (Real.pi * (R₀ ^ 2 - r ^ 2) +
                Real.pi * ‖b₁‖ ^ 2 * (r⁻¹ ^ 2 - R₀⁻¹ ^ 2))
              = ∫⁻ ρ in Ioo r R₀, ENNReal.ofReal (2 * Real.pi * ρ * (1 + ‖b₁‖ ^ 2 * ρ⁻¹ ^ 4)) := by
                have hcont : ContinuousOn (fun ρ : ℝ => 2 * Real.pi * ρ * (1 + ‖b₁‖ ^ 2 * ρ⁻¹ ^ 4)) (Icc r R₀) :=
                  (continuousOn_const.mul continuousOn_id).mul
                    (continuousOn_const.add (continuousOn_const.mul ((continuousOn_inv₀.mono fun ρ hρ => by
                      have : 1 < ρ := hr1.trans_le hρ.1
                      intro h0; rw [mem_singleton_iff] at h0; linarith).pow 4)))
                rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
                  (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ => by
                    have : 0 < ρ := by linarith [hρ.1]
                    positivity)]
                congr 1
                rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
                  ← intervalIntegral.integral_of_le hR₀_gtr.le]
                have hFTC : ∀ ρ ∈ uIcc r R₀, HasDerivAt
                    (fun t : ℝ => Real.pi * t ^ 2 - Real.pi * ‖b₁‖ ^ 2 * t⁻¹ ^ 2)
                    (2 * Real.pi * ρ * (1 + ‖b₁‖ ^ 2 * ρ⁻¹ ^ 4)) ρ := by
                  intro ρ hρ
                  have hρ_pos : 0 < ρ := by
                    rw [Set.uIcc_of_le hR₀_gtr.le] at hρ; linarith [hρ.1]
                  have h1 : HasDerivAt (fun t : ℝ => Real.pi * t ^ 2) (Real.pi * (2 * ρ ^ 1)) ρ :=
                    (hasDerivAt_pow 2 ρ).const_mul Real.pi
                  have h2 : HasDerivAt (fun t : ℝ => t⁻¹ ^ 2) (2 * ρ⁻¹ ^ 1 * -(ρ ^ 2)⁻¹) ρ :=
                    (hasDerivAt_inv hρ_pos.ne').pow 2
                  exact (h1.fun_sub (h2.const_mul (Real.pi * ‖b₁‖ ^ 2))).congr_deriv (by
                    field_simp [hρ_pos.ne']; ring)
                rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFTC
                  (hcont.intervalIntegrable_of_Icc hR₀_gtr.le)]
                ring
            _ ≤ ∫⁻ ρ in Ioo r R₀, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
                  ENNReal.ofReal (ρ * ‖deriv g (Complex.polarCoord.symm (ρ, θ))‖ ^ 2) :=
                lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo hinner)
        · -- AEMeasurable for Tonelli
          rw [Measure.prod_restrict]
          refine (ContinuousOn.aemeasurable ?_ (measurableSet_Ioo.prod measurableSet_Ioo))
          intro p hp
          have hp1 : 1 < p.1 := hr1.trans hp.1.1
          have hzn : 1 < ‖Complex.polarCoord.symm p‖ := by
            rw [Complex.norm_polarCoord_symm, abs_of_pos (by linarith)]; exact hp1
          have hpc_cont : Continuous (fun q : ℝ × ℝ => Complex.polarCoord.symm q) := by
            simp_rw [Complex.polarCoord_symm_apply]; fun_prop
          have hdg_eq : (fun q : ℝ × ℝ => deriv g (Complex.polarCoord.symm q)) =ᶠ[𝓝 p]
              fun q => (1 - b₁ * (Complex.polarCoord.symm q)⁻¹ ^ 2 +
                (Complex.polarCoord.symm q)⁻¹ ^ 3 * S_fn (Complex.polarCoord.symm q)⁻¹) := by
            have hopen : IsOpen {q : ℝ × ℝ | 1 < ‖Complex.polarCoord.symm q‖} :=
              isOpen_lt continuous_const (continuous_norm.comp hpc_cont)
            filter_upwards [hopen.mem_nhds hzn] with q hq
            exact (hg_deriv _ hq).deriv
          have hcont_at : ContinuousAt (fun q : ℝ × ℝ => ENNReal.ofReal (q.1 * ‖deriv g (Complex.polarCoord.symm q)‖ ^ 2)) p := by
            have h1 : ContinuousAt (fun q : ℝ × ℝ => deriv g (Complex.polarCoord.symm q)) p := by
              rw [continuousAt_congr hdg_eq]
              have hz_ne : Complex.polarCoord.symm p ≠ 0 := by
                intro h; rw [h, norm_zero] at hzn; linarith
              have hw : (Complex.polarCoord.symm p)⁻¹ ∈ ball (0 : ℂ) 1 := by
                rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hzn
              have hS_at : ContinuousAt S_fn (Complex.polarCoord.symm p)⁻¹ :=
                hS_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hw)
              have hinv_at : ContinuousAt (fun q : ℝ × ℝ => (Complex.polarCoord.symm q)⁻¹) p :=
                (hpc_cont.continuousAt).inv₀ hz_ne
              exact ((continuousAt_const.sub (continuousAt_const.mul (hinv_at.pow 2))).add
                ((hinv_at.pow 3).mul (ContinuousAt.comp (f := fun q : ℝ × ℝ => (Complex.polarCoord.symm q)⁻¹) hS_at hinv_at)))
            exact ENNReal.continuous_ofReal.continuousAt.comp
              (continuous_fst.continuousAt.mul (h1.norm.pow 2))
          exact hcont_at.continuousWithinAt
      have hcomb := (hvol_ge.trans_eq hvol_eq.symm).trans hvol_le
      have hcomb_real := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      nlinarith
    -- Take R₀ → ∞ in hR_ineq
    have hdiff : ∀ R₀ : ℝ, max (max 2 r) (max M_r 0 + 1) < R₀ →
        ‖b₁‖ ^ 2 * r⁻¹ ^ 2 - r ^ 2 ≤
          2 * ‖b₁‖ + (2 * C + ‖b₁‖ ^ 2) / R₀ + (‖b₁‖ ^ 2 + 2 * ‖b₁‖ * C) / R₀ ^ 2 +
          C ^ 2 / R₀ ^ 4 + ‖b₁‖ ^ 2 / R₀ ^ 2 := by
      intro R₀ hR₀
      have hR₀_pos : 0 < R₀ := by
        have := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hR₀; linarith
      have h1 := hR_ineq R₀ hR₀
      have h2 : (R₀ + ‖b₁‖ / R₀ + C / R₀ ^ 2) ^ 2 =
          R₀ ^ 2 + 2 * ‖b₁‖ + 2 * C / R₀ + ‖b₁‖ ^ 2 / R₀ ^ 2 +
            2 * ‖b₁‖ * C / R₀ ^ 3 + C ^ 2 / R₀ ^ 4 := by
        field_simp [hR₀_pos.ne']; ring
      have h3 : 2 * ‖b₁‖ * C / R₀ ^ 3 ≤ 2 * ‖b₁‖ * C / R₀ ^ 2 := by
        have hR1 : 1 ≤ R₀ := by
          have := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hR₀; linarith
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        nlinarith
      have h4 : 0 ≤ ‖b₁‖ ^ 2 / R₀ := by positivity
      have h5 : ‖b₁‖ ^ 2 * R₀⁻¹ ^ 2 = ‖b₁‖ ^ 2 / R₀ ^ 2 := by rw [inv_pow, div_eq_mul_inv]
      have hadd1 : (2 * C + ‖b₁‖ ^ 2) / R₀ = 2 * C / R₀ + ‖b₁‖ ^ 2 / R₀ := add_div _ _ _
      have hadd2 : (‖b₁‖ ^ 2 + 2 * ‖b₁‖ * C) / R₀ ^ 2 = ‖b₁‖ ^ 2 / R₀ ^ 2 + 2 * ‖b₁‖ * C / R₀ ^ 2 := add_div _ _ _
      rw [mul_sub] at h1
      linarith
    have htend : Tendsto (fun R₀ : ℝ =>
        2 * ‖b₁‖ + (2 * C + ‖b₁‖ ^ 2) / R₀ + (‖b₁‖ ^ 2 + 2 * ‖b₁‖ * C) / R₀ ^ 2 +
          C ^ 2 / R₀ ^ 4 + ‖b₁‖ ^ 2 / R₀ ^ 2) atTop (𝓝 (2 * ‖b₁‖)) := by
      have h0 : Tendsto (fun R₀ : ℝ => R₀⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have h1 : Tendsto (fun R₀ : ℝ => (2 * C + ‖b₁‖ ^ 2) / R₀) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using h0.const_mul (2 * C + ‖b₁‖ ^ 2)
      have h2 : Tendsto (fun R₀ : ℝ => (‖b₁‖ ^ 2 + 2 * ‖b₁‖ * C) / R₀ ^ 2) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, inv_pow] using (h0.pow 2).const_mul (‖b₁‖ ^ 2 + 2 * ‖b₁‖ * C)
      have h3 : Tendsto (fun R₀ : ℝ => C ^ 2 / R₀ ^ 4) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, inv_pow] using (h0.pow 4).const_mul (C ^ 2)
      have h4 : Tendsto (fun R₀ : ℝ => ‖b₁‖ ^ 2 / R₀ ^ 2) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, inv_pow] using (h0.pow 2).const_mul (‖b₁‖ ^ 2)
      simpa using (((tendsto_const_nhds.add h1).add h2).add h3).add h4
    exact ge_of_tendsto htend (eventually_atTop.mpr
      ⟨max (max 2 r) (max M_r 0 + 1) + 1, fun R₀ hR₀ => hdiff R₀ (by linarith)⟩)
  -- Take r → 1+ in hmain_r
  have hfinal : ‖b₁‖ ^ 2 - 1 ≤ 2 * ‖b₁‖ := by
    have htend : Tendsto (fun r : ℝ => ‖b₁‖ ^ 2 * r⁻¹ ^ 2 - r ^ 2) (nhdsWithin 1 (Ioi 1)) (𝓝 (‖b₁‖ ^ 2 - 1)) := by
      have hcont : ContinuousAt (fun r : ℝ => ‖b₁‖ ^ 2 * r⁻¹ ^ 2 - r ^ 2) 1 := by
        refine (continuousAt_const.mul ((continuousAt_inv₀ one_ne_zero).pow 2)).sub (continuousAt_id.pow 2)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ r in nhdsWithin (1 : ℝ) (Ioi 1), ‖b₁‖ ^ 2 * r⁻¹ ^ 2 - r ^ 2 ≤ 2 * ‖b₁‖ := by
      have h1 : Ioo (1 : ℝ) 2 ∈ nhdsWithin (1 : ℝ) (Ioi 1) :=
        Ioo_mem_nhdsGT (by norm_num)
      filter_upwards [h1] with r hr
      exact hmain_r r hr.1 hr.2
    exact le_of_tendsto htend hev
  -- ‖b₁‖² - 1 ≤ 2‖b₁‖ implies ‖b₁‖ ≤ 3, so ‖a₂‖ = 2‖b₁‖ ≤ 6
  have hb₁_le : ‖b₁‖ ≤ 3 := by nlinarith [norm_nonneg b₁]
  have ha₂_eq : ‖a₂‖ = 2 * ‖b₁‖ := by
    simp only [b₁, norm_div, norm_neg, Complex.norm_ofNat]; ring
  linarith

-- Section 4: Koebe 1/12 and Koebe Distortion

lemma koebe_one_twelfth_norm {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (ball 0 1))
    (hf_inj : InjOn f (ball 0 1)) (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1)
    {w : ℂ} (hw : w ∉ f '' ball 0 1) :
    (1 : ℝ) / 12 ≤ ‖w‖ := by
  have hw_ne0 : w ≠ 0 := by
    intro h0; subst h0; exact hw ⟨0, mem_ball_self zero_lt_one, hf0⟩
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - f z / w ≠ 0 := by
    intro z hz h0
    have : f z = w := by
      have h1 : f z / w = 1 := (sub_eq_zero.mp h0).symm
      exact (div_eq_one_iff_eq hw_ne0).mp h1
    exact hw ⟨z, hz, this⟩
  let g : ℂ → ℂ := fun z => f z / (1 - f z / w)
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    hf_diff.div (differentiableOn_const 1 |>.sub (hf_diff.div_const w)) hden_ne
  have hg_inj : InjOn g (ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 := hden_ne z₁ hz₁
    have h2 := hden_ne z₂ hz₂
    have hcross : f z₁ * (1 - f z₂ / w) = f z₂ * (1 - f z₁ / w) :=
      (div_eq_div_iff h1 h2).mp heq
    have hfeq : f z₁ = f z₂ := by linear_combination hcross
    exact hf_inj hz₁ hz₂ hfeq
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hg_deriv : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt g (deriv f z / (1 - f z / w) ^ 2) z := by
    intro z hz
    have hfz : HasDerivAt f (deriv f z) z := (hf_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hden : HasDerivAt (fun t => 1 - f t / w) (-(deriv f z / w)) z :=
      ((hasDerivAt_const z (1 : ℂ)).fun_sub (hfz.div_const w)).congr_deriv (by ring)
    exact (hfz.fun_div hden (hden_ne z hz)).congr_deriv (by ring)
  have hg'0 : deriv g 0 = 1 := by
    rw [(hg_deriv 0 (mem_ball_self zero_lt_one)).deriv, hf0, hf'0]
    simp
  have hg''0 : deriv (deriv g) 0 / 2 = deriv (deriv f) 0 / 2 + w⁻¹ := by
    have heq : deriv g =ᶠ[𝓝 (0 : ℂ)] fun z => deriv f z / (1 - f z / w) ^ 2 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
      exact (hg_deriv z hz).deriv
    rw [heq.deriv_eq]
    have hf_an : AnalyticAt ℂ f 0 := hf_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have h1 : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 := hf_an.deriv.differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun z => (1 - f z / w) ^ 2) (2 * (1 - f 0 / w) ^ 1 * -(deriv f 0 / w)) 0 := by
      have hden : HasDerivAt (fun t => 1 - f t / w) (-(deriv f 0 / w)) 0 :=
        ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub (hf_an.differentiableAt.hasDerivAt.div_const w)).congr_deriv (by ring)
      exact hden.pow 2
    have hdiv := h1.fun_div h2 (by simp [hf0])
    rw [hdiv.deriv, hf0, hf'0]
    simp [div_eq_mul_inv]
    ring
  have hba1 : ‖deriv (deriv f) 0 / 2‖ ≤ 6 := weak_bieberbach hf_diff hf_inj hf0 hf'0
  have hba2 : ‖deriv (deriv g) 0 / 2‖ ≤ 6 := weak_bieberbach hg_diff hg_inj hg0 hg'0
  rw [hg''0] at hba2
  have hinv_le : ‖w⁻¹‖ ≤ 12 := by
    have : w⁻¹ = (deriv (deriv f) 0 / 2 + w⁻¹) - deriv (deriv f) 0 / 2 := by ring
    rw [this]
    calc ‖(deriv (deriv f) 0 / 2 + w⁻¹) - deriv (deriv f) 0 / 2‖
        ≤ ‖deriv (deriv f) 0 / 2 + w⁻¹‖ + ‖deriv (deriv f) 0 / 2‖ := norm_sub_le _ _
      _ ≤ 6 + 6 := add_le_add hba2 hba1
      _ = 12 := by norm_num
  rw [norm_inv] at hinv_le
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne0
  have h1 := (inv_le_comm₀ hw_pos (by norm_num : (0 : ℝ) < 12)).mp hinv_le
  simpa [one_div] using h1

lemma koebe_normalized_map {ψ : ℂ → ℂ} (hψ_diff : DifferentiableOn ℂ ψ (ball 0 1))
    (hψ_inj : InjOn ψ (ball 0 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    let c := ((1 - (‖w‖ : ℂ) ^ 2) * deriv ψ w)
    let F : ℂ → ℂ := fun z => (ψ (mobiusDisk (-w) z) - ψ w) / c
    DifferentiableOn ℂ F (ball 0 1) ∧ InjOn F (ball 0 1) ∧ F 0 = 0 ∧ deriv F 0 = 1 ∧
      deriv (deriv F) 0 / 2 = (1 / 2) * (1 - (‖w‖ : ℂ) ^ 2) * (deriv (deriv ψ) w / deriv ψ w) - conj w := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hnw_lt : ‖-w‖ < 1 := by simpa using hw_lt
  have hψ'_ne : deriv ψ w ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψ_diff hψ_inj hw
  have h1w_ne : (1 : ℂ) - (‖w‖ : ℂ) ^ 2 ≠ 0 := by
    intro h
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub] at h
    have h0 : 1 - ‖w‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp h
    nlinarith [norm_nonneg w]
  set c : ℂ := (1 - (‖w‖ : ℂ) ^ 2) * deriv ψ w
  have hc_ne : c ≠ 0 := mul_ne_zero h1w_ne hψ'_ne
  let F : ℂ → ℂ := fun z => (ψ (mobiusDisk (-w) z) - ψ w) / c
  have hM_maps : MapsTo (mobiusDisk (-w)) (ball 0 1) (ball 0 1) :=
    fun z hz => mobiusDisk_mem_ball hnw_lt (mem_ball_zero_iff.mp hz)
  have hF_diff : DifferentiableOn ℂ F (ball 0 1) :=
    ((hψ_diff.comp (differentiableOn_mobiusDisk hnw_lt) hM_maps).sub (differentiableOn_const _)).div_const c
  have hF_inj : InjOn F (ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 := (div_left_inj' hc_ne).mp heq
    have h2 := hψ_inj (hM_maps hz₁) (hM_maps hz₂) (sub_left_inj.mp h1)
    exact injOn_mobiusDisk hnw_lt hz₁ hz₂ h2
  have hF0 : F 0 = 0 := by simp [F, mobiusDisk_zero]
  have hM0 : mobiusDisk (-w) 0 = w := by simp [mobiusDisk_zero]
  have hM'0 : deriv (mobiusDisk (-w)) 0 = 1 - (‖w‖ : ℂ) ^ 2 := by
    simpa using deriv_mobiusDisk_zero hnw_lt
  have hM''0 : deriv (deriv (mobiusDisk (-w))) 0 = -2 * conj w * (1 - (‖w‖ : ℂ) ^ 2) := by
    have := deriv2_mobiusDisk_zero hnw_lt
    simp only [map_neg, norm_neg] at this
    rw [this]; ring
  have hF_deriv : ∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt F (deriv ψ (mobiusDisk (-w) z) * deriv (mobiusDisk (-w)) z / c) z := by
    intro z hz
    have h1 : HasDerivAt (mobiusDisk (-w)) (deriv (mobiusDisk (-w)) z) z :=
      ((differentiableOn_mobiusDisk hnw_lt).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h2 : HasDerivAt ψ (deriv ψ (mobiusDisk (-w) z)) (mobiusDisk (-w) z) :=
      (hψ_diff.differentiableAt (isOpen_ball.mem_nhds (hM_maps hz))).hasDerivAt
    exact ((h2.comp z h1).sub_const (ψ w)).div_const c
  have hF'0 : deriv F 0 = 1 := by
    rw [(hF_deriv 0 (mem_ball_self zero_lt_one)).deriv, hM0, hM'0]
    simp only [c, mul_comm (deriv ψ w), div_self hc_ne]
  have hF''0 : deriv (deriv F) 0 / 2 =
      (1 / 2) * (1 - (‖w‖ : ℂ) ^ 2) * (deriv (deriv ψ) w / deriv ψ w) - conj w := by
    have heq : deriv F =ᶠ[𝓝 (0 : ℂ)] fun z =>
        deriv ψ (mobiusDisk (-w) z) * deriv (mobiusDisk (-w)) z / c := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
      exact (hF_deriv z hz).deriv
    rw [heq.deriv_eq]
    have hψ_an : AnalyticAt ℂ ψ w := hψ_diff.analyticAt (isOpen_ball.mem_nhds hw)
    have hM_an : AnalyticAt ℂ (mobiusDisk (-w)) 0 :=
      (differentiableOn_mobiusDisk hnw_lt).analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hd1 : HasDerivAt (fun z => deriv ψ (mobiusDisk (-w) z))
        (deriv (deriv ψ) w * deriv (mobiusDisk (-w)) 0) 0 := by
      have h1 : HasDerivAt (deriv ψ) (deriv (deriv ψ) w) (mobiusDisk (-w) 0) := by
        rw [hM0]; exact hψ_an.deriv.differentiableAt.hasDerivAt
      exact h1.comp 0 hM_an.differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (deriv (mobiusDisk (-w))) (deriv (deriv (mobiusDisk (-w))) 0) 0 :=
      hM_an.deriv.differentiableAt.hasDerivAt
    rw [((hd1.fun_mul hd2).div_const c).deriv, hM0, hM'0, hM''0]
    simp only [c]
    field_simp [h1w_ne, hψ'_ne]
    ring
  exact ⟨hF_diff, hF_inj, hF0, hF'0, hF''0⟩

lemma koebe_infDist_lower {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {ψ : ℂ → ℂ} (hψ_diff : DifferentiableOn ℂ ψ (ball 0 1))
    (hψ_bij : Set.BijOn ψ (ball 0 1) Ω) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (1 : ℝ) / 12 * (1 - ‖w‖ ^ 2) * ‖deriv ψ w‖ ≤ Metric.infDist (ψ w) (frontier Ω) := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hΩ_ne : Ω.Nonempty := ⟨ψ w, hψ_bij.1 hw⟩
  have hΩ_ne_univ : Ω ≠ Set.univ := by
    intro h
    rw [h] at hΩb
    rcases hΩb.subset_ball (0 : ℂ) with ⟨R, hR⟩
    have := mem_ball_zero_iff.mp (hR (mem_univ ((max R 0 + 1 : ℝ) : ℂ)))
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    linarith [le_max_left R 0]
  have hfr_ne : (frontier Ω).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hcl : IsClosed Ω := closure_subset_iff_isClosed.mp fun z hz => by
      by_contra hnot
      have hmem : z ∈ frontier Ω := ⟨hz, fun hint => hnot (interior_subset hint)⟩
      rw [h] at hmem; exact hmem
    have hclopen : IsClopen Ω := ⟨hcl, hΩo⟩
    rcases isClopen_iff.mp hclopen with h0 | hu
    · rw [h0] at hΩ_ne; exact Set.not_nonempty_empty hΩ_ne
    · exact hΩ_ne_univ hu
  rw [Metric.le_infDist hfr_ne]
  intro ζ hζ
  have hζ_not : ζ ∉ Ω := by
    intro hmem
    exact hζ.2 (hΩo.interior_eq.symm ▸ hmem)
  obtain ⟨hF_diff, hF_inj, hF0, hF'0, -⟩ := koebe_normalized_map hψ_diff hψ_bij.2.1 hw
  set c : ℂ := (1 - (‖w‖ : ℂ) ^ 2) * deriv ψ w
  have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hc_norm : ‖c‖ = (1 - ‖w‖ ^ 2) * ‖deriv ψ w‖ := by
    simp only [c, norm_mul]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg h1w_pos.le]
  have hc_pos : 0 < ‖c‖ := by
    rw [hc_norm]
    exact mul_pos h1w_pos (norm_pos_iff.mpr (deriv_ne_zero_of_injOn isOpen_ball hψ_diff hψ_bij.2.1 hw))
  have hnot_im : (ζ - ψ w) / c ∉ (fun z => (ψ (mobiusDisk (-w) z) - ψ w) / c) '' ball (0 : ℂ) 1 := by
    rintro ⟨z, hz, heq⟩
    have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
    have h1 := (div_left_inj' hc_ne).mp heq
    have h2 : ψ (mobiusDisk (-w) z) = ζ := sub_left_inj.mp h1
    have hmem : mobiusDisk (-w) z ∈ ball (0 : ℂ) 1 :=
      mobiusDisk_mem_ball (by simpa using hw_lt) (mem_ball_zero_iff.mp hz)
    exact hζ_not (h2 ▸ hψ_bij.1 hmem)
  have h12 := koebe_one_twelfth_norm hF_diff hF_inj hF0 hF'0 hnot_im
  rw [norm_div, le_div_iff₀ hc_pos, hc_norm] at h12
  rw [dist_comm, dist_eq_norm]
  linarith

lemma koebe_distortion_deriv {ψ : ℂ → ℂ} (hψ_diff : DifferentiableOn ℂ ψ (ball 0 1))
    (hψ_inj : InjOn ψ (ball 0 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖deriv ψ w‖ ≤ ((1 + ‖w‖) / (1 - ‖w‖)) ^ 7 * ‖deriv ψ 0‖ := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  by_cases hw0 : w = 0
  · subst hw0; simp
  have hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (deriv ψ) z / deriv ψ z‖ ≤ 14 / (1 - ‖z‖ ^ 2) := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    obtain ⟨hF_diff, hF_inj, hF0, hF'0, hF''0⟩ := koebe_normalized_map hψ_diff hψ_inj hz
    have h6 := weak_bieberbach hF_diff hF_inj hF0 hF'0
    rw [hF''0] at h6
    have htri : ‖(1 / 2 : ℂ) * (1 - (‖z‖ : ℂ) ^ 2) * (deriv (deriv ψ) z / deriv ψ z)‖ ≤ 7 := by
      have : (1 / 2 : ℂ) * (1 - (‖z‖ : ℂ) ^ 2) * (deriv (deriv ψ) z / deriv ψ z) =
          ((1 / 2 : ℂ) * (1 - (‖z‖ : ℂ) ^ 2) * (deriv (deriv ψ) z / deriv ψ z) - conj z) + conj z := by ring
      rw [this]
      calc _ ≤ ‖(1 / 2 : ℂ) * (1 - (‖z‖ : ℂ) ^ 2) * (deriv (deriv ψ) z / deriv ψ z) - conj z‖ + ‖conj z‖ :=
            norm_add_le _ _
        _ ≤ 6 + 1 := add_le_add h6 (by rw [RCLike.norm_conj]; exact hz_lt.le)
        _ = 7 := by norm_num
    simp only [norm_mul] at htri
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h1z : ‖(1 : ℂ) - (‖z‖ : ℂ) ^ 2‖ = 1 - ‖z‖ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_of_nonneg h1z_pos.le]
    rw [h12, h1z] at htri
    rw [le_div_iff₀ h1z_pos]
    linarith
  -- Integrate d/dt (log ‖deriv ψ (t • w)‖ - 7 * log ((1 + t * ‖w‖) / (1 - t * ‖w‖))) ≤ 0 on [0, 1]
  let φ_r : ℝ → ℝ := fun t =>
    Real.log ‖deriv ψ ((t : ℂ) * w)‖ - 7 * Real.log ((1 + t * ‖w‖) / (1 - t * ‖w‖))
  have hderiv_le : ∀ t ∈ Icc (0 : ℝ) 1, ∃ d : ℝ, HasDerivAt φ_r d t ∧ d ≤ 0 := by
    intro t ht
    have htw_lt : ‖(t : ℂ) * w‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg w]
    have htw_mem : (t : ℂ) * w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr htw_lt
    have hψ_an : AnalyticAt ℂ ψ ((t : ℂ) * w) := hψ_diff.analyticAt (isOpen_ball.mem_nhds htw_mem)
    have hψ'_ne : deriv ψ ((t : ℂ) * w) ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψ_diff hψ_inj htw_mem
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    have hcomp : HasDerivAt (fun s : ℝ => deriv ψ ((s : ℂ) * w))
        (deriv (deriv ψ) ((t : ℂ) * w) * w) t := by
      simpa [Function.comp_def, mul_comm] using
        (hψ_an.deriv.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
    -- Derivative of Real.log ‖g s‖ is (deriv g t / g t).re
    have hlog1 : HasDerivAt (fun s : ℝ => Real.log ‖deriv ψ ((s : ℂ) * w)‖)
        ((deriv (deriv ψ) ((t : ℂ) * w) * w / deriv ψ ((t : ℂ) * w)).re) t := by
      have hsq : HasDerivAt (fun s : ℝ => ‖deriv ψ ((s : ℂ) * w)‖ ^ 2)
          (2 * (deriv (deriv ψ) ((t : ℂ) * w) * w * conj (deriv ψ ((t : ℂ) * w))).re) t := by
        have hre : HasDerivAt (fun s : ℝ => (deriv ψ ((s : ℂ) * w)).re)
            (deriv (deriv ψ) ((t : ℂ) * w) * w).re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
        have him : HasDerivAt (fun s : ℝ => (deriv ψ ((s : ℂ) * w)).im)
            (deriv (deriv ψ) ((t : ℂ) * w) * w).im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hcomp
        have heq : (fun s : ℝ => ‖deriv ψ ((s : ℂ) * w)‖ ^ 2) =
            fun s : ℝ => (deriv ψ ((s : ℂ) * w)).re ^ 2 + (deriv ψ ((s : ℂ) * w)).im ^ 2 := by
          ext s; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [heq]
        refine ((hre.pow 2).fun_add (him.pow 2)).congr_deriv ?_
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      have hpos : ‖deriv ψ ((t : ℂ) * w)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ'_ne)
      have hlogsq := (hsq.log hpos).const_mul (1 / 2 : ℝ)
      have heq_log : (fun s : ℝ => (1 / 2 : ℝ) * Real.log (‖deriv ψ ((s : ℂ) * w)‖ ^ 2)) =
          fun s : ℝ => Real.log ‖deriv ψ ((s : ℂ) * w)‖ := by
        ext s; rw [Real.log_pow]; ring
      rw [heq_log] at hlogsq
      refine hlogsq.congr_deriv ?_
      have hdiv_eq : (deriv (deriv ψ) ((t : ℂ) * w) * w / deriv ψ ((t : ℂ) * w)).re =
          (deriv (deriv ψ) ((t : ℂ) * w) * w * conj (deriv ψ ((t : ℂ) * w))).re /
            ‖deriv ψ ((t : ℂ) * w)‖ ^ 2 := by
        rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          Complex.normSq_eq_norm_sq, div_eq_mul_inv]
      rw [hdiv_eq]; ring
    have h1_pos : 0 < 1 - t * ‖w‖ := by nlinarith [ht.1, ht.2, norm_nonneg w]
    have h2_pos : 0 < 1 + t * ‖w‖ := by nlinarith [ht.1, norm_nonneg w]
    have hlog2 : HasDerivAt (fun s : ℝ => 7 * Real.log ((1 + s * ‖w‖) / (1 - s * ‖w‖)))
        (14 * ‖w‖ / (1 - (t * ‖w‖) ^ 2)) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s * ‖w‖) ‖w‖ t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).mul_const ‖w‖)
        exact h.congr_deriv (by ring)
      have hb : HasDerivAt (fun s : ℝ => 1 - s * ‖w‖) (-‖w‖) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).mul_const ‖w‖)
        exact h.congr_deriv (by ring)
      have hq := ((ha.fun_div hb h1_pos.ne').log (div_pos h2_pos h1_pos).ne').const_mul 7
      refine hq.congr_deriv ?_
      have h12 : 1 - (t * ‖w‖) ^ 2 = (1 - t * ‖w‖) * (1 + t * ‖w‖) := by ring
      rw [h12]
      field_simp [h1_pos.ne', h2_pos.ne']; ring
    refine ⟨_, hlog1.sub hlog2, ?_⟩
    have hre_le : (deriv (deriv ψ) ((t : ℂ) * w) * w / deriv ψ ((t : ℂ) * w)).re ≤
        14 * ‖w‖ / (1 - (t * ‖w‖) ^ 2) := by
      calc (deriv (deriv ψ) ((t : ℂ) * w) * w / deriv ψ ((t : ℂ) * w)).re
          ≤ ‖deriv (deriv ψ) ((t : ℂ) * w) * w / deriv ψ ((t : ℂ) * w)‖ := Complex.re_le_norm _
        _ = ‖deriv (deriv ψ) ((t : ℂ) * w) / deriv ψ ((t : ℂ) * w)‖ * ‖w‖ := by
            rw [mul_div_right_comm, norm_mul]
        _ ≤ (14 / (1 - ‖(t : ℂ) * w‖ ^ 2)) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (hbound _ htw_mem) (norm_nonneg w)
        _ = 14 * ‖w‖ / (1 - (t * ‖w‖) ^ 2) := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]; ring
    linarith
  have hanti : AntitoneOn φ_r (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun t ht => (hderiv_le t ht).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv_le t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t ht
      rcases hderiv_le t (interior_subset ht) with ⟨d, hd, hd0⟩
      rw [hd.deriv]; exact hd0
  have hle : φ_r 1 ≤ φ_r 0 := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [φ_r, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero, sub_zero,
    div_one, Real.log_one, mul_zero] at hle
  have h1 : Real.log ‖deriv ψ w‖ ≤ Real.log (((1 + ‖w‖) / (1 - ‖w‖)) ^ 7 * ‖deriv ψ 0‖) := by
    have h0_pos : 0 < ‖deriv ψ 0‖ :=
      norm_pos_iff.mpr (deriv_ne_zero_of_injOn isOpen_ball hψ_diff hψ_inj (mem_ball_self zero_lt_one))
    have hq_pos : 0 < (1 + ‖w‖) / (1 - ‖w‖) := div_pos (by linarith [norm_nonneg w]) (by linarith)
    rw [Real.log_mul (pow_pos hq_pos 7).ne' h0_pos.ne', Real.log_pow]
    linarith
  have hw_pos : 0 < ‖deriv ψ w‖ :=
    norm_pos_iff.mpr (deriv_ne_zero_of_injOn isOpen_ball hψ_diff hψ_inj hw)
  have hrhs_pos : 0 < ((1 + ‖w‖) / (1 - ‖w‖)) ^ 7 * ‖deriv ψ 0‖ :=
    mul_pos (pow_pos (div_pos (by linarith [norm_nonneg w]) (by linarith)) 7)
      (norm_pos_iff.mpr (deriv_ne_zero_of_injOn isOpen_ball hψ_diff hψ_inj (mem_ball_self zero_lt_one)))
  exact (Real.log_le_log_iff hw_pos hrhs_pos).mp h1

-- Section 5: Final integral bound

lemma lintegral_neg_log_ball_le :
    (∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (-Real.log ‖w‖)) ≤ ENNReal.ofReal Real.pi := by
  rw [← lintegral_indicator isOpen_ball.measurableSet, ← Complex.lintegral_comp_polarCoord_symm]
  have hcongr : (∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 •
        ((ball (0 : ℂ) 1).indicator (fun w => ENNReal.ofReal (-Real.log ‖w‖)))
          (Complex.polarCoord.symm p)) =
      ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (p.1 * (-Real.log p.1)) := by
    rw [show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl]
    have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi :=
      Set.prod_mono Ioo_subset_Ioi_self Subset.rfl
    rw [← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
    · have hp_t : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := hsub hp
      have hmem : Complex.polarCoord.symm p ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
        exact hp.1.2
      rw [Set.indicator_of_mem hp_t, Set.indicator_of_mem hp, Set.indicator_of_mem hmem,
        Complex.norm_polarCoord_symm, abs_of_pos hp.1.1, smul_eq_mul, ENNReal.ofReal_mul hp.1.1.le]
    · rw [Set.indicator_of_notMem hp]
      by_cases hp_t : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
      · rw [Set.indicator_of_mem hp_t]
        have hnot : Complex.polarCoord.symm p ∉ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp_t.1]
          intro hlt
          exact hp ⟨⟨hp_t.1, hlt⟩, hp_t.2⟩
        rw [Set.indicator_of_notMem hnot, smul_zero]
      · rw [Set.indicator_of_notMem hp_t]
  rw [hcongr, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
  · simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    have h2pi : ENNReal.ofReal (Real.pi - -Real.pi) = ENNReal.ofReal (2 * Real.pi) := by
      congr 1; ring
    simp_rw [h2pi]
    rw [lintegral_mul_const _ (by measurability)]
    have hr_le : (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r * (-Real.log r))) ≤ ENNReal.ofReal (1 / 2) := by
      have hpt : ∀ r ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (r * (-Real.log r)) ≤ ENNReal.ofReal (1 / 2) := by
        intro r hr
        apply ENNReal.ofReal_le_ofReal
        have hs_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr.1
        have hlog1 : Real.log (Real.sqrt r)⁻¹ ≤ (Real.sqrt r)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr hs_pos)
        rw [Real.log_inv, Real.log_sqrt hr.1.le] at hlog1
        have hlog2 : -Real.log r ≤ 2 * ((Real.sqrt r)⁻¹ - 1) := by linarith
        have hmul : r * (-Real.log r) ≤ r * (2 * ((Real.sqrt r)⁻¹ - 1)) :=
          mul_le_mul_of_nonneg_left hlog2 hr.1.le
        have hsq : r * (Real.sqrt r)⁻¹ = Real.sqrt r := by
          calc r * (Real.sqrt r)⁻¹ = Real.sqrt r * Real.sqrt r * (Real.sqrt r)⁻¹ := by
                rw [Real.mul_self_sqrt hr.1.le]
            _ = Real.sqrt r * (Real.sqrt r * (Real.sqrt r)⁻¹) := by ring
            _ = Real.sqrt r := by rw [mul_inv_cancel₀ hs_pos.ne', mul_one]
        have hsimp : r * (2 * ((Real.sqrt r)⁻¹ - 1)) = 2 * (Real.sqrt r - r) := by
          calc r * (2 * ((Real.sqrt r)⁻¹ - 1)) = 2 * (r * (Real.sqrt r)⁻¹ - r) := by ring
            _ = 2 * (Real.sqrt r - r) := by rw [hsq]
        have hquad : 2 * (Real.sqrt r - r) ≤ 1 / 2 := by
          have : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.1.le
          nlinarith [sq_nonneg (Real.sqrt r - 1 / 2)]
        linarith
      calc (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r * (-Real.log r)))
          ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / 2) :=
            lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo hpt)
        _ = ENNReal.ofReal (1 / 2) * volume (Ioo (0 : ℝ) 1) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
        _ = ENNReal.ofReal (1 / 2) := by simp [Real.volume_Ioo]
    calc (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r * (-Real.log r))) * ENNReal.ofReal (2 * Real.pi)
        ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * Real.pi) := by gcongr
      _ = ENNReal.ofReal Real.pi := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  · measurability

end OMA.P_mo_470874

theorem OMA.solution : type_of% @OMA.S_mo_470874.main := by
  open scoped Topology in
  open Filter Metric Set MeasureTheory Complex OMA.P_mo_470874 in
  intro Ω hΩo hΩb hΩsc β hβ
  have hβ0 : 0 < β := hβ.1
  have hβ2 : β < 1 / 2 := hβ.2
  have hvol_lt : volume Ω < ⊤ := hΩb.measure_lt_top
  set A_Ω : ℝ := (volume Ω).toReal ^ ((2 - β) / 2) * Real.pi ^ (β / 2)
  set C₁ : ℝ := 8 * A_Ω
  set C₂ : ℝ := 4 * (1536 : ℝ) ^ (2 - β) * Real.pi
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  let ω_real : ℝ → ℝ := fun t =>
    C₁ * t ^ ((1 - β) / 20) + C₂ * (2 ^ 14 * t ^ (2 - β) + t ^ ((13 : ℝ) / 10 - β))
  let ω : ℝ → NNReal := fun t => Real.toNNReal (ω_real t)
  refine ⟨ω, ?_, ?_⟩
  · -- Tendsto ω (nhdsWithin 0 (Ioi 0)) (nhds 0)
    have ht1 : Tendsto (fun t : ℝ => t ^ ((1 - β) / 20)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      simpa [Real.zero_rpow (show ((1 - β) / 20) ≠ 0 by linarith)] using
        (Real.continuousAt_rpow_const 0 ((1 - β) / 20) (Or.inr (by linarith))).tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun t : ℝ => t ^ (2 - β)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      simpa [Real.zero_rpow (show (2 - β) ≠ 0 by linarith)] using
        (Real.continuousAt_rpow_const 0 (2 - β) (Or.inr (by linarith))).tendsto.mono_left nhdsWithin_le_nhds
    have ht3 : Tendsto (fun t : ℝ => t ^ ((13 : ℝ) / 10 - β)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      simpa [Real.zero_rpow (show ((13 : ℝ) / 10 - β) ≠ 0 by linarith)] using
        (Real.continuousAt_rpow_const 0 ((13 : ℝ) / 10 - β) (Or.inr (by linarith))).tendsto.mono_left nhdsWithin_le_nhds
    have ht_real : Tendsto ω_real (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      have := (ht1.const_mul C₁).add (((ht2.const_mul (2 ^ 14 : ℝ)).add ht3).const_mul C₂)
      simpa [ω_real] using this
    simpa [ω, Function.comp_def] using (continuous_real_toNNReal.tendsto 0).comp ht_real
  · -- For each z₀ ∈ Ω, construct g and prove the integral bound
    intro z₀ hz₀
    rcases riemann_mapping_bounded hΩo hΩb hΩsc hz₀ with ⟨φ, hφ_diff, hφ_bij, hφ_z₀⟩
    rcases riemann_mapping_inv hΩo hφ_diff hφ_bij with ⟨ψ, hψ_diff, hψ_bij, hψφ, hφψ, hψ'_ne⟩
    refine ⟨fun z => -Real.log ‖φ z‖ / Real.pi, ⟨φ, hφ_diff, hφ_bij, hφ_z₀, Set.eqOn_refl _ _⟩, ?_⟩
    set t : ℝ := Metric.infDist z₀ (frontier Ω)
    have ht_pos : 0 < t := by
      have hψ0 : ψ 0 = z₀ := by rw [← hφ_z₀, hψφ z₀ hz₀]
      have h12 := koebe_infDist_lower hΩo hΩb hψ_diff hψ_bij (mem_ball_self zero_lt_one)
      rw [hψ0, norm_zero, zero_pow two_ne_zero, sub_zero, mul_one] at h12
      have hpos : 0 < ‖deriv ψ 0‖ := norm_pos_iff.mpr (hψ'_ne 0 (mem_ball_self zero_lt_one))
      linarith
    have hψ0 : ψ 0 = z₀ := by rw [← hφ_z₀, hψφ z₀ hz₀]
    have hψ'0_le : ‖deriv ψ 0‖ ≤ 12 * t := by
      have h12 := koebe_infDist_lower hΩo hΩb hψ_diff hψ_bij (mem_ball_self zero_lt_one)
      rw [hψ0, norm_zero, zero_pow two_ne_zero, sub_zero, mul_one] at h12
      linarith
    -- Change of variables z = ψ w
    have hcov : (∫⁻ z in Ω, ENNReal.ofReal (Real.rpow (Metric.infDist z (frontier Ω)) (-β) *
        (-Real.log ‖φ z‖ / Real.pi))) =
        ∫⁻ w in ball (0 : ℂ) 1,
          ENNReal.ofReal (Real.rpow (Metric.infDist (ψ w) (frontier Ω)) (-β) *
            (-Real.log ‖w‖ / Real.pi) * ‖deriv ψ w‖ ^ 2) := by
      have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        isOpen_ball.measurableSet
        (fun w hw => ((hψ_diff.differentiableAt (isOpen_ball.mem_nhds hw)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
        hψ_bij.2.1
        (fun z => ENNReal.ofReal (Real.rpow (Metric.infDist z (frontier Ω)) (-β) * (-Real.log ‖φ z‖ / Real.pi)))
      rw [hψ_bij.image_eq] at hjac
      rw [hjac]
      refine setLIntegral_congr_fun isOpen_ball.measurableSet (fun w hw => ?_)
      rw [abs_det_complex_fderiv (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt,
        hφψ w hw, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
    rw [hcov]
    -- Pointwise Koebe 1/12 bound on integrand
    have hpt : ∀ w ∈ ball (0 : ℂ) 1,
        ENNReal.ofReal (Real.rpow (Metric.infDist (ψ w) (frontier Ω)) (-β) *
          (-Real.log ‖w‖ / Real.pi) * ‖deriv ψ w‖ ^ 2) ≤
        ENNReal.ofReal (4 * (1 - ‖w‖ ^ 2) ^ (-β) * (-Real.log ‖w‖) * ‖deriv ψ w‖ ^ (2 - β)) := by
      intro w hw
      apply ENNReal.ofReal_le_ofReal
      have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      have hψ'_pos : 0 < ‖deriv ψ w‖ := norm_pos_iff.mpr (hψ'_ne w hw)
      have h12 := koebe_infDist_lower hΩo hΩb hψ_diff hψ_bij hw
      have hd_pos : 0 < 1 / 12 * (1 - ‖w‖ ^ 2) * ‖deriv ψ w‖ := by positivity
      have hrpow_le : (Metric.infDist (ψ w) (frontier Ω)) ^ (-β) ≤
          (1 / 12 * (1 - ‖w‖ ^ 2) * ‖deriv ψ w‖) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos hd_pos h12 (by linarith)
      have hrpow_split : (1 / 12 * (1 - ‖w‖ ^ 2) * ‖deriv ψ w‖) ^ (-β) =
          (12 : ℝ) ^ β * (1 - ‖w‖ ^ 2) ^ (-β) * ‖deriv ψ w‖ ^ (-β) := by
        rw [Real.mul_rpow (by positivity) hψ'_pos.le,
          Real.mul_rpow (by norm_num) h1w_pos.le]
        congr 2
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
      have h12_pi : (12 : ℝ) ^ β / Real.pi ≤ 4 := by
        have h1 : (12 : ℝ) ^ β ≤ (12 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rw [Real.rpow_one] at h1
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        rw [div_le_iff₀ Real.pi_pos]
        linarith
      have hlog_nn : 0 ≤ -Real.log ‖w‖ := by
        by_cases h0 : w = 0
        · simp [h0]
        · exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg w) hw_lt.le)
      have hpow_comb : ‖deriv ψ w‖ ^ (-β) * ‖deriv ψ w‖ ^ (2 : ℝ) = ‖deriv ψ w‖ ^ (2 - β) := by
        rw [← Real.rpow_add hψ'_pos]; ring_nf
      calc (Metric.infDist (ψ w) (frontier Ω)) ^ (-β) * (-Real.log ‖w‖ / Real.pi) * ‖deriv ψ w‖ ^ 2
          ≤ ((12 : ℝ) ^ β * (1 - ‖w‖ ^ 2) ^ (-β) * ‖deriv ψ w‖ ^ (-β)) *
              (-Real.log ‖w‖ / Real.pi) * ‖deriv ψ w‖ ^ 2 := by
            rw [← hrpow_split]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hrpow_le (div_nonneg hlog_nn Real.pi_pos.le)) (sq_nonneg _)
        _ = ((12 : ℝ) ^ β / Real.pi) * (1 - ‖w‖ ^ 2) ^ (-β) * (-Real.log ‖w‖) *
              (‖deriv ψ w‖ ^ (-β) * ‖deriv ψ w‖ ^ (2 : ℝ)) := by
            rw [Real.rpow_two]; ring
        _ = ((12 : ℝ) ^ β / Real.pi) * (1 - ‖w‖ ^ 2) ^ (-β) * (-Real.log ‖w‖) * ‖deriv ψ w‖ ^ (2 - β) := by
            rw [hpow_comb]
        _ ≤ 4 * (1 - ‖w‖ ^ 2) ^ (-β) * (-Real.log ‖w‖) * ‖deriv ψ w‖ ^ (2 - β) := by
            gcongr
    -- Choose δ = min (1/2) (t^(1/20)) and r = 1 - δ ∈ [1/2, 1)
    set δ : ℝ := min (1 / 2) (t ^ ((1 : ℝ) / 20))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos ht_pos _)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    set r : ℝ := 1 - δ
    have hr_ge : 1 / 2 ≤ r := by linarith
    have hr_lt : r < 1 := by linarith
    have h1r_eq : 1 - r = δ := by ring
    -- Split integral over ball 0 1 into ball 0 r and ball 0 1 \ ball 0 r
    have hsplit_set : ball (0 : ℂ) 1 = ball (0 : ℂ) r ∪ (ball (0 : ℂ) 1 \ ball (0 : ℂ) r) :=
      (Set.union_sdiff_cancel (ball_subset_ball hr_lt.le)).symm
    have hle_split : (∫⁻ w in ball (0 : ℂ) 1,
        ENNReal.ofReal (Real.rpow (Metric.infDist (ψ w) (frontier Ω)) (-β) *
          (-Real.log ‖w‖ / Real.pi) * ‖deriv ψ w‖ ^ 2)) ≤
        (∫⁻ w in ball (0 : ℂ) r,
          ENNReal.ofReal (4 * (1 - ‖w‖ ^ 2) ^ (-β) * (-Real.log ‖w‖) * ‖deriv ψ w‖ ^ (2 - β))) +
        (∫⁻ w in ball (0 : ℂ) 1 \ ball (0 : ℂ) r,
          ENNReal.ofReal (4 * (1 - ‖w‖ ^ 2) ^ (-β) * (-Real.log ‖w‖) * ‖deriv ψ w‖ ^ (2 - β))) := by
      calc _ ≤ ∫⁻ w in ball (0 : ℂ) 1,
              ENNReal.ofReal (4 * (1 - ‖w‖ ^ 2) ^ (-β) * (-Real.log ‖w‖) * ‖deriv ψ w‖ ^ (2 - β)) :=
            lintegral_mono_ae (ae_restrict_of_forall_mem isOpen_ball.measurableSet hpt)
        _ = _ := by
            conv_lhs => rw [hsplit_set]
            rw [lintegral_union (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
              disjoint_sdiff_self_right]
    -- Outer annulus bound (ball 0 1 \ ball 0 r)
    have h_outer : (∫⁻ w in ball (0 : ℂ) 1 \ ball (0 : ℂ) r,
        ENNReal.ofReal (4 * (1 - ‖w‖ ^ 2) ^ (-β) * (-Real.log ‖w‖) * ‖deriv ψ w‖ ^ (2 - β))) ≤
        ENNReal.ofReal (C₁ * t ^ ((1 - β) / 20)) := by
      set B := ball (0 : ℂ) 1 \ ball (0 : ℂ) r
      have hBm : MeasurableSet B := isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
      have hpt_B : ∀ w ∈ B,
          ENNReal.ofReal (4 * (1 - ‖w‖ ^ 2) ^ (-β) * (-Real.log ‖w‖) * ‖deriv ψ w‖ ^ (2 - β)) ≤
          ENNReal.ofReal (8 * δ ^ (1 - β)) * ENNReal.ofReal (‖deriv ψ w‖ ^ (2 - β)) := by
        intro w hw
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
        have hwr : r ≤ ‖w‖ := by
          have := hw.2; rw [mem_ball_zero_iff] at this; linarith
        have hw_pos : 0 < ‖w‖ := by linarith
        have h1w_pos : 0 < 1 - ‖w‖ := by linarith
        have h1w_le : 1 - ‖w‖ ≤ δ := by linarith
        have h1w2_ge : 1 - ‖w‖ ≤ 1 - ‖w‖ ^ 2 := by nlinarith
        have hr1 : (1 - ‖w‖ ^ 2) ^ (-β) ≤ (1 - ‖w‖) ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos h1w_pos h1w2_ge (by linarith)
        have hlog_le : -Real.log ‖w‖ ≤ 2 * (1 - ‖w‖) := by
          have h1 : Real.log (‖w‖⁻¹) ≤ ‖w‖⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hw_pos)
          rw [Real.log_inv] at h1
          have h2 : ‖w‖⁻¹ - 1 = (1 - ‖w‖) / ‖w‖ := by field_simp [hw_pos.ne']
          rw [h2] at h1
          have h3 : (1 - ‖w‖) / ‖w‖ ≤ (1 - ‖w‖) / (1 / 2) :=
            div_le_div_of_nonneg_left h1w_pos.le (by norm_num) (by linarith)
          linarith
        have hprod : (1 - ‖w‖ ^ 2) ^ (-β) * (-Real.log ‖w‖) ≤ 2 * δ ^ (1 - β) := by
          calc (1 - ‖w‖ ^ 2) ^ (-β) * (-Real.log ‖w‖)
              ≤ (1 - ‖w‖) ^ (-β) * (2 * (1 - ‖w‖)) :=
                mul_le_mul hr1 hlog_le (neg_nonneg.mpr (Real.log_nonpos hw_pos.le hw1.le)) (by positivity)
            _ = 2 * ((1 - ‖w‖) ^ (-β) * (1 - ‖w‖) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = 2 * (1 - ‖w‖) ^ (1 - β) := by rw [← Real.rpow_add h1w_pos]; ring_nf
            _ ≤ 2 * δ ^ (1 - β) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h1w_pos.le h1w_le (by linarith)) (by norm_num)
        have hnn : 0 ≤ ‖deriv ψ w‖ ^ (2 - β) := Real.rpow_nonneg (norm_nonneg _) _
        calc 4 * (1 - ‖w‖ ^ 2) ^ (-β) * (-Real.log ‖w‖) * ‖deriv ψ w‖ ^ (2 - β)
            = 4 * ((1 - ‖w‖ ^ 2) ^ (-β) * (-Real.log ‖w‖)) * ‖deriv ψ w‖ ^ (2 - β) := by ring
          _ ≤ 4 * (2 * δ ^ (1 - β)) * ‖deriv ψ w‖ ^ (2 - β) := by gcongr
          _ = 8 * δ ^ (1 - β) * ‖deriv ψ w‖ ^ (2 - β) := by ring
      -- Apply Holder with p = 2/(2-β), q = 2/β
      have hpq : Real.HolderConjugate (2 / (2 - β)) (2 / β) := by
        rw [Real.holderConjugate_iff]
        refine ⟨?_, ?_⟩
        · rw [one_lt_div (by linarith)]; linarith
        · field_simp [hβ0.ne', (show 2 - β ≠ 0 by linarith)]; ring
      have hae_ψ' : AEMeasurable (fun w => ENNReal.ofReal (‖deriv ψ w‖ ^ (2 - β))) (volume.restrict B) := by
        have hcont : ContinuousOn (fun w => ENNReal.ofReal (‖deriv ψ w‖ ^ (2 - β))) (ball 0 1) := by
          have hψ'_cont : ContinuousOn (deriv ψ) (ball 0 1) :=
            fun w hw => (hψ_diff.analyticAt (isOpen_ball.mem_nhds hw)).deriv.continuousAt.continuousWithinAt
          exact ENNReal.continuous_ofReal.comp_continuousOn
            ((hψ'_cont.norm).rpow_const fun _ _ => Or.inr (by linarith))
        exact (hcont.mono sdiff_subset).aemeasurable hBm
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B) hpq
        (g := fun _ => (1 : ENNReal)) hae_ψ' aemeasurable_const
      simp only [ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ] at hholder
      have hLp_eq : (∫⁻ w in B, ENNReal.ofReal (‖deriv ψ w‖ ^ (2 - β)) ^ (2 / (2 - β))) =
          ∫⁻ w in B, ENNReal.ofReal (‖deriv ψ w‖ ^ 2) := by
        refine setLIntegral_congr_fun hBm (fun w _ => ?_)
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (div_nonneg zero_le_two (by linarith)),
          ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ (by linarith), Real.rpow_two]
      have hLp_le : (∫⁻ w in B, ENNReal.ofReal (‖deriv ψ w‖ ^ 2)) ≤ volume Ω := by
        have hvol_Ω : volume Ω = ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖deriv ψ w‖ ^ 2) := by
          have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
            isOpen_ball.measurableSet
            (fun w hw => ((hψ_diff.differentiableAt (isOpen_ball.mem_nhds hw)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
            hψ_bij.2.1 (fun _ => (1 : ENNReal))
          rw [hψ_bij.image_eq] at hjac
          simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one] at hjac
          rw [hjac]
          exact setLIntegral_congr_fun isOpen_ball.measurableSet fun w hw => by
            rw [abs_det_complex_fderiv (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt]
        rw [hvol_Ω]
        exact lintegral_mono_set sdiff_subset
      have hvolB_le : volume B ≤ ENNReal.ofReal Real.pi := by
        calc volume B ≤ volume (ball (0 : ℂ) 1) := measure_mono sdiff_subset
          _ = ENNReal.ofReal 1 ^ 2 * ↑NNReal.pi := Complex.volume_ball 0 1
          _ = ENNReal.ofReal Real.pi := by
              rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl
      have hholder_bd : (∫⁻ w in B, ENNReal.ofReal (‖deriv ψ w‖ ^ (2 - β))) ≤ ENNReal.ofReal A_Ω := by
        calc (∫⁻ w in B, ENNReal.ofReal (‖deriv ψ w‖ ^ (2 - β)))
            ≤ (∫⁻ w in B, ENNReal.ofReal (‖deriv ψ w‖ ^ 2)) ^ (1 / (2 / (2 - β))) *
                (volume B) ^ (1 / (2 / β)) := by
              rw [← hLp_eq]
              simpa [Pi.mul_apply, mul_one, one_mul] using hholder
          _ ≤ (volume Ω) ^ ((2 - β) / 2) * (ENNReal.ofReal Real.pi) ^ (β / 2) := by
              rw [one_div_div, one_div_div]
              exact mul_le_mul' (ENNReal.rpow_le_rpow hLp_le (by linarith))
                (ENNReal.rpow_le_rpow hvolB_le (by linarith))
          _ = ENNReal.ofReal A_Ω := by
              rw [← ENNReal.ofReal_toReal hvol_lt.ne,
                ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),
                ENNReal.ofReal_rpow_of_nonneg Real.pi_pos.le (by linarith),
                ← ENNReal.ofReal_mul (by positivity)]
      calc (∫⁻ w in B, ENNReal.ofReal (4 * (1 - ‖w‖ ^ 2) ^ (-β) * (-Real.log ‖w‖) * ‖deriv ψ w‖ ^ (2 - β)))
          ≤ ∫⁻ w in B, ENNReal.ofReal (8 * δ ^ (1 - β)) * ENNReal.ofReal (‖deriv ψ w‖ ^ (2 - β)) :=
            lintegral_mono_ae (ae_restrict_of_forall_mem hBm hpt_B)
        _ = ENNReal.ofReal (8 * δ ^ (1 - β)) * ∫⁻ w in B, ENNReal.ofReal (‖deriv ψ w‖ ^ (2 - β)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (8 * δ ^ (1 - β)) * ENNReal.ofReal A_Ω := by
            gcongr
        _ = ENNReal.ofReal (C₁ * δ ^ (1 - β)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; simp only [C₁]; ring
        _ ≤ ENNReal.ofReal (C₁ * t ^ ((1 - β) / 20)) := by
            apply ENNReal.ofReal_le_ofReal
            have hδ_le_t : δ ≤ t ^ ((1 : ℝ) / 20) := min_le_right _ _
            have h1 : δ ^ (1 - β) ≤ (t ^ ((1 : ℝ) / 20)) ^ (1 - β) :=
              Real.rpow_le_rpow hδ_pos.le hδ_le_t (by linarith)
            rw [← Real.rpow_mul ht_pos.le] at h1
            have h2 : (1 : ℝ) / 20 * (1 - β) = (1 - β) / 20 := by ring
            rw [h2] at h1
            exact mul_le_mul_of_nonneg_left h1 hC₁_nn
    -- Inner ball bound (ball 0 r)
    have h_inner : (∫⁻ w in ball (0 : ℂ) r,
        ENNReal.ofReal (4 * (1 - ‖w‖ ^ 2) ^ (-β) * (-Real.log ‖w‖) * ‖deriv ψ w‖ ^ (2 - β))) ≤
        ENNReal.ofReal (C₂ * (2 ^ 14 * t ^ (2 - β) + t ^ ((13 : ℝ) / 10 - β))) := by
      have hpt_A : ∀ w ∈ ball (0 : ℂ) r,
          ENNReal.ofReal (4 * (1 - ‖w‖ ^ 2) ^ (-β) * (-Real.log ‖w‖) * ‖deriv ψ w‖ ^ (2 - β)) ≤
          ENNReal.ofReal (4 * (1536 : ℝ) ^ (2 - β) * δ ^ (-14 : ℝ) * t ^ (2 - β)) *
            ENNReal.ofReal (-Real.log ‖w‖) := by
        intro w hw
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hwr : ‖w‖ < r := mem_ball_zero_iff.mp hw
        have hw1 : ‖w‖ < 1 := hwr.trans hr_lt
        have hw_mem : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hw1
        have h1w_ge : δ ≤ 1 - ‖w‖ := by linarith
        have h1w2_ge : δ ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
        have hr1 : (1 - ‖w‖ ^ 2) ^ (-β) ≤ δ ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos hδ_pos h1w2_ge (by linarith)
        have hdist := koebe_distortion_deriv hψ_diff hψ_bij.2.1 hw_mem
        have hfrac : (1 + ‖w‖) / (1 - ‖w‖) ≤ 2 / δ :=
          div_le_div₀ (by norm_num) (by linarith) hδ_pos h1w_ge
        have hψ'_le : ‖deriv ψ w‖ ≤ (1536 : ℝ) * δ ^ (-7 : ℝ) * t := by
          calc ‖deriv ψ w‖ ≤ ((1 + ‖w‖) / (1 - ‖w‖)) ^ 7 * ‖deriv ψ 0‖ := hdist
            _ ≤ (2 / δ) ^ 7 * (12 * t) :=
                mul_le_mul (pow_le_pow_left₀ (by positivity) hfrac 7) hψ'0_le (norm_nonneg _) (by positivity)
            _ = 1536 * δ ^ (-7 : ℝ) * t := by
                rw [div_pow, Real.rpow_neg hδ_pos.le, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num,
                  Real.rpow_natCast, div_eq_mul_inv]
                norm_num; ring
        have hψ'_pow : ‖deriv ψ w‖ ^ (2 - β) ≤ (1536 : ℝ) ^ (2 - β) * δ ^ (-7 * (2 - β)) * t ^ (2 - β) := by
          calc ‖deriv ψ w‖ ^ (2 - β)
              ≤ (1536 * δ ^ (-7 : ℝ) * t) ^ (2 - β) :=
                Real.rpow_le_rpow (norm_nonneg _) hψ'_le (by linarith)
            _ = (1536 : ℝ) ^ (2 - β) * (δ ^ (-7 : ℝ)) ^ (2 - β) * t ^ (2 - β) := by
                rw [Real.mul_rpow (by positivity) ht_pos.le, Real.mul_rpow (by norm_num) (by positivity)]
            _ = (1536 : ℝ) ^ (2 - β) * δ ^ (-7 * (2 - β)) * t ^ (2 - β) := by
                rw [← Real.rpow_mul hδ_pos.le]
        have hδ_exp : δ ^ (-β) * δ ^ (-7 * (2 - β)) ≤ δ ^ (-14 : ℝ) := by
          rw [← Real.rpow_add hδ_pos]
          exact Real.rpow_le_rpow_of_exponent_ge hδ_pos (by linarith) (by linarith)
        have hlog_nn : 0 ≤ -Real.log ‖w‖ := by
          by_cases h0 : w = 0
          · simp [h0]
          · exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg w) hw1.le)
        calc 4 * (1 - ‖w‖ ^ 2) ^ (-β) * (-Real.log ‖w‖) * ‖deriv ψ w‖ ^ (2 - β)
            ≤ 4 * δ ^ (-β) * (-Real.log ‖w‖) * ((1536 : ℝ) ^ (2 - β) * δ ^ (-7 * (2 - β)) * t ^ (2 - β)) := by
              gcongr
          _ = 4 * (1536 : ℝ) ^ (2 - β) * (δ ^ (-β) * δ ^ (-7 * (2 - β))) * t ^ (2 - β) * (-Real.log ‖w‖) := by ring
          _ ≤ 4 * (1536 : ℝ) ^ (2 - β) * δ ^ (-14 : ℝ) * t ^ (2 - β) * (-Real.log ‖w‖) := by gcongr
      calc (∫⁻ w in ball (0 : ℂ) r,
            ENNReal.ofReal (4 * (1 - ‖w‖ ^ 2) ^ (-β) * (-Real.log ‖w‖) * ‖deriv ψ w‖ ^ (2 - β)))
          ≤ ∫⁻ w in ball (0 : ℂ) r,
              ENNReal.ofReal (4 * (1536 : ℝ) ^ (2 - β) * δ ^ (-14 : ℝ) * t ^ (2 - β)) *
                ENNReal.ofReal (-Real.log ‖w‖) :=
            lintegral_mono_ae (ae_restrict_of_forall_mem isOpen_ball.measurableSet hpt_A)
        _ = ENNReal.ofReal (4 * (1536 : ℝ) ^ (2 - β) * δ ^ (-14 : ℝ) * t ^ (2 - β)) *
              ∫⁻ w in ball (0 : ℂ) r, ENNReal.ofReal (-Real.log ‖w‖) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (4 * (1536 : ℝ) ^ (2 - β) * δ ^ (-14 : ℝ) * t ^ (2 - β)) *
              ENNReal.ofReal Real.pi := by
            gcongr
            exact (lintegral_mono_set (ball_subset_ball hr_lt.le)).trans lintegral_neg_log_ball_le
        _ = ENNReal.ofReal (C₂ * (δ ^ (-14 : ℝ) * t ^ (2 - β))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; simp only [C₂]; ring
        _ ≤ ENNReal.ofReal (C₂ * (2 ^ 14 * t ^ (2 - β) + t ^ ((13 : ℝ) / 10 - β))) := by
            apply ENNReal.ofReal_le_ofReal
            apply mul_le_mul_of_nonneg_left _ hC₂_nn
            rcases le_total (1 / 2 : ℝ) (t ^ ((1 : ℝ) / 20)) with hle | hge
            · have hδ_eq : δ = 1 / 2 := min_eq_left hle
              rw [hδ_eq]
              have h214 : (1 / 2 : ℝ) ^ (-14 : ℝ) = 2 ^ 14 := by
                rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg,
                  show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              rw [h214]
              linarith [Real.rpow_nonneg ht_pos.le ((13 : ℝ) / 10 - β)]
            · have hδ_eq : δ = t ^ ((1 : ℝ) / 20) := min_eq_right hge
              rw [hδ_eq, ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]
              have hexp : (1 : ℝ) / 20 * -14 + (2 - β) = (13 : ℝ) / 10 - β := by ring
              rw [hexp]
              linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ 14) (Real.rpow_nonneg ht_pos.le (2 - β))]
    calc _ ≤ ENNReal.ofReal (C₂ * (2 ^ 14 * t ^ (2 - β) + t ^ ((13 : ℝ) / 10 - β))) +
              ENNReal.ofReal (C₁ * t ^ ((1 - β) / 20)) := hle_split.trans (add_le_add h_inner h_outer)
      _ = ENNReal.ofReal (ω_real t) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_comm]
      _ = (ω t : ENNReal) := by simp [ω, ENNReal.ofReal]
