import OMAStatements.S_mo_77558

/-!
# Top-level reduction for MathOverflow 77558

Let `M` be a complete, connected, noncompact, smooth `(n + 1)`-dimensional Riemannian manifold
with nonnegative Ricci curvature (`Ric ≥ 0`). For any `p ∈ M` and `R > 0`, we decompose
`OMA.S_mo_77558.main` (uniform positive lower bound on `Area(∂ B(p, r))` for all `r > R`) into
three classical Riemannian geometry theorems:

* `H1`: Hopf–Rinow compactness of closed metric balls — every closed ball `Metric.closedBall p r`
  in a complete, connected, second-countable smooth Riemannian manifold is compact. Together with
  `NoncompactSpace M`, this supplies points `q ∈ M` at arbitrarily large distance (`dist p q ≥ 3r`).
* `H2`: Calabi–Yau / Bishop–Gromov annulus volume lower bound from a distant point — for any
  `p, q ∈ M` and `0 < R < r` with `3 * r ≤ dist p q`, radial Bishop–Gromov monotonicity along
  minimizing geodesics from `q` entering `B(p, R)` gives
  `r * Vol(B(p, R)) ≤ (2 * R * 4 ^ n) * Vol(B(p, 2r) \ B(p, r))`.
* `H3`: Bishop–Gromov annulus-to-sphere volume comparison centered at `p` — for any `p ∈ M` and
  `0 < r < s`, radial Bishop–Gromov monotonicity from `p` gives
  `(n + 1) * r ^ n * Vol(B(p, s) \ B(p, r)) ≤ (s ^ (n + 1) - r ^ (n + 1)) * Area(∂ B(p, r))`.

Inside this reduction we prove directly from Mathlib's Riemannian manifold API that every open
metric ball `Metric.ball p R` (`R > 0`) has strictly positive `(n + 1)`-dimensional Hausdorff
measure (`hypersurfaceArea (n + 1)`), and we combine this with `H1`, `H2`, and `H3` (at `s = 2r`,
where the factor `r ^ (n + 1)` cancels) to obtain a uniform positive lower bound on
`hypersurfaceArea n (frontier (Metric.ball p r))` for all `r > R`.
-/

namespace OMA.R_mo_77558_R1

open Manifold Bundle MeasureTheory Metric Set
open scoped Manifold ContDiff BigOperators Bundle ENNReal NNReal Topology
open OMA.S_mo_77558

/-- Hopf–Rinow compactness: in a complete, connected, second-countable smooth Riemannian manifold,
every closed metric ball is compact. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type)
    [MetricSpace M] [CompleteSpace M] [ConnectedSpace M]
    [SecondCountableTopology M]
    [ChartedSpace (Model (n + 1)) M] [IsManifold (𝓡 (n + 1)) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡 (n + 1)) ∞ (Model (n + 1))
      (fun x : M => TangentSpace (𝓡 (n + 1)) x)]
    [IsRiemannianManifold (𝓡 (n + 1)) M],
    ∀ (p : M) (r : ℝ), IsCompact (Metric.closedBall p r)

/-- Calabi–Yau / Bishop–Gromov annulus volume lower bound from a distant point `q` with
`3 * r ≤ dist p q`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Type)
    [MetricSpace M] [CompleteSpace M] [ConnectedSpace M]
    [SecondCountableTopology M]
    [ChartedSpace (Model (n + 1)) M] [IsManifold (𝓡 (n + 1)) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡 (n + 1)) ∞ (Model (n + 1))
      (fun x : M => TangentSpace (𝓡 (n + 1)) x)]
    [IsRiemannianManifold (𝓡 (n + 1)) M],
    RicciNonneg (n + 1) M →
    ∀ (p q : M) (R r : ℝ), 0 < R → R < r → 3 * r ≤ dist p q →
      ENNReal.ofReal r * hypersurfaceArea (n + 1) (Metric.ball p R) ≤
        ENNReal.ofReal (2 * R * (4 : ℝ) ^ n) *
          hypersurfaceArea (n + 1) (Metric.ball p (2 * r) \ Metric.ball p r)

/-- Bishop–Gromov annulus-to-sphere volume comparison centered at `p`: the `(n + 1)`-volume of
the annulus `B(p, s) \ B(p, r)` is bounded by the Euclidean ratio times the `n`-area of
`∂ B(p, r)`. -/
def H3 : Prop :=
  ∀ (n : ℕ) (M : Type)
    [MetricSpace M] [CompleteSpace M] [ConnectedSpace M]
    [SecondCountableTopology M]
    [ChartedSpace (Model (n + 1)) M] [IsManifold (𝓡 (n + 1)) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡 (n + 1)) ∞ (Model (n + 1))
      (fun x : M => TangentSpace (𝓡 (n + 1)) x)]
    [IsRiemannianManifold (𝓡 (n + 1)) M],
    RicciNonneg (n + 1) M →
    ∀ (p : M) (r s : ℝ), 0 < r → r < s →
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * r ^ n) *
          hypersurfaceArea (n + 1) (Metric.ball p s \ Metric.ball p r) ≤
        ENNReal.ofReal (s ^ (n + 1) - r ^ (n + 1)) *
          hypersurfaceArea n (frontier (Metric.ball p r))

lemma exists_dist_ge_of_compact_closedBall
    {M : Type} [MetricSpace M] [NoncompactSpace M]
    (p : M) (d : ℝ) (hK : IsCompact (Metric.closedBall p d)) :
    ∃ q : M, d ≤ dist p q := by
  by_contra h
  push Not at h
  have huniv : (Set.univ : Set M) ⊆ Metric.closedBall p d := fun q _ =>
    Metric.mem_closedBall.mpr (by rw [dist_comm]; exact (h q).le)
  have hcomp : IsCompact (Set.univ : Set M) :=
    hK.of_isClosed_subset isClosed_univ huniv
  exact not_compactSpace_iff.mpr ‹NoncompactSpace M› ⟨hcomp⟩

lemma exists_pos_ofReal_le {x : ℝ≥0∞} (hx : 0 < x) :
    ∃ v : ℝ, 0 < v ∧ ENNReal.ofReal v ≤ x := by
  by_cases htop : x = ⊤
  · exact ⟨1, zero_lt_one, by simp [htop]⟩
  · refine ⟨x.toReal, ENNReal.toReal_pos hx.ne' htop, ?_⟩
    simp [ENNReal.ofReal_toReal htop]

lemma extChartAt_lipschitzOnWith
    (n : ℕ) (M : Type)
    [MetricSpace M] [ChartedSpace (Model (n + 1)) M] [IsManifold (𝓡 (n + 1)) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡 (n + 1)) ∞ (Model (n + 1))
      (fun x : M => TangentSpace (𝓡 (n + 1)) x)]
    [IsRiemannianManifold (𝓡 (n + 1)) M]
    (p : M) (R : ℝ) (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧
      Metric.ball p δ ⊆ (extChartAt (𝓡 (n + 1)) p).source ∧
      ∃ C : ℝ≥0, LipschitzOnWith C (extChartAt (𝓡 (n + 1)) p) (Metric.ball p δ) := by
  have : IsContinuousRiemannianBundle (Model (n + 1))
      (fun x : M => TangentSpace (𝓡 (n + 1)) x) := by
    rcases IsContMDiffRiemannianBundle.exists_contMDiff
        (IB := 𝓡 (n + 1)) (n := ∞) (F := Model (n + 1))
        (E := fun x : M => TangentSpace (𝓡 (n + 1)) x) with ⟨g, hg, hinner⟩
    exact ⟨g, hg.continuous, hinner⟩
  let : ∀ x : Model (n + 1), NormedAddCommGroup (TangentSpace (𝓡 (n + 1)) x) :=
    normedAddCommGroupTangentSpaceVectorSpace
  let : ∀ x : Model (n + 1), NormedSpace ℝ (TangentSpace (𝓡 (n + 1)) x) :=
    normedSpaceTangentSpaceVectorSpace
  rcases eventually_enorm_mfderiv_extChartAt_lt (𝓡 (n + 1)) p with ⟨C, _, hC⟩
  have hmem := Filter.inter_mem hC (extChartAt_source_mem_nhds (I := 𝓡 (n + 1)) p)
  rcases Metric.mem_nhds_iff.mp hmem with ⟨ρ, hρ_pos, hρ⟩
  let δ : ℝ := min R (ρ / 3)
  have hδ_pos : 0 < δ := lt_min hR (by linarith)
  have hδ_le_R : δ ≤ R := min_le_left _ _
  have h3δ_le : 3 * δ ≤ ρ := by
    have : δ ≤ ρ / 3 := min_le_right _ _
    linarith
  have hball_sub_u := (Metric.ball_subset_ball h3δ_le).trans hρ
  have hball_sub_src : Metric.ball p δ ⊆ (extChartAt (𝓡 (n + 1)) p).source :=
    (Metric.ball_subset_ball (by linarith)).trans (hball_sub_u.trans inter_subset_right)
  refine ⟨δ, hδ_pos, hδ_le_R, hball_sub_src, C, ?_⟩
  intro x hx y hy
  rw [Metric.mem_ball] at hx hy
  have hxy_lt : edist x y < ENNReal.ofReal (2 * δ) := by
    rw [edist_dist]
    apply (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
    calc dist x y ≤ dist x p + dist p y := dist_triangle x p y
      _ = dist x p + dist y p := by rw [dist_comm p y]
      _ < δ + δ := add_lt_add hx hy
      _ = 2 * δ := by ring
  have hbound : ∀ r : ℝ≥0∞, edist x y < r → r < ENNReal.ofReal (2 * δ) →
      edist (extChartAt (𝓡 (n + 1)) p x) (extChartAt (𝓡 (n + 1)) p y) ≤ (C : ℝ≥0∞) * r := by
    intro r hxr hrδ
    have hr_riem : riemannianEDist (𝓡 (n + 1)) x y < r := by
      rwa [← IsRiemannianManifold.out (I := 𝓡 (n + 1)) x y]
    rcases exists_lt_locally_constant_of_riemannianEDist_lt hr_riem zero_lt_one with
      ⟨γ, hγ0, hγ1, γ_smooth, hγ_len, -⟩
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball p (3 * δ) := by
      intro t ht
      rw [Metric.mem_ball]
      have hed_xt : edist x (γ t) < ENNReal.ofReal (2 * δ) := by
        calc edist x (γ t)
            = riemannianEDist (𝓡 (n + 1)) x (γ t) := IsRiemannianManifold.out x (γ t)
          _ ≤ pathELength (𝓡 (n + 1)) γ 0 t :=
              riemannianEDist_le_pathELength γ_smooth.contMDiffOn hγ0 rfl ht.1
          _ ≤ pathELength (𝓡 (n + 1)) γ 0 1 := by
              gcongr; exact ht.2
          _ < r := hγ_len
          _ < ENNReal.ofReal (2 * δ) := hrδ
      have hdist_xt : dist x (γ t) < 2 * δ := by
        rw [edist_dist] at hed_xt
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hed_xt
      calc dist (γ t) p = dist p (γ t) := dist_comm _ _
        _ ≤ dist p x + dist x (γ t) := dist_triangle p x (γ t)
        _ < δ + 2 * δ := add_lt_add (by rwa [dist_comm]) hdist_xt
        _ = 3 * δ := by ring
    let γ' : ℝ → Model (n + 1) := extChartAt (𝓡 (n + 1)) p ∘ γ
    have hγ'_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 1 γ' (Icc (0 : ℝ) 1) :=
      contMDiffOn_extChartAt.comp (I' := 𝓡 (n + 1)) (t := (chartAt (Model (n + 1)) p).source)
        γ_smooth.contMDiffOn (fun t ht => by
          simpa [extChartAt_source] using (hball_sub_u (hγ_mem t ht)).2)
    have hstep : ‖γ' 1 - γ' 0‖ₑ ≤ (C : ℝ≥0∞) * pathELength (𝓡 (n + 1)) γ 0 1 := by
      calc ‖γ' 1 - γ' 0‖ₑ
          ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin γ' (Icc 0 1) t‖ₑ := by
            apply enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc _ zero_le_one
            rwa [← contMDiffOn_iff_contDiffOn]
        _ = ∫⁻ t in Icc (0 : ℝ) 1,
              ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 (n + 1)) γ' (Icc 0 1) t 1‖ₑ := by
            simp_rw [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin]
            rfl
        _ ≤ ∫⁻ t in Icc (0 : ℝ) 1,
              (C : ℝ≥0∞) * ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 (n + 1)) γ (Icc 0 1) t 1‖ₑ := by
            apply setLIntegral_mono' measurableSet_Icc (fun t ht => ?_)
            have hcomp : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 (n + 1)) γ' (Icc 0 1) t =
                (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (extChartAt (𝓡 (n + 1)) p) (γ t)) ∘L
                  (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 (n + 1)) γ (Icc 0 1) t) := by
              apply mfderiv_comp_mfderivWithin
              · exact mdifferentiableAt_extChartAt (by
                  simpa [extChartAt_source] using (hball_sub_u (hγ_mem t ht)).2)
              · exact (γ_smooth.mdifferentiable one_ne_zero).mdifferentiableOn _ ht
              · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
                exact uniqueDiffOn_Icc zero_lt_one _ ht
            have happly : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 (n + 1)) γ' (Icc 0 1) t 1 =
                (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (extChartAt (𝓡 (n + 1)) p) (γ t))
                  (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 (n + 1)) γ (Icc 0 1) t 1) :=
              congr($hcomp 1)
            rw [happly]
            apply (ContinuousLinearMap.le_opENorm _ _).trans
            gcongr
            exact (hball_sub_u (hγ_mem t ht)).1.le
        _ = (C : ℝ≥0∞) * pathELength (𝓡 (n + 1)) γ 0 1 := by
            rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
              pathELength_eq_lintegral_mfderivWithin_Icc]
    have hed_eq : edist (extChartAt (𝓡 (n + 1)) p x) (extChartAt (𝓡 (n + 1)) p y) =
        ‖γ' 1 - γ' 0‖ₑ := by
      rw [edist_comm, edist_eq_enorm_sub]
      simp [γ', hγ0, hγ1]
    rw [hed_eq]
    exact hstep.trans (by gcongr)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε htop
  by_cases hC0 : C = 0
  · rcases exists_between hxy_lt with ⟨r, hxr, hrδ⟩
    have h0 := hbound r hxr hrδ
    simp [hC0] at h0
    simp [h0]
  · have hCpos : (0 : ℝ≥0∞) < C := ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC0)
    have hεC_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / C :=
      ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.coe_ne_top
    let r := min (edist x y + (ε : ℝ≥0∞) / C)
      ((edist x y + ENNReal.ofReal (2 * δ)) / 2)
    have hxr : edist x y < r := by
      apply lt_min
      · exact ENNReal.lt_add_right (edist_ne_top x y) hεC_pos.ne'
      · have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
        have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
        rw [ENNReal.lt_div_iff_mul_lt (Or.inl h2ne) (Or.inl h2top), mul_two]
        exact ENNReal.add_lt_add_left (edist_ne_top x y) hxy_lt
    have hrδ : r < ENNReal.ofReal (2 * δ) := by
      apply lt_of_le_of_lt (min_le_right _ _)
      have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
      have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
      rw [ENNReal.div_lt_iff (Or.inl h2ne) (Or.inl h2top), mul_two]
      exact ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hxy_lt
    calc edist (extChartAt (𝓡 (n + 1)) p x) (extChartAt (𝓡 (n + 1)) p y)
        ≤ (C : ℝ≥0∞) * r := hbound r hxr hrδ
      _ ≤ (C : ℝ≥0∞) * (edist x y + (ε : ℝ≥0∞) / C) := by
          gcongr
          exact min_le_left _ _
      _ = (C : ℝ≥0∞) * edist x y + (C : ℝ≥0∞) * ((ε : ℝ≥0∞) / C) := mul_add _ _ _
      _ = (C : ℝ≥0∞) * edist x y + ε := by
          rw [ENNReal.mul_div_cancel hCpos.ne' ENNReal.coe_ne_top]

lemma hypersurfaceArea_ball_pos
    (n : ℕ) (M : Type)
    [MetricSpace M] [ChartedSpace (Model (n + 1)) M] [IsManifold (𝓡 (n + 1)) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡 (n + 1)) ∞ (Model (n + 1))
      (fun x : M => TangentSpace (𝓡 (n + 1)) x)]
    [IsRiemannianManifold (𝓡 (n + 1)) M]
    (p : M) (R : ℝ) (hR : 0 < R) :
    0 < hypersurfaceArea (n + 1) (Metric.ball p R) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  unfold hypersurfaceArea
  apply ENNReal.mul_pos
  · exact (Metric.measure_closedBall_pos volume (0 : Model (n + 1)) (by norm_num)).ne'
  · rcases extChartAt_lipschitzOnWith n M p R hR with ⟨δ, hδ_pos, hδ_le_R, hsub_src, C, hLip⟩
    have hpre : (extChartAt (𝓡 (n + 1)) p).symm ⁻¹' Metric.ball p δ ∈
        𝓝 (extChartAt (𝓡 (n + 1)) p p) :=
      extChartAt_preimage_mem_nhds (Metric.ball_mem_nhds p hδ_pos)
    have htarget : (extChartAt (𝓡 (n + 1)) p).target ∈ 𝓝 (extChartAt (𝓡 (n + 1)) p p) := by
      have : (extChartAt (𝓡 (n + 1)) p).target ∈
          𝓝[range (𝓡 (n + 1))] (extChartAt (𝓡 (n + 1)) p p) :=
        extChartAt_target_mem_nhdsWithin p
      simpa using this
    rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hpre htarget) with ⟨η, hη_pos, hη⟩
    have himg_sub : Metric.ball (extChartAt (𝓡 (n + 1)) p p) η ⊆
        extChartAt (𝓡 (n + 1)) p '' Metric.ball p δ := by
      intro z hz
      have hz' := hη hz
      refine ⟨(extChartAt (𝓡 (n + 1)) p).symm z, hz'.1, ?_⟩
      exact (extChartAt (𝓡 (n + 1)) p).right_inv hz'.2
    have hfinrank : Module.finrank ℝ (Model (n + 1)) = n + 1 := by
      simp [Model, finrank_euclideanSpace, Fintype.card_fin]
    have hpos_model :
        0 < Measure.hausdorffMeasure ((n + 1 : ℕ) : ℝ)
          (Metric.ball (extChartAt (𝓡 (n + 1)) p p) η) := by
      have hpos_fr :
          0 < Measure.hausdorffMeasure ((Module.finrank ℝ (Model (n + 1)) : ℕ) : ℝ)
            (Metric.ball (extChartAt (𝓡 (n + 1)) p p) η) :=
        Metric.measure_ball_pos _ _ hη_pos
      simpa only [hfinrank] using hpos_fr
    have hle_img :
        Measure.hausdorffMeasure ((n + 1 : ℕ) : ℝ)
          (Metric.ball (extChartAt (𝓡 (n + 1)) p p) η) ≤
        (C : ℝ≥0∞) ^ ((n + 1 : ℕ) : ℝ) *
          Measure.hausdorffMeasure ((n + 1 : ℕ) : ℝ) (Metric.ball p δ) := by
      calc Measure.hausdorffMeasure ((n + 1 : ℕ) : ℝ)
            (Metric.ball (extChartAt (𝓡 (n + 1)) p p) η)
          ≤ Measure.hausdorffMeasure ((n + 1 : ℕ) : ℝ)
              (extChartAt (𝓡 (n + 1)) p '' Metric.ball p δ) :=
            measure_mono himg_sub
        _ ≤ (C : ℝ≥0∞) ^ ((n + 1 : ℕ) : ℝ) *
              Measure.hausdorffMeasure ((n + 1 : ℕ) : ℝ) (Metric.ball p δ) :=
            hLip.hausdorffMeasure_image_le (Nat.cast_nonneg (n + 1))
    have hpos_δ :
        0 < Measure.hausdorffMeasure ((n + 1 : ℕ) : ℝ) (Metric.ball p δ) :=
      (ENNReal.mul_pos_iff.mp (lt_of_lt_of_le hpos_model hle_img)).2
    exact (lt_of_lt_of_le hpos_δ (measure_mono (Metric.ball_subset_ball hδ_le_R))).ne'

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_77558.main := by
  intro hH1 hH2 hH3 n M _ _ _ _ _ _ _ _ _ _ hRic p R hR
  have hvol_pos : 0 < hypersurfaceArea (n + 1) (Metric.ball p R) :=
    hypersurfaceArea_ball_pos n M p R hR
  rcases exists_pos_ofReal_le hvol_pos with ⟨v, hv_pos, hv_le⟩
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ (n + 1) - 1 := by
    have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))
    linarith [pow_one (2 : ℝ)]
  have hden_pos : (0 : ℝ) < 2 * R * (4 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1) - 1) := by
    positivity
  let c : ℝ := ((n + 1 : ℕ) : ℝ) * v / (2 * R * (4 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1) - 1))
  have hc_pos : 0 < c := by
    dsimp only [c]
    positivity
  refine ⟨c, hc_pos, ?_⟩
  intro r hr
  have hr_pos : 0 < r := lt_trans hR hr
  have hcomp : IsCompact (Metric.closedBall p (3 * r)) := hH1 n M p (3 * r)
  rcases exists_dist_ge_of_compact_closedBall p (3 * r) hcomp with ⟨q, hq⟩
  have hcy := hH2 n M hRic p q R r hR hr hq
  have hbg := hH3 n M hRic p r (2 * r) hr_pos (by linarith)
  have hpow_diff : (2 * r) ^ (n + 1) - r ^ (n + 1) = ((2 : ℝ) ^ (n + 1) - 1) * r ^ (n + 1) := by
    rw [mul_pow]
    ring
  rw [hpow_diff] at hbg
  have hchain :
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) *
          hypersurfaceArea (n + 1) (Metric.ball p R) ≤
        ENNReal.ofReal (2 * R * (4 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1) - 1) * r ^ (n + 1)) *
          hypersurfaceArea n (frontier (Metric.ball p r)) := by
    have h1 :
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) =
          ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * r ^ n) * ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [pow_succ]
      ring
    have h2 :
        ENNReal.ofReal (2 * R * (4 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1) - 1) * r ^ (n + 1)) =
          ENNReal.ofReal (2 * R * (4 : ℝ) ^ n) *
            ENNReal.ofReal (((2 : ℝ) ^ (n + 1) - 1) * r ^ (n + 1)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [h1, h2]
    calc ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * r ^ n) * ENNReal.ofReal r *
            hypersurfaceArea (n + 1) (Metric.ball p R)
        = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * r ^ n) *
            (ENNReal.ofReal r * hypersurfaceArea (n + 1) (Metric.ball p R)) := by
          rw [mul_assoc]
      _ ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * r ^ n) *
            (ENNReal.ofReal (2 * R * (4 : ℝ) ^ n) *
              hypersurfaceArea (n + 1) (Metric.ball p (2 * r) \ Metric.ball p r)) := by
          gcongr
      _ = ENNReal.ofReal (2 * R * (4 : ℝ) ^ n) *
            (ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * r ^ n) *
              hypersurfaceArea (n + 1) (Metric.ball p (2 * r) \ Metric.ball p r)) := by
          rw [mul_left_comm]
      _ ≤ ENNReal.ofReal (2 * R * (4 : ℝ) ^ n) *
            (ENNReal.ofReal (((2 : ℝ) ^ (n + 1) - 1) * r ^ (n + 1)) *
              hypersurfaceArea n (frontier (Metric.ball p r))) := by
          gcongr
      _ = ENNReal.ofReal (2 * R * (4 : ℝ) ^ n) *
            ENNReal.ofReal (((2 : ℝ) ^ (n + 1) - 1) * r ^ (n + 1)) *
              hypersurfaceArea n (frontier (Metric.ball p r)) := by
          rw [← mul_assoc]
  have hstep1 :
      ENNReal.ofReal (r ^ (n + 1)) *
          (ENNReal.ofReal ((n + 1 : ℕ) : ℝ) * hypersurfaceArea (n + 1) (Metric.ball p R)) ≤
        ENNReal.ofReal (r ^ (n + 1)) *
          (ENNReal.ofReal (2 * R * (4 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1) - 1)) *
            hypersurfaceArea n (frontier (Metric.ball p r))) := by
    have hl :
        ENNReal.ofReal (r ^ (n + 1)) * ENNReal.ofReal ((n + 1 : ℕ) : ℝ) =
          ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) := by
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
    have hr' :
        ENNReal.ofReal (r ^ (n + 1)) *
            ENNReal.ofReal (2 * R * (4 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1) - 1)) =
          ENNReal.ofReal (2 * R * (4 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1) - 1) * r ^ (n + 1)) := by
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
    simpa only [← mul_assoc, hl, hr'] using hchain
  have hrpow_ne0 : ENNReal.ofReal (r ^ (n + 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hr_pos (n + 1))).ne'
  have hcancel :
      ENNReal.ofReal ((n + 1 : ℕ) : ℝ) * hypersurfaceArea (n + 1) (Metric.ball p R) ≤
        ENNReal.ofReal (2 * R * (4 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1) - 1)) *
          hypersurfaceArea n (frontier (Metric.ball p r)) :=
    (ENNReal.mul_le_mul_iff_right hrpow_ne0 ENNReal.ofReal_ne_top).mp hstep1
  have hstep2 :
      ENNReal.ofReal (2 * R * (4 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1) - 1)) * ENNReal.ofReal c ≤
        ENNReal.ofReal (2 * R * (4 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1) - 1)) *
          hypersurfaceArea n (frontier (Metric.ball p r)) := by
    have hmul :
        ENNReal.ofReal (2 * R * (4 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1) - 1)) * ENNReal.ofReal c =
          ENNReal.ofReal ((n + 1 : ℕ) : ℝ) * ENNReal.ofReal v := by
      rw [← ENNReal.ofReal_mul hden_pos.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [c]
      field_simp [hden_pos.ne']
    rw [hmul]
    exact (mul_le_mul_right hv_le _).trans hcancel
  have hden_ne0 : ENNReal.ofReal (2 * R * (4 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1) - 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hden_pos).ne'
  exact (ENNReal.mul_le_mul_iff_right hden_ne0 ENNReal.ofReal_ne_top).mp hstep2

end OMA.R_mo_77558_R1
