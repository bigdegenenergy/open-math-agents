import OMAStatements.S_mo_132327

open OMA.S_mo_132327
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology ContDiff Manifold

namespace OMA.P_mo_132327

private lemma convex_range_halfSpace (d : ℕ) [NeZero d] :
    Convex ℝ (range (𝓡∂ d)) := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact convex_halfSpace_ge (EuclideanSpace.proj (0 : Fin d)).isLinear 0

private lemma frontier_range_halfSpace_measure_zero (d : ℕ) [NeZero d] :
    (μH[(d : ℝ)] : Measure (E d)) (frontier (range (𝓡∂ d))) = 0 := by
  have hfin : Module.finrank ℝ (E d) = d := finrank_euclideanSpace_fin
  have hhaar : Measure.IsAddHaarMeasure (μH[(d : ℝ)] : Measure (E d)) := by
    rw [← hfin]
    infer_instance
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  let L : Submodule ℝ (E d) := LinearMap.ker (EuclideanSpace.proj (0 : Fin d)).toLinearMap
  have hL : L ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single (0 : Fin d) (1 : ℝ) ∈ L := by
      rw [htop]; trivial
    simp [L, LinearMap.mem_ker] at hmem
  have hset : {y : E d | 0 = y 0} = (L : Set (E d)) := by
    ext y
    simp [L, LinearMap.mem_ker, eq_comm]
  rw [hset]
  exact Measure.addHaar_submodule _ L hL

private lemma exists_chart_lipschitz_nhds {d : ℕ} [NeZero d] {S : Set (E (d + 1))}
    [ChartedSpace (EuclideanHalfSpace d) S]
    {l : ℕ∞ω} [IsManifold (𝓡∂ d) l S] (hl : 1 ≤ l)
    (hemb : ContMDiff (𝓡∂ d) 𝓘(ℝ, E (d + 1)) l (Subtype.val : S → E (d + 1)))
    (x : S) :
    ∃ (K : ℝ≥0) (t : Set (E d)),
      t ∈ 𝓝[range (𝓡∂ d)] (extChartAt (𝓡∂ d) x x) ∧
      t ⊆ (extChartAt (𝓡∂ d) x).target ∧
      t ⊆ Metric.closedBall (extChartAt (𝓡∂ d) x x) 1 ∧
      LipschitzOnWith K (Subtype.val ∘ (extChartAt (𝓡∂ d) x).symm) t := by
  have hemb1 : ContMDiff (𝓡∂ d) 𝓘(ℝ, E (d + 1)) 1 (Subtype.val : S → E (d + 1)) :=
    hemb.of_le hl
  have hcd : ContDiffWithinAt ℝ 1 (Subtype.val ∘ (extChartAt (𝓡∂ d) x).symm)
      (range (𝓡∂ d)) (extChartAt (𝓡∂ d) x x) := by
    have h := (contMDiffAt_iff.mp (hemb1 x)).2
    simpa [extChartAt_model_space_eq_id, chartAt_self_eq, Function.comp_assoc] using h
  obtain ⟨K, t₀, ht₀, hlip⟩ := hcd.exists_lipschitzOnWith (convex_range_halfSpace d)
  have htar : (extChartAt (𝓡∂ d) x).target ∈ 𝓝[range (𝓡∂ d)] (extChartAt (𝓡∂ d) x x) :=
    extChartAt_target_mem_nhdsWithin (I := 𝓡∂ d) x
  have hball : Metric.closedBall (extChartAt (𝓡∂ d) x x) 1 ∈
      𝓝[range (𝓡∂ d)] (extChartAt (𝓡∂ d) x x) :=
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds _ zero_lt_one)
  refine ⟨K, t₀ ∩ (extChartAt (𝓡∂ d) x).target ∩ Metric.closedBall (extChartAt (𝓡∂ d) x x) 1,
    Filter.inter_mem (Filter.inter_mem ht₀ htar) hball,
    fun _ h => h.1.2, fun _ h => h.2, hlip.mono (fun _ h => h.1.1)⟩

private lemma isLocallyFiniteMeasure_hausdorff {d : ℕ} [NeZero d] {S : Set (E (d + 1))}
    [ChartedSpace (EuclideanHalfSpace d) S]
    {l : ℕ∞ω} [IsManifold (𝓡∂ d) l S] (hl : 1 ≤ l)
    (hemb : ContMDiff (𝓡∂ d) 𝓘(ℝ, E (d + 1)) l (Subtype.val : S → E (d + 1))) :
    IsLocallyFiniteMeasure (μH[(d : ℝ)] : Measure S) := by
  have hfin : Module.finrank ℝ (E d) = d := finrank_euclideanSpace_fin
  have hhaar : Measure.IsAddHaarMeasure (μH[(d : ℝ)] : Measure (E d)) := by
    rw [← hfin]
    infer_instance
  refine ⟨fun x => ?_⟩
  obtain ⟨K, t, ht, htar, hball, hlip⟩ := exists_chart_lipschitz_nhds hl hemb x
  let e := extChartAt (𝓡∂ d) x
  have hnhds : e.symm '' t ∈ 𝓝 x := by
    rcases mem_nhdsWithin.mp ht with ⟨u, hu_open, hxu, hut⟩
    have hpre : e ⁻¹' t ∩ e.source ∈ 𝓝 x :=
      Filter.mem_of_superset
        (Filter.inter_mem
          ((continuousAt_extChartAt (I := 𝓡∂ d) x).preimage_mem_nhds (hu_open.mem_nhds hxu))
          (extChartAt_source_mem_nhds (I := 𝓡∂ d) x))
        fun y hy => ⟨hut ⟨hy.1, (extChartAt_target_subset_range x) (e.mapsTo hy.2)⟩, hy.2⟩
    refine Filter.mem_of_superset hpre fun y hy => ?_
    exact ⟨e y, hy.1, e.left_inv hy.2⟩
  refine ⟨e.symm '' t, hnhds, ?_⟩
  have hiso : Isometry (Subtype.val : S → E (d + 1)) := isometry_subtype_coe
  rw [← hiso.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg d))]
  rw [Set.image_image]
  have hle := hlip.hausdorffMeasure_image_le (Nat.cast_nonneg d)
  have hμt : (μH[(d : ℝ)] : Measure (E d)) t < ⊤ :=
    (measure_mono hball).trans_lt (isCompact_closedBall _ _).measure_lt_top
  refine lt_of_le_of_lt hle ?_
  rw [ENNReal.rpow_natCast]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hμt

private lemma hausdorffMeasure_boundary_eq_zero {d : ℕ} [NeZero d] {S : Set (E (d + 1))}
    [ChartedSpace (EuclideanHalfSpace d) S]
    {l : ℕ∞ω} [IsManifold (𝓡∂ d) l S] (hl : 1 ≤ l)
    (hemb : ContMDiff (𝓡∂ d) 𝓘(ℝ, E (d + 1)) l (Subtype.val : S → E (d + 1))) :
    (μH[(d : ℝ)] : Measure S) ((𝓡∂ d).boundary S) = 0 := by
  have hl0 : l ≠ 0 := by
    intro h
    rw [h] at hl
    exact absurd hl (by decide)
  have hloc : ∀ x ∈ (𝓡∂ d).boundary S,
      ∃ V : Set S, IsOpen V ∧ x ∈ V ∧
        (μH[(d : ℝ)] : Measure S) (V ∩ (𝓡∂ d).boundary S) = 0 := by
    intro x _
    obtain ⟨K, t, ht, htar, _, hlip⟩ := exists_chart_lipschitz_nhds hl hemb x
    let e := extChartAt (𝓡∂ d) x
    rcases mem_nhdsWithin.mp ht with ⟨u, hu_open, hxu, hut⟩
    have hpre : e ⁻¹' t ∩ e.source ∈ 𝓝 x :=
      Filter.mem_of_superset
        (Filter.inter_mem
          ((continuousAt_extChartAt (I := 𝓡∂ d) x).preimage_mem_nhds (hu_open.mem_nhds hxu))
          (extChartAt_source_mem_nhds (I := 𝓡∂ d) x))
        fun y hy => ⟨hut ⟨hy.1, (extChartAt_target_subset_range x) (e.mapsTo hy.2)⟩, hy.2⟩
    obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp hpre
    refine ⟨V, hVopen, hxV, ?_⟩
    have hsub : V ∩ (𝓡∂ d).boundary S ⊆ e.symm '' (t ∩ frontier (range (𝓡∂ d))) := by
      intro y ⟨hyV, hyB⟩
      have hyt : e y ∈ t := (hVsub hyV).1
      have hysrc : y ∈ (chartAt (EuclideanHalfSpace d) x).source := by
        simpa [e, extChartAt_source] using (hVsub hyV).2
      have hfr_tar : e y ∈ frontier e.target :=
        ((𝓡∂ d).isBoundaryPoint_iff_of_mem_atlas (n := l) hl0
          (chart_mem_atlas (EuclideanHalfSpace d) x) hysrc).mp hyB
      have hfr_range : e y ∈ frontier (range (𝓡∂ d)) := by
        have hnotint : e y ∉ interior (range (𝓡∂ d)) := by
          intro hint
          have hmem_int : e y ∈ interior e.target := by
            have hopen_pre : IsOpen ((𝓡∂ d).symm ⁻¹' (chartAt (EuclideanHalfSpace d) x).target) :=
              (chartAt (EuclideanHalfSpace d) x).open_target.preimage (𝓡∂ d).continuous_symm
            have htar_eq : e.target =
                (𝓡∂ d).symm ⁻¹' (chartAt (EuclideanHalfSpace d) x).target ∩ range (𝓡∂ d) := by
              simp [e, extChartAt_target, Set.inter_comm]
            rw [htar_eq, interior_inter, hopen_pre.interior_eq]
            refine ⟨?_, hint⟩
            have hy_tar := e.mapsTo (hVsub hyV).2
            rw [htar_eq] at hy_tar
            exact hy_tar.1
          exact hfr_tar.2 hmem_int
        exact ⟨subset_closure (e.mapsTo (hVsub hyV).2 |> fun h => (extChartAt_target_subset_range x) h),
          hnotint⟩
      exact ⟨e y, ⟨hyt, hfr_range⟩, e.left_inv (hVsub hyV).2⟩
    have hzero : (μH[(d : ℝ)] : Measure S) (e.symm '' (t ∩ frontier (range (𝓡∂ d)))) = 0 := by
      have hiso : Isometry (Subtype.val : S → E (d + 1)) := isometry_subtype_coe
      rw [← hiso.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg d)), Set.image_image]
      have hle := (hlip.mono (Set.inter_subset_left (t := frontier (range (𝓡∂ d))))).hausdorffMeasure_image_le
        (Nat.cast_nonneg d)
      have hμ0 : (μH[(d : ℝ)] : Measure (E d)) (t ∩ frontier (range (𝓡∂ d))) = 0 :=
        measure_mono_null Set.inter_subset_right (frontier_range_halfSpace_measure_zero d)
      rw [hμ0, mul_zero] at hle
      exact nonpos_iff_eq_zero.mp hle
    exact measure_mono_null hsub hzero
  choose V hVopen hxV hVzero using hloc
  let Ucov : Set S := ⋃ x : (𝓡∂ d).boundary S, V x.1 x.2
  obtain ⟨c, hc_count, hUeq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : (𝓡∂ d).boundary S => V x.1 x.2)
      (fun x => hVopen x.1 x.2)
  have hsub : (𝓡∂ d).boundary S ⊆ ⋃ x ∈ c, V x.1 x.2 ∩ (𝓡∂ d).boundary S := by
    intro y hy
    have hyU : y ∈ Ucov := Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxV y hy⟩
    dsimp only [Ucov] at hyU
    rw [← hUeq] at hyU
    obtain ⟨x, hxc, hyVx⟩ := Set.mem_iUnion₂.mp hyU
    exact Set.mem_iUnion₂.mpr ⟨x, hxc, hyVx, hy⟩
  refine measure_mono_null hsub ?_
  exact measure_biUnion_null_iff hc_count |>.mpr fun x _ => hVzero x.1 x.2

private lemma c1Test_imp_h1 {d : ℕ} [NeZero d] {S : Set (E (d + 1))}
    [ChartedSpace (EuclideanHalfSpace d) S]
    {μ : Measure S} [IsLocallyFiniteMeasure μ]
    {U : Set S} {g : S → ℝ} (hg : C1Test U g) :
    H1 μ g := by
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨F, hF, hFeq⟩ := hg.2.2 x
    exact (hF.continuous.comp continuous_subtype_val).continuousAt.congr hFeq
  have hg_memLp : MemLp g 2 μ := hg_cont.memLp_of_hasCompactSupport hg.1
  have hloc_lip : ∀ x : S, ∃ (L : ℝ≥0) (V : Set S), IsOpen V ∧ x ∈ V ∧ LipschitzOnWith L g V := by
    intro x
    obtain ⟨F, hF, hFeq⟩ := hg.2.2 x
    obtain ⟨L, W, hW, hFlip⟩ := hF.contDiffAt.exists_lipschitzOnWith
    have hnhds : Subtype.val ⁻¹' W ∩ {y : S | F y.1 = g y} ∈ 𝓝 x :=
      Filter.inter_mem (continuous_subtype_val.continuousAt.preimage_mem_nhds hW) hFeq
    obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp hnhds
    refine ⟨L, V, hVopen, hxV, ?_⟩
    intro y hy z hz
    rw [← (hVsub hy).2, ← (hVsub hz).2]
    exact hFlip (hVsub hy).1 (hVsub hz).1
  choose L V hVopen hxV hVlip using hloc_lip
  let K := tsupport g
  have hK_compact : IsCompact K := hg.1
  obtain ⟨s, hs⟩ := hK_compact.elim_nhds_subcover V (fun x _ => (hVopen x).mem_nhds (hxV x))
  classical
  let Lmax : ℝ≥0 := s.sup L
  let b : S → ℝ≥0 := fun x => if x ∈ K then Lmax else 0
  have hlb : LocalBound g b := by
    intro x
    by_cases hxK : x ∈ K
    · obtain ⟨y, hys, hxy⟩ := Set.mem_iUnion₂.mp (hs.2 hxK)
      refine ⟨V y, (hVopen y).mem_nhds hxy, ?_⟩
      have hle : L y ≤ b x := by
        simp [b, hxK, Lmax]
        exact Finset.le_sup hys
      exact (hVlip y).weaken hle
    · refine ⟨Kᶜ, (isClosed_tsupport g).isOpen_compl.mem_nhds hxK, ?_⟩
      have hzero : ∀ y ∈ Kᶜ, g y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
      intro y hy z hz
      simp [b, hxK, hzero y hy, hzero z hz]
  have hb_eq : (fun x => (b x : ℝ)) = K.indicator (fun _ => (Lmax : ℝ)) := by
    ext x
    by_cases hx : x ∈ K <;> simp [b, hx]
  have hb_memLp : MemLp (fun x => (b x : ℝ)) 2 μ := by
    rw [hb_eq]
    exact memLp_indicator_const 2 (isClosed_tsupport g).measurableSet (Lmax : ℝ)
      (Or.inr hK_compact.measure_lt_top.ne)
  refine ⟨hg_memLp, eLpNorm (fun x => (b x : ℝ)) 2 μ, hb_memLp.eLpNorm_lt_top, ?_⟩
  intro ε hε
  refine ⟨g, b, hg_memLp, hlb, hb_memLp, le_rfl, ?_⟩
  simpa using hε

set_option maxHeartbeats 800000 in
private lemma dense_c1Test_in_L2 {d : ℕ} [NeZero d] {S : Set (E (d + 1))}
    [ChartedSpace (EuclideanHalfSpace d) S]
    {l : ℕ∞ω} [IsManifold (𝓡∂ d) l S] (hl : 1 ≤ l)
    (hemb : ContMDiff (𝓡∂ d) 𝓘(ℝ, E (d + 1)) l (Subtype.val : S → E (d + 1))) :
    let μ : Measure S := μH[(d : ℝ)]
    let U := (𝓡∂ d).interior S
    ∀ f : S → ℝ, MemLp f 2 μ → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ g, C1Test U g ∧ H1 μ g ∧ eLpNorm (f - g) 2 μ < ε := by
  intro μ U f hf ε hε
  have hl0 : l ≠ 0 := by
    intro h
    rw [h] at hl
    exact absurd hl (by decide)
  have hhalf_closed : IsClosed {x : E d | 0 ≤ x 0} :=
    isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin d)).continuous
  haveI : LocallyCompactSpace (EuclideanHalfSpace d) := hhalf_closed.locallyCompactSpace
  haveI : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace d) S
  haveI : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_hausdorff hl hemb
  have hU_open : IsOpen U := (𝓡∂ d).isOpen_interior (n := l) hl0
  have hμ_compl : μ Uᶜ = 0 := by
    rw [ModelWithCorners.compl_interior]
    exact hausdorffMeasure_boundary_eq_zero hl hemb
  let μU : Measure U := μH[(d : ℝ)]
  have hmp : MeasurePreserving (Subtype.val : U → S) μU μ := by
    refine ⟨continuous_subtype_val.measurable, ?_⟩
    ext A hA
    rw [Measure.map_apply continuous_subtype_val.measurable hA]
    have hiso : Isometry (Subtype.val : U → S) := isometry_subtype_coe
    rw [← hiso.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg d))]
    have himg : (Subtype.val : U → S) '' (Subtype.val ⁻¹' A) = A ∩ U := by
      ext x
      simp [and_comm]
    rw [himg]
    have hdiff : μ (A \ (A ∩ U)) = 0 :=
      measure_mono_null (fun x hx => fun hxU => hx.2 ⟨hx.1, hxU⟩) hμ_compl
    have hle1 : μ (A ∩ U) ≤ μ A := measure_mono Set.inter_subset_left
    have hle2 : μ A ≤ μ (A ∩ U) + μ (A \ (A ∩ U)) := by
      have hsub : A ⊆ (A ∩ U) ∪ (A \ (A ∩ U)) := fun x hx =>
        by_cases (fun h : x ∈ A ∩ U => Or.inl h) (fun h => Or.inr ⟨hx, h⟩)
      exact (measure_mono hsub).trans (measure_union_le _ _)
    rw [hdiff, add_zero] at hle2
    exact le_antisymm hle1 hle2
  haveI : LocallyCompactSpace U := hU_open.locallyCompactSpace
  haveI : SigmaCompactSpace U := inferInstance
  haveI : IsLocallyFiniteMeasure μU := by
    refine ⟨fun x => ?_⟩
    obtain ⟨V, hV, hμV⟩ := IsLocallyFiniteMeasure.finiteAtNhds (μ := μ) x.1
    refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt.preimage_mem_nhds hV, ?_⟩
    have hiso : Isometry (Subtype.val : U → S) := isometry_subtype_coe
    rw [← hiso.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg d))]
    exact (measure_mono (Set.image_preimage_subset _ _)).trans_lt hμV
  haveI : μU.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μU
  have hfU : MemLp (f ∘ (Subtype.val : U → S)) 2 μU := hf.comp_measurePreserving hmp
  let ε' : ℝ≥0∞ := min (ε / 3) 1
  have hε'_pos : 0 < ε' := lt_min (ENNReal.div_pos hε.ne' (by norm_num)) one_pos
  have hε'_ne_top : ε' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hε'_sum : ε' + ε' < ε := by
    by_cases hεtop : ε = ⊤
    · rw [hεtop]
      exact ENNReal.add_lt_top.mpr ⟨hε'_ne_top.lt_top, hε'_ne_top.lt_top⟩
    · have hle : ε' + ε' ≤ ε / 3 + ε / 3 := add_le_add (min_le_left _ _) (min_le_left _ _)
      refine lt_of_le_of_lt hle ?_
      have h3 : ε / 3 + ε / 3 + ε / 3 = ε := by
        simp only [div_eq_mul_inv]
        rw [← add_mul, ← add_mul]
        have : ε + ε + ε = ε * 3 := by ring
        rw [this, mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
      have hpos3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
      have hne3 : ε / 3 + ε / 3 ≠ ⊤ := by
        apply ENNReal.add_ne_top.mpr
        constructor <;> exact ENNReal.div_ne_top hεtop (by norm_num)
      calc ε / 3 + ε / 3 < ε / 3 + ε / 3 + ε / 3 := ENNReal.lt_add_right hne3 hpos3.ne'
        _ = ε := h3
  obtain ⟨hU, hhU_supp, hhU_dist, hhU_cont, _⟩ :=
    hfU.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε'_pos.ne'
  classical
  let h : S → ℝ := fun x => if hx : x ∈ U then hU ⟨x, hx⟩ else 0
  have hK_compact : IsCompact ((Subtype.val : U → S) '' tsupport hU) :=
    hhU_supp.image continuous_subtype_val
  have hh_cont : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxU : x ∈ U
    · have hopen : Topology.IsOpenEmbedding (Subtype.val : U → S) :=
        hU_open.isOpenEmbedding_subtypeVal
      have hcomp : h ∘ (Subtype.val : U → S) = hU := by
        ext y
        simp [h, y.2]
      exact (hopen.continuousAt_iff (x := ⟨x, hxU⟩)).mp (by rw [hcomp]; exact hhU_cont.continuousAt)
    · have hx_not : x ∉ (Subtype.val : U → S) '' tsupport hU := by
        rintro ⟨y, _, rfl⟩
        exact hxU y.2
      have hnhds : ((Subtype.val : U → S) '' tsupport hU)ᶜ ∈ 𝓝 x :=
        hK_compact.isClosed.isOpen_compl.mem_nhds hx_not
      have hzero : h =ᶠ[𝓝 x] 0 := by
        refine Filter.mem_of_superset hnhds fun y hy => ?_
        change h y = 0
        dsimp only [h]
        by_cases hyU : y ∈ U
        · rw [dif_pos hyU]
          exact image_eq_zero_of_notMem_tsupport fun hmem => hy ⟨⟨y, hyU⟩, hmem, rfl⟩
        · rw [dif_neg hyU]
      exact continuousAt_const.congr hzero.symm
  have hh_memLp : MemLp h 2 μ :=
    hh_cont.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK_compact fun x hx => by
        by_cases hxU : x ∈ U
        · refine ⟨⟨x, hxU⟩, subset_tsupport hU ?_, rfl⟩
          simpa [Function.mem_support, h, hxU] using hx
        · exfalso
          simp [Function.mem_support, h, hxU] at hx)
  have hfh_dist : eLpNorm (f - h) 2 μ ≤ ε' := by
    have hcomp : (f - h) ∘ (Subtype.val : U → S) = f ∘ (Subtype.val : U → S) - hU := by
      ext y
      simp [h, y.2]
    rw [← eLpNorm_comp_measurePreserving (hf.sub hh_memLp).aestronglyMeasurable hmp, hcomp]
    exact hhU_dist
  obtain ⟨KU', hKU'_compact, hKU_sub⟩ := exists_compact_superset hhU_supp
  let V_S : Set S := (Subtype.val : U → S) '' interior KU'
  let K' : Set S := (Subtype.val : U → S) '' KU'
  have hVS_open : IsOpen V_S := hU_open.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
  have hK'_compact : IsCompact K' := hKU'_compact.image continuous_subtype_val
  have hK'_sub_U : K' ⊆ U := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  have hK_sub_VS : (Subtype.val : U → S) '' tsupport hU ⊆ V_S :=
    Set.image_mono hKU_sub
  have hVS_sub_K' : V_S ⊆ K' := Set.image_mono interior_subset
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hVS_open
  let K0_amb : Set (E (d + 1)) := (Subtype.val : S → E (d + 1)) '' ((Subtype.val : U → S) '' tsupport hU)
  have hK0_amb_closed : IsClosed K0_amb := (hK_compact.image continuous_subtype_val).isClosed
  have hdisj : Disjoint Wᶜ K0_amb := by
    rw [Set.disjoint_left]
    rintro y hyW ⟨x, hxK0, rfl⟩
    have hxVS : x ∈ V_S := hK_sub_VS hxK0
    rw [← hW_eq] at hxVS
    exact hyW hxVS
  obtain ⟨ψ, hψ0, hψ1, hψIcc⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓘(ℝ, E (d + 1))) (n := (1 : ℕ∞))
      hW_open.isClosed_compl hK0_amb_closed hdisj
  have hψ_cd : ContDiff ℝ 1 (ψ : E (d + 1) → ℝ) := by
    have h := contMDiff_iff_contDiff.mp ψ.contMDiff
    simpa using h
  haveI : CompactSpace K' := isCompact_iff_compactSpace.mp hK'_compact
  let eK' : K' → E (d + 1) := fun x => x.1.1
  have heK'_cont : Continuous eK' := continuous_subtype_val.comp continuous_subtype_val
  have heK'_inj : Function.Injective eK' := fun a b hab => Subtype.ext (Subtype.ext hab)
  have heK'_closed : Topology.IsClosedEmbedding eK' :=
    heK'_cont.isClosedEmbedding heK'_inj
  let hK'_map : C(K', ℝ) := ⟨fun x => h x.1, hh_cont.comp continuous_subtype_val⟩
  obtain ⟨H, hH_eq⟩ := hK'_map.exists_extension heK'_closed
  have hH_on : ∀ x ∈ K', H x.1 = h x := fun x hx =>
    congr_fun (congr_arg DFunLike.coe hH_eq) ⟨x, hx⟩
  let K'_amb : Set (E (d + 1)) := (Subtype.val : S → E (d + 1)) '' K'
  have hK'_amb_compact : IsCompact K'_amb := hK'_compact.image continuous_subtype_val
  let M : ℝ≥0∞ := (μ K') ^ (1 / 2 : ℝ)
  have hM_lt_top : M < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK'_compact.measure_lt_top.ne
  let δ_enn : ℝ≥0∞ := ε' / (M + 1)
  have hM1_ne_top : M + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hM_lt_top.ne, ENNReal.one_ne_top⟩
  have hM1_pos : (0 : ℝ≥0∞) < M + 1 := lt_of_lt_of_le one_pos le_add_self
  have hδ_pos : 0 < δ_enn := ENNReal.div_pos hε'_pos.ne' hM1_ne_top
  have hδ_ne_top : δ_enn ≠ ⊤ := ENNReal.div_ne_top hε'_ne_top hM1_pos.ne'
  let δ : ℝ := δ_enn.toReal
  have hδ_real_pos : 0 < δ := ENNReal.toReal_pos hδ_pos.ne' hδ_ne_top
  have hδ_mul : ENNReal.ofReal δ * M ≤ ε' := by
    rw [ENNReal.ofReal_toReal hδ_ne_top]
    calc (ε' / (M + 1)) * M ≤ (ε' / (M + 1)) * (M + 1) := by gcongr; exact le_self_add
      _ = ε' := ENNReal.div_mul_cancel hM1_pos.ne' hM1_ne_top
  have hH_uc : UniformContinuousOn H (Metric.cthickening 1 K'_amb) :=
    hK'_amb_compact.cthickening.uniformContinuousOn_of_continuous H.continuous.continuousOn
  obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuousOn_iff.mp hH_uc δ hδ_real_pos
  obtain ⟨F, hF_cd_inf, hF_dist⟩ :=
    H.continuous.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min one_pos hr_pos)
  have hF_on : ∀ y ∈ K'_amb, dist (F y) (H y) ≤ δ := fun y hy =>
    hF_dist y δ fun z hz => by
      rw [Metric.mem_ball, lt_min_iff] at hz
      exact (hr z (Metric.mem_cthickening_of_dist_le _ y _ _ hy hz.1.le)
        y (Metric.self_subset_cthickening _ hy) hz.2).le
  have hF_cd : ContDiff ℝ 1 F := hF_cd_inf.of_le (by simp)
  let G : E (d + 1) → ℝ := fun y => ψ y * F y
  have hG_cd : ContDiff ℝ 1 G := hψ_cd.mul hF_cd
  let g : S → ℝ := G ∘ Subtype.val
  have hg_supp_sub : Function.support g ⊆ K' := by
    intro x hx
    by_contra hxK'
    have hxVS : x ∉ V_S := fun hmem => hxK' (hVS_sub_K' hmem)
    have hxW : x.1 ∈ Wᶜ := by
      rw [Set.mem_compl_iff]
      intro hmem
      exact hxVS (hW_eq ▸ hmem)
    have hψx : ψ x.1 = 0 := hψ0.self_of_nhdsSet x.1 hxW
    exact hx (by simp [g, G, hψx])
  have hg_test : C1Test U g := by
    refine ⟨HasCompactSupport.of_support_subset_isCompact hK'_compact hg_supp_sub,
      (closure_minimal hg_supp_sub hK'_compact.isClosed).trans hK'_sub_U,
      fun x => ⟨G, hG_cd, EventuallyEq.rfl⟩⟩
  have hg_h1 : H1 μ g := c1Test_imp_h1 hg_test
  have hhg_bound : ∀ x : S, ‖(h - g) x‖ ≤ ‖K'.indicator (fun _ => δ) x‖ := by
    intro x
    by_cases hxK' : x ∈ K'
    · rw [Set.indicator_of_mem hxK', Real.norm_of_nonneg hδ_real_pos.le]
      by_cases hxK0 : x ∈ (Subtype.val : U → S) '' tsupport hU
      · have hψx : ψ x.1 = 1 := hψ1.self_of_nhdsSet x.1 ⟨x, hxK0, rfl⟩
        have hHx : H x.1 = h x := hH_on x hxK'
        have hFx : dist (F x.1) (H x.1) ≤ δ := hF_on x.1 ⟨x, hxK', rfl⟩
        rw [Pi.sub_apply, Real.norm_eq_abs, ← hHx]
        change |H x.1 - ψ x.1 * F x.1| ≤ δ
        rw [hψx, one_mul, abs_sub_comm]
        rwa [Real.dist_eq] at hFx
      · have hhx : h x = 0 := by
          dsimp only [h]
          by_cases hxU : x ∈ U
          · rw [dif_pos hxU]
            exact image_eq_zero_of_notMem_tsupport fun hmem => hxK0 ⟨⟨x, hxU⟩, hmem, rfl⟩
          · rw [dif_neg hxU]
        have hHx : H x.1 = 0 := by rw [hH_on x hxK', hhx]
        have hFx : |F x.1| ≤ δ := by
          have := hF_on x.1 ⟨x, hxK', rfl⟩
          rw [hHx, Real.dist_eq, sub_zero] at this
          exact this
        have hψx := hψIcc x.1
        rw [Pi.sub_apply, hhx, zero_sub, norm_neg]
        change |ψ x.1 * F x.1| ≤ δ
        rw [abs_mul, abs_of_nonneg hψx.1]
        calc ψ x.1 * |F x.1| ≤ 1 * δ := mul_le_mul hψx.2 hFx (abs_nonneg _) zero_le_one
          _ = δ := one_mul δ
    · rw [Set.indicator_of_notMem hxK', norm_zero]
      have hgx : g x = 0 := by
        by_contra hne
        exact hxK' (hg_supp_sub hne)
      have hhx : h x = 0 := by
        dsimp only [h]
        by_cases hxU : x ∈ U
        · rw [dif_pos hxU]
          exact image_eq_zero_of_notMem_tsupport fun hmem =>
            hxK' (hVS_sub_K' (hK_sub_VS ⟨⟨x, hxU⟩, hmem, rfl⟩))
        · rw [dif_neg hxU]
      rw [Pi.sub_apply, hhx, hgx, sub_self, norm_zero]
  have hhg_dist : eLpNorm (h - g) 2 μ ≤ ε' := by
    have hle1 : eLpNorm (h - g) 2 μ ≤ eLpNorm (K'.indicator (fun _ => δ)) 2 μ :=
      eLpNorm_mono hhg_bound
    have hle2 : eLpNorm (K'.indicator (fun _ => δ)) 2 μ ≤ ‖δ‖ₑ * (μ K') ^ (1 / (2 : ℝ≥0∞).toReal) :=
      eLpNorm_indicator_const_le (s := K') (c := δ) (p := 2) (μ := μ)
    have hnormδ : ‖δ‖ₑ = ENNReal.ofReal δ := by
      rw [Real.enorm_eq_ofReal hδ_real_pos.le]
    have htoReal2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [hnormδ, htoReal2] at hle2
    exact (hle1.trans hle2).trans hδ_mul
  refine ⟨g, hg_test, hg_h1, ?_⟩
  have hfg_eq : f - g = (f - h) + (h - g) := by
    ext x
    simp
  rw [hfg_eq]
  have htri := eLpNorm_add_le (hf.sub hh_memLp).aestronglyMeasurable
    (hh_memLp.sub hg_h1.1).aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  exact (htri.trans (add_le_add hfh_dist hhg_dist)).trans_lt hε'_sum

end OMA.P_mo_132327

theorem OMA.solution : type_of% @OMA.S_mo_132327.main := by
  intro d _ S _ l _ hl hemb _himm
  dsimp only
  haveI : IsLocallyFiniteMeasure (μH[(d : ℝ)] : Measure S) :=
    OMA.P_mo_132327.isLocallyFiniteMeasure_hausdorff hl hemb
  exact ⟨OMA.P_mo_132327.hausdorffMeasure_boundary_eq_zero hl hemb,
    fun g hg => OMA.P_mo_132327.c1Test_imp_h1 hg,
    OMA.P_mo_132327.dense_c1Test_in_L2 hl hemb⟩
