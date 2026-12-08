import OMAStatements.S_mo_464387

open OMA.S_mo_464387 Set Manifold Topology Metric Filter WithLp
open scoped Manifold InnerProductSpace ContDiff Topology

namespace OMA.P_mo_464387

noncomputable def mk2 (x y : ℝ) : E 2 := toLp 2 ![x, y]

noncomputable def mk3 (x y z : ℝ) : E 3 := toLp 2 ![x, y, z]

@[simp] lemma mk2_zero (x y : ℝ) : (mk2 x y) 0 = x := rfl
@[simp] lemma mk2_one (x y : ℝ) : (mk2 x y) 1 = y := rfl

@[simp] lemma mk3_zero (x y z : ℝ) : (mk3 x y z) 0 = x := rfl
@[simp] lemma mk3_one (x y z : ℝ) : (mk3 x y z) 1 = y := rfl
@[simp] lemma mk3_two (x y z : ℝ) : (mk3 x y z) 2 = z := rfl

lemma continuous_mk2 : Continuous (fun p : ℝ × ℝ => mk2 p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  have h1 : Continuous (fun q : ℝ × ℝ => (Fin.cons q.1 (Fin.cons q.2 finZeroElim) : Fin 2 → ℝ)) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  exact ((PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.continuous.comp h1).continuousAt

lemma continuous_mk3 : Continuous (fun p : ℝ × ℝ × ℝ => mk3 p.1 p.2.1 p.2.2) := by
  have h1 : Continuous (fun q : ℝ × ℝ × ℝ => (![q.1, q.2.1, q.2.2] : Fin 3 → ℝ)) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  exact (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.continuous.comp h1

noncomputable def projXY : E 3 →L[ℝ] E 2 :=
  { toFun := fun p => mk2 (p 0) (p 1)
    map_add' := fun a b => by ext i; fin_cases i <;> rfl
    map_smul' := fun c a => by ext i; fin_cases i <;> rfl
    cont := continuous_mk2.comp
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.prodMk (EuclideanSpace.proj (1 : Fin 3)).continuous) }

def cuspS : Set (E 3) := {p | 0 < p 0 ∧ (p 2) ^ 2 = (p 0) ^ 3}

def cuspC : Set (E 3) := {p | 0 ≤ p 0 ∧ (p 2) ^ 2 = (p 0) ^ 3}

lemma mk3_cube_mem_cuspC (t y : ℝ) : mk3 (t ^ 2) y (t ^ 3) ∈ cuspC := by
  refine ⟨sq_nonneg t, ?_⟩
  simp only [mk3_two, mk3_zero]
  ring

lemma mk3_cube_mem_cuspS {t : ℝ} (ht : t ≠ 0) (y : ℝ) : mk3 (t ^ 2) y (t ^ 3) ∈ cuspS := by
  refine ⟨by simp only [mk3_zero]; positivity, ?_⟩
  simp only [mk3_two, mk3_zero]
  ring

lemma closure_cuspS : closure cuspS = cuspC := by
  apply Subset.antisymm
  · apply closure_minimal
    · intro p hp
      exact ⟨le_of_lt hp.1, hp.2⟩
    · have hc1 : IsClosed {p : E 3 | 0 ≤ p 0} :=
        isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 3)).continuous
      have hc2 : IsClosed {p : E 3 | (p 2) ^ 2 = (p 0) ^ 3} :=
        isClosed_eq ((EuclideanSpace.proj (2 : Fin 3)).continuous.pow 2)
          ((EuclideanSpace.proj (0 : Fin 3)).continuous.pow 3)
      exact hc1.inter hc2
  · intro p hp
    by_cases h0 : 0 < p 0
    · exact subset_closure ⟨h0, hp.2⟩
    · have hp0 : p 0 = 0 := le_antisymm (not_lt.mp h0) hp.1
      have hp2 : p 2 = 0 := by
        have hsq : (p 2) ^ 2 = 0 := by rw [hp.2, hp0]; norm_num
        exact sq_eq_zero_iff.mp hsq
      rw [Metric.mem_closure_iff]
      intro ε hε
      set δ : ℝ := min (Real.sqrt (ε / 2)) (min 1 (ε / 2))
      have hδ : 0 < δ := by positivity
      refine ⟨mk3 (δ ^ 2) (p 1) (δ ^ 3), mk3_cube_mem_cuspS (ne_of_gt hδ) (p 1), ?_⟩
      have hδ1 : δ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ2 : δ ≤ Real.sqrt (ε / 2) := min_le_left _ _
      have hδsq : δ ^ 2 ≤ ε / 2 := by
        calc δ ^ 2 ≤ (Real.sqrt (ε / 2)) ^ 2 := by nlinarith
          _ = ε / 2 := Real.sq_sqrt (by linarith)
      have hδcb : δ ^ 3 ≤ ε / 2 := by nlinarith
      rw [dist_eq_norm]
      have hnorm_sq : ‖p - mk3 (δ ^ 2) (p 1) (δ ^ 3)‖ ^ 2 = δ ^ 4 + δ ^ 6 := by
        rw [EuclideanSpace.norm_sq_eq]
        rw [Fin.sum_univ_three]
        simp [hp0, hp2, abs_of_pos hδ]
        ring
      have hlt : δ ^ 4 + δ ^ 6 < ε ^ 2 := by
        have h4 : δ ^ 4 ≤ (ε / 2) ^ 2 := by nlinarith
        have hδ2_le : δ ^ 2 ≤ 1 := by nlinarith
        have h6 : δ ^ 6 ≤ δ ^ 4 := by
          calc δ ^ 6 = δ ^ 4 * δ ^ 2 := by ring
            _ ≤ δ ^ 4 * 1 := mul_le_mul_of_nonneg_left hδ2_le (by positivity)
            _ = δ ^ 4 := mul_one _
        nlinarith
      nlinarith [norm_nonneg (p - mk3 (δ ^ 2) (p 1) (δ ^ 3))]

lemma zero_mem_closure_cuspS : (0 : E 3) ∈ closure cuspS := by
  rw [closure_cuspS]
  exact ⟨le_rfl, by simp⟩

noncomputable def paramT (p : E 3) : ℝ :=
  if 0 ≤ p 2 then Real.sqrt (p 0) else -Real.sqrt (p 0)

lemma paramT_sq {p : E 3} (hp : p ∈ cuspC) : (paramT p) ^ 2 = p 0 := by
  unfold paramT
  split_ifs <;> simp [Real.sq_sqrt hp.1]

lemma paramT_cube {p : E 3} (hp : p ∈ cuspC) : (paramT p) ^ 3 = p 2 := by
  have hsq : (paramT p ^ 3) ^ 2 = (p 2) ^ 2 := by
    calc (paramT p ^ 3) ^ 2 = ((paramT p) ^ 2) ^ 3 := by ring
      _ = (p 0) ^ 3 := by rw [paramT_sq hp]
      _ = (p 2) ^ 2 := hp.2.symm
  unfold paramT at hsq ⊢
  split_ifs at hsq ⊢ with h2
  · have hnn : 0 ≤ (Real.sqrt (p 0)) ^ 3 := by positivity
    nlinarith
  · push_neg at h2
    have hnp : (-Real.sqrt (p 0)) ^ 3 ≤ 0 := by
      have : 0 ≤ (Real.sqrt (p 0)) ^ 3 := by positivity
      linarith [show (-Real.sqrt (p 0)) ^ 3 = -(Real.sqrt (p 0)) ^ 3 by ring]
    nlinarith

lemma paramT_mk3_cube (t y : ℝ) : paramT (mk3 (t ^ 2) y (t ^ 3)) = t := by
  unfold paramT
  simp only [mk3_two, mk3_zero, Real.sqrt_sq_eq_abs]
  split_ifs with h
  · have ht : 0 ≤ t := by
      by_contra hlt
      push_neg at hlt
      have hpos : 0 < -t := neg_pos.mpr hlt
      have : 0 < (-t) ^ 3 := by positivity
      have hneg : (-t) ^ 3 = -(t ^ 3) := by ring
      linarith
    exact abs_of_nonneg ht
  · push_neg at h
    have ht : t < 0 := by
      by_contra hge
      push_neg at hge
      have : 0 ≤ t ^ 3 := by positivity
      linarith
    rw [abs_of_neg ht, neg_neg]

lemma cuspS_two_ne_zero {p : E 3} (hp : p ∈ cuspS) : p 2 ≠ 0 := by
  intro h2
  have : (p 0) ^ 3 = 0 := by rw [← hp.2, h2]; norm_num
  have h0 : p 0 = 0 := by
    have hp0 : 0 < p 0 := hp.1
    have : 0 < (p 0) ^ 3 := by positivity
    linarith
  linarith [hp.1]

lemma continuous_paramT_on_cuspC : Continuous (fun p : closure cuspS => paramT p.1) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε ^ 3 / 4, by positivity, ?_⟩
  intro q hdist
  have hp : p.1 ∈ cuspC := by rw [← closure_cuspS]; exact p.2
  have hq : q.1 ∈ cuspC := by rw [← closure_cuspS]; exact q.2
  have h2 : |q.1 2 - p.1 2| ≤ dist q p := by
    change |q.1 2 - p.1 2| ≤ dist q.1 p.1
    rw [← Real.norm_eq_abs, dist_eq_norm]
    exact PiLp.norm_apply_le (q.1 - p.1) 2
  have hcube : |(paramT q.1) ^ 3 - (paramT p.1) ^ 3| < ε ^ 3 / 4 := by
    rw [paramT_cube hq, paramT_cube hp]
    exact lt_of_le_of_lt h2 hdist
  have hfac : (paramT q.1) ^ 3 - (paramT p.1) ^ 3 =
      (paramT q.1 - paramT p.1) *
        ((paramT q.1) ^ 2 + paramT q.1 * paramT p.1 + (paramT p.1) ^ 2) := by ring
  have hquad : (1 / 4 : ℝ) * (paramT q.1 - paramT p.1) ^ 2 ≤
      (paramT q.1) ^ 2 + paramT q.1 * paramT p.1 + (paramT p.1) ^ 2 := by
    nlinarith [sq_nonneg (paramT q.1 + paramT p.1)]
  have habs_cb : (1 / 4 : ℝ) * |paramT q.1 - paramT p.1| ^ 3 ≤
      |(paramT q.1) ^ 3 - (paramT p.1) ^ 3| := by
    rw [hfac, abs_mul]
    have hnn : 0 ≤ (paramT q.1) ^ 2 + paramT q.1 * paramT p.1 + (paramT p.1) ^ 2 := by
      nlinarith [sq_nonneg (paramT q.1 + paramT p.1)]
    rw [abs_of_nonneg hnn]
    calc (1 / 4 : ℝ) * |paramT q.1 - paramT p.1| ^ 3
        = |paramT q.1 - paramT p.1| * ((1 / 4 : ℝ) * (paramT q.1 - paramT p.1) ^ 2) := by
            rw [show |paramT q.1 - paramT p.1| ^ 3 =
              |paramT q.1 - paramT p.1| * |paramT q.1 - paramT p.1| ^ 2 by ring, sq_abs]
            ring
      _ ≤ |paramT q.1 - paramT p.1| *
            ((paramT q.1) ^ 2 + paramT q.1 * paramT p.1 + (paramT p.1) ^ 2) :=
          mul_le_mul_of_nonneg_left hquad (abs_nonneg _)
  have hlt3 : |paramT q.1 - paramT p.1| ^ 3 < ε ^ 3 := by linarith
  rw [Real.dist_eq]
  by_contra hge
  push_neg at hge
  have : ε ^ 3 ≤ |paramT q.1 - paramT p.1| ^ 3 := pow_le_pow_left₀ (le_of_lt hε) hge 3
  linarith

lemma uniformContinuous_paramT_cuspS : UniformContinuous (fun p : cuspS => paramT p.1) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε ^ 3 / 4, by positivity, ?_⟩
  intro p q hdist
  have hp : p.1 ∈ cuspC := ⟨le_of_lt p.2.1, p.2.2⟩
  have hq : q.1 ∈ cuspC := ⟨le_of_lt q.2.1, q.2.2⟩
  have h2 : |p.1 2 - q.1 2| ≤ dist p q := by
    change |p.1 2 - q.1 2| ≤ dist p.1 q.1
    rw [← Real.norm_eq_abs, dist_eq_norm]
    exact PiLp.norm_apply_le (p.1 - q.1) 2
  have hcube : |(paramT p.1) ^ 3 - (paramT q.1) ^ 3| < ε ^ 3 / 4 := by
    rw [paramT_cube hp, paramT_cube hq]
    exact lt_of_le_of_lt h2 hdist
  have hfac : (paramT p.1) ^ 3 - (paramT q.1) ^ 3 =
      (paramT p.1 - paramT q.1) *
        ((paramT p.1) ^ 2 + paramT p.1 * paramT q.1 + (paramT q.1) ^ 2) := by ring
  have hquad : (1 / 4 : ℝ) * (paramT p.1 - paramT q.1) ^ 2 ≤
      (paramT p.1) ^ 2 + paramT p.1 * paramT q.1 + (paramT q.1) ^ 2 := by
    nlinarith [sq_nonneg (paramT p.1 + paramT q.1)]
  have habs_cb : (1 / 4 : ℝ) * |paramT p.1 - paramT q.1| ^ 3 ≤
      |(paramT p.1) ^ 3 - (paramT q.1) ^ 3| := by
    rw [hfac, abs_mul]
    have hnn : 0 ≤ (paramT p.1) ^ 2 + paramT p.1 * paramT q.1 + (paramT q.1) ^ 2 := by
      nlinarith [sq_nonneg (paramT p.1 + paramT q.1)]
    rw [abs_of_nonneg hnn]
    calc (1 / 4 : ℝ) * |paramT p.1 - paramT q.1| ^ 3
        = |paramT p.1 - paramT q.1| * ((1 / 4 : ℝ) * (paramT p.1 - paramT q.1) ^ 2) := by
            rw [show |paramT p.1 - paramT q.1| ^ 3 =
              |paramT p.1 - paramT q.1| * |paramT p.1 - paramT q.1| ^ 2 by ring, sq_abs]
            ring
      _ ≤ |paramT p.1 - paramT q.1| *
            ((paramT p.1) ^ 2 + paramT p.1 * paramT q.1 + (paramT q.1) ^ 2) :=
          mul_le_mul_of_nonneg_left hquad (abs_nonneg _)
  have hlt3 : |paramT p.1 - paramT q.1| ^ 3 < ε ^ 3 := by linarith
  rw [Real.dist_eq]
  by_contra hge
  push_neg at hge
  have : ε ^ 3 ≤ |paramT p.1 - paramT q.1| ^ 3 := pow_le_pow_left₀ (le_of_lt hε) hge 3
  linarith

noncomputable def defaultCuspS : cuspS :=
  ⟨mk3 1 0 1, by simp [cuspS]⟩

noncomputable def chartPos : OpenPartialHomeomorph cuspS (E 2) where
  toFun p := mk2 (p.1 0) (p.1 1)
  invFun u :=
    if h : 0 < u 0 then
      ⟨mk3 (u 0) (u 1) (u 0 * Real.sqrt (u 0)), by
        refine ⟨h, ?_⟩
        simp only [mk3_two, mk3_zero]
        rw [mul_pow, Real.sq_sqrt (le_of_lt h)]
        ring⟩
    else defaultCuspS
  source := {p : cuspS | 0 < p.1 2}
  target := {u : E 2 | 0 < u 0}
  map_source' p _ := p.2.1
  map_target' u hu := by
    simp only [mem_setOf_eq] at hu ⊢
    rw [dif_pos hu]
    simp only [mk3_two]
    exact mul_pos hu (Real.sqrt_pos.mpr hu)
  left_inv' p hp := by
    simp only [mem_setOf_eq] at hp
    have h0' : 0 < p.1 0 := p.2.1
    have h0 : 0 < (mk2 (p.1 0) (p.1 1)) 0 := h0'
    rw [dif_pos h0]
    ext i
    fin_cases i
    · rfl
    · rfl
    · change p.1 0 * Real.sqrt (p.1 0) = p.1 2
      have hsq : (p.1 0 * Real.sqrt (p.1 0)) ^ 2 = (p.1 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt h0'), p.2.2]; ring
      have hpos : 0 < p.1 0 * Real.sqrt (p.1 0) := mul_pos h0' (Real.sqrt_pos.mpr h0')
      nlinarith
  right_inv' u hu := by
    simp only [mem_setOf_eq] at hu
    rw [dif_pos hu]
    ext i
    fin_cases i <;> rfl
  open_source := isOpen_lt continuous_const ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val)
  open_target := isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
  continuousOn_toFun := by
    apply Continuous.continuousOn
    exact continuous_mk2.comp (((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val).prodMk
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val))
  continuousOn_invFun := by
    have hcont : ContinuousOn
        (fun u : E 2 => mk3 (u 0) (u 1) (u 0 * Real.sqrt (u 0)))
        {u : E 2 | 0 < u 0} := by
      apply Continuous.continuousOn
      have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      exact continuous_mk3.comp (hc0.prodMk (hc1.prodMk (hc0.mul (Real.continuous_sqrt.comp hc0))))
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact hcont.congr fun u hu => by
      dsimp only [Function.comp_def]
      split_ifs with h
      · rfl
      · exact absurd hu h

noncomputable def chartNeg : OpenPartialHomeomorph cuspS (E 2) where
  toFun p := mk2 (p.1 0) (p.1 1)
  invFun u :=
    if h : 0 < u 0 then
      ⟨mk3 (u 0) (u 1) (-(u 0 * Real.sqrt (u 0))), by
        refine ⟨h, ?_⟩
        simp only [mk3_two, mk3_zero, neg_sq]
        rw [mul_pow, Real.sq_sqrt (le_of_lt h)]
        ring⟩
    else defaultCuspS
  source := {p : cuspS | p.1 2 < 0}
  target := {u : E 2 | 0 < u 0}
  map_source' p _ := p.2.1
  map_target' u hu := by
    simp only [mem_setOf_eq] at hu ⊢
    rw [dif_pos hu]
    simp only [mk3_two, Left.neg_neg_iff]
    exact mul_pos hu (Real.sqrt_pos.mpr hu)
  left_inv' p hp := by
    simp only [mem_setOf_eq] at hp
    have h0' : 0 < p.1 0 := p.2.1
    have h0 : 0 < (mk2 (p.1 0) (p.1 1)) 0 := h0'
    rw [dif_pos h0]
    ext i
    fin_cases i
    · rfl
    · rfl
    · change -(p.1 0 * Real.sqrt (p.1 0)) = p.1 2
      have hsq : (-(p.1 0 * Real.sqrt (p.1 0))) ^ 2 = (p.1 2) ^ 2 := by
        rw [neg_sq, mul_pow, Real.sq_sqrt (le_of_lt h0'), p.2.2]; ring
      have hpos : 0 < p.1 0 * Real.sqrt (p.1 0) := mul_pos h0' (Real.sqrt_pos.mpr h0')
      nlinarith
  right_inv' u hu := by
    simp only [mem_setOf_eq] at hu
    rw [dif_pos hu]
    ext i
    fin_cases i <;> rfl
  open_source := isOpen_lt ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val) continuous_const
  open_target := isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
  continuousOn_toFun := by
    apply Continuous.continuousOn
    exact continuous_mk2.comp (((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val).prodMk
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val))
  continuousOn_invFun := by
    have hcont : ContinuousOn
        (fun u : E 2 => mk3 (u 0) (u 1) (-(u 0 * Real.sqrt (u 0))))
        {u : E 2 | 0 < u 0} := by
      apply Continuous.continuousOn
      have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      exact continuous_mk3.comp (hc0.prodMk (hc1.prodMk (hc0.mul (Real.continuous_sqrt.comp hc0)).neg))
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact hcont.congr fun u hu => by
      dsimp only [Function.comp_def]
      split_ifs with h
      · rfl
      · exact absurd hu h

noncomputable def surfaceCharts : ChartedSpace (E 2) cuspS where
  atlas := {chartPos, chartNeg}
  chartAt p := if 0 < p.1 2 then chartPos else chartNeg
  mem_chart_source p := by
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) (cuspS_two_ne_zero p.2)
  chart_mem_atlas p := by
    split_ifs <;> simp

lemma isManifold_cuspS :
    letI := surfaceCharts
    IsManifold (𝓡 2) 1 cuspS := by
  let _ := surfaceCharts
  have _ : HasGroupoid cuspS (contDiffGroupoid 1 (𝓡 2)) := by
    refine ⟨fun {e e'} he he' => ?_⟩
    have hmem : ∀ a b : OpenPartialHomeomorph cuspS (E 2),
        a ∈ ({chartPos, chartNeg} : Set _) → b ∈ ({chartPos, chartNeg} : Set _) →
        a.symm.trans b ∈ contDiffGroupoid 1 (𝓡 2) := by
      intro a b ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact symm_trans_mem_contDiffGroupoid chartPos
      · apply ContDiffGroupoid.mem_of_source_eq_empty
        ext u
        simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, mem_empty_iff_false,
          iff_false, not_and]
        intro hu hneg
        have hpos : 0 < (chartPos.symm u).1 2 := chartPos.map_target hu
        have hneg' : (chartPos.symm u).1 2 < 0 := hneg
        linarith
      · apply ContDiffGroupoid.mem_of_source_eq_empty
        ext u
        simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, mem_empty_iff_false,
          iff_false, not_and]
        intro hu hpos
        have hneg : (chartNeg.symm u).1 2 < 0 := chartNeg.map_target hu
        have hpos' : 0 < (chartNeg.symm u).1 2 := hpos
        linarith
      · exact symm_trans_mem_contDiffGroupoid chartNeg
    exact hmem e e' he he'
  exact ⟨⟩

noncomputable def equiv21 : (E 2 × ℝ) ≃L[ℝ] E 3 :=
  ContinuousLinearEquiv.ofBijective
    { toFun := fun p => mk3 (p.1 0) (p.1 1) p.2
      map_add' := fun p q => by ext i; fin_cases i <;> rfl
      map_smul' := fun c p => by ext i; fin_cases i <;> rfl
      cont := continuous_mk3.comp
        (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_fst).prodMk
          (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_fst).prodMk continuous_snd)) }
    (LinearMap.ker_eq_bot.mpr fun p q h => by
      ext i
      · fin_cases i
        · exact congrFun (congrArg WithLp.ofLp h) 0
        · exact congrFun (congrArg WithLp.ofLp h) 1
      · exact congrFun (congrArg WithLp.ofLp h) 2)
    (LinearMap.range_eq_top.mpr fun y =>
      ⟨(mk2 (y 0) (y 1), y 2), by ext i; fin_cases i <;> rfl⟩)

noncomputable def codChartPos : OpenPartialHomeomorph (E 3) (E 3) where
  toFun p := mk3 (p 0) (p 1) (p 2 - p 0 * Real.sqrt (p 0))
  invFun q := mk3 (q 0) (q 1) (q 2 + q 0 * Real.sqrt (q 0))
  source := {p : E 3 | 0 < p 0}
  target := {q : E 3 | 0 < q 0}
  map_source' _ hp := hp
  map_target' _ hq := hq
  left_inv' p _ := by ext i; fin_cases i <;> simp
  right_inv' q _ := by ext i; fin_cases i <;> simp
  open_source := isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 3)).continuous
  open_target := isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 3)).continuous
  continuousOn_toFun := by
    apply Continuous.continuousOn
    have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
    have hc2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
    exact continuous_mk3.comp (hc0.prodMk (hc1.prodMk (hc2.sub (hc0.mul (Real.continuous_sqrt.comp hc0)))))
  continuousOn_invFun := by
    apply Continuous.continuousOn
    have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
    have hc2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
    exact continuous_mk3.comp (hc0.prodMk (hc1.prodMk (hc2.add (hc0.mul (Real.continuous_sqrt.comp hc0)))))

noncomputable def codChartNeg : OpenPartialHomeomorph (E 3) (E 3) where
  toFun p := mk3 (p 0) (p 1) (p 2 + p 0 * Real.sqrt (p 0))
  invFun q := mk3 (q 0) (q 1) (q 2 - q 0 * Real.sqrt (q 0))
  source := {p : E 3 | 0 < p 0}
  target := {q : E 3 | 0 < q 0}
  map_source' _ hp := hp
  map_target' _ hq := hq
  left_inv' p _ := by ext i; fin_cases i <;> simp
  right_inv' q _ := by ext i; fin_cases i <;> simp
  open_source := isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 3)).continuous
  open_target := isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 3)).continuous
  continuousOn_toFun := by
    apply Continuous.continuousOn
    have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
    have hc2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
    exact continuous_mk3.comp (hc0.prodMk (hc1.prodMk (hc2.add (hc0.mul (Real.continuous_sqrt.comp hc0)))))
  continuousOn_invFun := by
    apply Continuous.continuousOn
    have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
    have hc2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
    exact continuous_mk3.comp (hc0.prodMk (hc1.prodMk (hc2.sub (hc0.mul (Real.continuous_sqrt.comp hc0)))))

lemma contDiffOn_mk3_shift (s : ℝ) :
    ContDiffOn ℝ 1 (fun p : E 3 => mk3 (p 0) (p 1) (p 2 + s * (p 0 * Real.sqrt (p 0))))
      {p : E 3 | 0 < p 0} := by
  intro p hp
  have hp0 : p 0 ≠ 0 := ne_of_gt hp
  have h0 : ContDiffAt ℝ 1 (fun q : E 3 => q 0) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun q : E 3 => q 2) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt
  have hsqrt : ContDiffAt ℝ 1 (fun q : E 3 => Real.sqrt (q 0)) p := h0.sqrt hp0
  have h3 : ContDiffAt ℝ 1 (fun q : E 3 => q 2 + s * (q 0 * Real.sqrt (q 0))) p :=
    h2.add (contDiffAt_const.mul (h0.mul hsqrt))
  have hlin : ContDiffAt ℝ 1 (fun q : E 3 => equiv21 (projXY q, q 2 + s * (q 0 * Real.sqrt (q 0)))) p :=
    equiv21.contDiff.contDiffAt.comp p (projXY.contDiff.contDiffAt.prodMk h3)
  exact hlin.contDiffWithinAt

lemma codChartPos_mem_maximalAtlas : codChartPos ∈ IsManifold.maximalAtlas (𝓡 3) 1 (E 3) := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · rw [contMDiffOn_iff_contDiffOn]
    have h : (codChartPos : E 3 → E 3) =
        fun p => mk3 (p 0) (p 1) (p 2 + (-1) * (p 0 * Real.sqrt (p 0))) := by
      ext p i
      change (codChartPos.toFun p) i = _
      dsimp only [codChartPos]
      fin_cases i <;> simp [sub_eq_add_neg]
    rw [h]
    exact contDiffOn_mk3_shift (-1)
  · rw [contMDiffOn_iff_contDiffOn]
    have h : (codChartPos.symm : E 3 → E 3) =
        fun p => mk3 (p 0) (p 1) (p 2 + 1 * (p 0 * Real.sqrt (p 0))) := by
      ext p i
      change (codChartPos.invFun p) i = _
      dsimp only [codChartPos]
      fin_cases i <;> simp
    rw [h]
    exact contDiffOn_mk3_shift 1

lemma codChartNeg_mem_maximalAtlas : codChartNeg ∈ IsManifold.maximalAtlas (𝓡 3) 1 (E 3) := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · rw [contMDiffOn_iff_contDiffOn]
    have h : (codChartNeg : E 3 → E 3) =
        fun p => mk3 (p 0) (p 1) (p 2 + 1 * (p 0 * Real.sqrt (p 0))) := by
      ext p i
      change (codChartNeg.toFun p) i = _
      dsimp only [codChartNeg]
      fin_cases i <;> simp
    rw [h]
    exact contDiffOn_mk3_shift 1
  · rw [contMDiffOn_iff_contDiffOn]
    have h : (codChartNeg.symm : E 3 → E 3) =
        fun p => mk3 (p 0) (p 1) (p 2 + (-1) * (p 0 * Real.sqrt (p 0))) := by
      ext p i
      change (codChartNeg.invFun p) i = _
      dsimp only [codChartNeg]
      fin_cases i <;> simp [sub_eq_add_neg]
    rw [h]
    exact contDiffOn_mk3_shift (-1)

lemma isSmoothEmbedding_cuspS :
    letI := surfaceCharts
    IsSmoothEmbedding (𝓡 2) (𝓡 3) 1 (Subtype.val : cuspS → E 3) := by
  let _ := surfaceCharts
  have _ : IsManifold (𝓡 2) 1 cuspS := isManifold_cuspS
  refine ⟨?_, Topology.IsEmbedding.subtypeVal⟩
  refine IsImmersionOfComplement.isImmersion (F := ℝ) ?_
  intro p
  by_cases hp : 0 < p.1 2
  · apply IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt equiv21
      chartPos codChartPos hp p.2.1
      (IsManifold.subset_maximalAtlas (Or.inl rfl))
      codChartPos_mem_maximalAtlas
    intro u hu
    have hu0 : 0 < u 0 := hu.2
    change codChartPos.toFun (chartPos.invFun u).1 = mk3 (u 0) (u 1) 0
    have hinv : (chartPos.invFun u).1 = mk3 (u 0) (u 1) (u 0 * Real.sqrt (u 0)) := by
      dsimp only [chartPos]; rw [dif_pos hu0]
    rw [hinv]
    dsimp only [codChartPos]
    ext i
    fin_cases i <;> simp
  · have hp' : p.1 2 < 0 := lt_of_le_of_ne (not_lt.mp hp) (cuspS_two_ne_zero p.2)
    apply IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt equiv21
      chartNeg codChartNeg hp' p.2.1
      (IsManifold.subset_maximalAtlas (Or.inr rfl))
      codChartNeg_mem_maximalAtlas
    intro u hu
    have hu0 : 0 < u 0 := hu.2
    change codChartNeg.toFun (chartNeg.invFun u).1 = mk3 (u 0) (u 1) 0
    have hinv : (chartNeg.invFun u).1 = mk3 (u 0) (u 1) (-(u 0 * Real.sqrt (u 0))) := by
      dsimp only [chartNeg]; rw [dif_pos hu0]
    rw [hinv]
    dsimp only [codChartNeg]
    ext i
    fin_cases i <;> simp

noncomputable def chartCl : OpenPartialHomeomorph (closure cuspS) (EuclideanHalfSpace 2) where
  toFun p := ⟨mk2 (Real.exp (paramT p.1)) (p.1 1), by simp [Real.exp_nonneg]⟩
  invFun u := ⟨mk3 ((Real.log (u.1 0)) ^ 2) (u.1 1) ((Real.log (u.1 0)) ^ 3), by
    rw [closure_cuspS]
    exact mk3_cube_mem_cuspC _ _⟩
  source := Set.univ
  target := {u : EuclideanHalfSpace 2 | 0 < u.1 0}
  map_source' p _ := by
    simp only [mem_setOf_eq, mk2_zero]
    exact Real.exp_pos _
  map_target' _ _ := trivial
  left_inv' p _ := by
    have hp : p.1 ∈ cuspC := by rw [← closure_cuspS]; exact p.2
    ext i
    fin_cases i
    · simp [Real.log_exp, paramT_sq hp]
    · simp
    · simp [Real.log_exp, paramT_cube hp]
  right_inv' u hu := by
    simp only [mem_setOf_eq] at hu
    ext i
    fin_cases i
    · simp [paramT_mk3_cube, Real.exp_log hu]
    · simp
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)
  continuousOn_toFun := by
    apply Continuous.continuousOn
    apply Continuous.subtype_mk
    exact continuous_mk2.comp ((Real.continuous_exp.comp continuous_paramT_on_cuspC).prodMk
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val))
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply Continuous.subtype_mk
    have hc0 : Continuous (fun u : {u : EuclideanHalfSpace 2 | 0 < u.1 0} => u.1.1 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hlog : Continuous (fun u : {u : EuclideanHalfSpace 2 | 0 < u.1 0} => Real.log (u.1.1 0)) :=
      hc0.log (fun u => ne_of_gt u.2)
    have hc1 : Continuous (fun u : {u : EuclideanHalfSpace 2 | 0 < u.1 0} => u.1.1 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact continuous_mk3.comp ((hlog.pow 2).prodMk (hc1.prodMk (hlog.pow 3)))

noncomputable def closureCharts : ChartedSpace (EuclideanHalfSpace 2) (closure cuspS) where
  atlas := {chartCl}
  chartAt _ := chartCl
  mem_chart_source _ := trivial
  chart_mem_atlas _ := by simp

lemma boundary_closure_cuspS :
    @ModelWithCorners.boundary ℝ _ (E 2) _ _ (EuclideanHalfSpace 2) _ (𝓡∂ 2)
      (closure cuspS) _ closureCharts = ∅ := by
  let _ := closureCharts
  ext p
  simp only [ModelWithCorners.boundary, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, chartAt,
    modelWithCornersEuclideanHalfSpace_toFun, Function.comp_apply, mem_ofPred_eq]
  exact ne_of_lt (Real.exp_pos _)

lemma isC1Curve_empty : IsC1Curve (∅ : Set (E 3)) := by
  let _ : IsEmpty (∅ : Set (E 3)) := Subtype.isEmpty_false
  let charts : ChartedSpace (E 1) (∅ : Set (E 3)) :=
    { atlas := ∅
      chartAt := fun x => isEmptyElim x
      mem_chart_source := fun x => isEmptyElim x
      chart_mem_atlas := fun x => isEmptyElim x }
  refine ⟨charts, ?_, ?_⟩
  · let _ := charts
    have _ : HasGroupoid (∅ : Set (E 3)) (contDiffGroupoid 1 (𝓡 1)) :=
      ⟨fun he _ => False.elim he⟩
    exact ⟨⟩
  · let _ := charts
    refine ⟨?_, Topology.IsEmbedding.subtypeVal⟩
    refine IsImmersionOfComplement.isImmersion (F := E 2) ?_
    intro x
    exact isEmptyElim x

noncomputable def normalVec (t : ℝ) : E 3 :=
  mk3 (-3 * t / Real.sqrt (9 * t ^ 2 + 4)) 0 (2 / Real.sqrt (9 * t ^ 2 + 4))

noncomputable def normalField (p : cuspS) : E 3 := normalVec (paramT p.1)

lemma norm_normalVec (t : ℝ) : ‖normalVec t‖ = 1 := by
  have hpos : 0 < 9 * t ^ 2 + 4 := by positivity
  have hsq : ‖normalVec t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [normalVec, mk3_zero, mk3_one, mk3_two, Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero,
      add_zero]
    rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt hpos), ← add_div]
    have hnum : (-3 * t) ^ 2 + 2 ^ 2 = 9 * t ^ 2 + 4 := by ring
    rw [hnum, div_self (ne_of_gt hpos)]
  nlinarith [norm_nonneg (normalVec t)]

lemma uniformContinuous_normalVec : UniformContinuous normalVec := by
  have hlip1 : LipschitzWith 3 (fun t : ℝ => -3 * t / Real.sqrt (9 * t ^ 2 + 4)) := by
    apply lipschitzWith_of_nnnorm_deriv_le
    · intro t
      have hpos : 0 < 9 * t ^ 2 + 4 := by positivity
      have hd1 : HasDerivAt (fun s : ℝ => 9 * s ^ 2 + 4) (18 * t) t := by
        have h18 : (9 : ℝ) * (↑(2 : ℕ) * t ^ (2 - 1)) = 18 * t := by norm_num; ring
        rw [← h18]
        exact ((hasDerivAt_pow 2 t).const_mul 9).add_const 4
      have hd2 : HasDerivAt (fun s : ℝ => Real.sqrt (9 * s ^ 2 + 4))
          (18 * t / (2 * Real.sqrt (9 * t ^ 2 + 4))) t :=
        hd1.sqrt (ne_of_gt hpos)
      exact (((hasDerivAt_id t).const_mul (-3)).div hd2 (ne_of_gt (Real.sqrt_pos.mpr hpos))).differentiableAt
    · intro t
      have hpos : 0 < 9 * t ^ 2 + 4 := by positivity
      have hsqrt_ge : 2 ≤ Real.sqrt (9 * t ^ 2 + 4) := by
        calc (2 : ℝ) = Real.sqrt 4 := by norm_num
          _ ≤ Real.sqrt (9 * t ^ 2 + 4) := Real.sqrt_le_sqrt (by nlinarith)
      have hd1 : HasDerivAt (fun s : ℝ => 9 * s ^ 2 + 4) (18 * t) t := by
        have h18 : (9 : ℝ) * (↑(2 : ℕ) * t ^ (2 - 1)) = 18 * t := by norm_num; ring
        rw [← h18]
        exact ((hasDerivAt_pow 2 t).const_mul 9).add_const 4
      have hd2 : HasDerivAt (fun s : ℝ => Real.sqrt (9 * s ^ 2 + 4))
          (18 * t / (2 * Real.sqrt (9 * t ^ 2 + 4))) t :=
        hd1.sqrt (ne_of_gt hpos)
      have hd : deriv (fun s : ℝ => -3 * s / Real.sqrt (9 * s ^ 2 + 4)) t =
          (-3 * 1 * Real.sqrt (9 * t ^ 2 + 4) -
            -3 * t * (18 * t / (2 * Real.sqrt (9 * t ^ 2 + 4)))) /
            (Real.sqrt (9 * t ^ 2 + 4)) ^ 2 :=
        (((hasDerivAt_id t).const_mul (-3)).div hd2 (ne_of_gt (Real.sqrt_pos.mpr hpos))).deriv
      rw [hd]
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
      push_cast
      have hsimp : (-3 * 1 * Real.sqrt (9 * t ^ 2 + 4) -
          -3 * t * (18 * t / (2 * Real.sqrt (9 * t ^ 2 + 4)))) /
          (Real.sqrt (9 * t ^ 2 + 4)) ^ 2 =
          -12 / ((9 * t ^ 2 + 4) * Real.sqrt (9 * t ^ 2 + 4)) := by
        have hs : Real.sqrt (9 * t ^ 2 + 4) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
        rw [Real.sq_sqrt (le_of_lt hpos)]
        field_simp [hs, ne_of_gt hpos]
        rw [Real.sq_sqrt (le_of_lt hpos)]
        ring
      rw [hsimp, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 12),
        abs_of_pos (by positivity)]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
  have hlip2 : LipschitzWith 3 (fun t : ℝ => 2 / Real.sqrt (9 * t ^ 2 + 4)) := by
    apply lipschitzWith_of_nnnorm_deriv_le
    · intro t
      have hpos : 0 < 9 * t ^ 2 + 4 := by positivity
      have hd1 : HasDerivAt (fun s : ℝ => 9 * s ^ 2 + 4) (18 * t) t := by
        have h18 : (9 : ℝ) * (↑(2 : ℕ) * t ^ (2 - 1)) = 18 * t := by norm_num; ring
        rw [← h18]
        exact ((hasDerivAt_pow 2 t).const_mul 9).add_const 4
      have hd2 : HasDerivAt (fun s : ℝ => Real.sqrt (9 * s ^ 2 + 4))
          (18 * t / (2 * Real.sqrt (9 * t ^ 2 + 4))) t :=
        hd1.sqrt (ne_of_gt hpos)
      exact ((hasDerivAt_const t (2 : ℝ)).div hd2 (ne_of_gt (Real.sqrt_pos.mpr hpos))).differentiableAt
    · intro t
      have hpos : 0 < 9 * t ^ 2 + 4 := by positivity
      have hsqrt_ge : 2 ≤ Real.sqrt (9 * t ^ 2 + 4) := by
        calc (2 : ℝ) = Real.sqrt 4 := by norm_num
          _ ≤ Real.sqrt (9 * t ^ 2 + 4) := Real.sqrt_le_sqrt (by nlinarith)
      have hd1 : HasDerivAt (fun s : ℝ => 9 * s ^ 2 + 4) (18 * t) t := by
        have h18 : (9 : ℝ) * (↑(2 : ℕ) * t ^ (2 - 1)) = 18 * t := by norm_num; ring
        rw [← h18]
        exact ((hasDerivAt_pow 2 t).const_mul 9).add_const 4
      have hd2 : HasDerivAt (fun s : ℝ => Real.sqrt (9 * s ^ 2 + 4))
          (18 * t / (2 * Real.sqrt (9 * t ^ 2 + 4))) t :=
        hd1.sqrt (ne_of_gt hpos)
      have hd : deriv (fun s : ℝ => 2 / Real.sqrt (9 * s ^ 2 + 4)) t =
          (0 * Real.sqrt (9 * t ^ 2 + 4) -
            2 * (18 * t / (2 * Real.sqrt (9 * t ^ 2 + 4)))) /
            (Real.sqrt (9 * t ^ 2 + 4)) ^ 2 :=
        ((hasDerivAt_const t (2 : ℝ)).div hd2 (ne_of_gt (Real.sqrt_pos.mpr hpos))).deriv
      rw [hd]
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
      push_cast
      have hsimp : (0 * Real.sqrt (9 * t ^ 2 + 4) -
          2 * (18 * t / (2 * Real.sqrt (9 * t ^ 2 + 4)))) /
          (Real.sqrt (9 * t ^ 2 + 4)) ^ 2 =
          -18 * t / ((9 * t ^ 2 + 4) * Real.sqrt (9 * t ^ 2 + 4)) := by
        have hs : Real.sqrt (9 * t ^ 2 + 4) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
        rw [Real.sq_sqrt (le_of_lt hpos)]
        field_simp [hs, ne_of_gt hpos]
        ring
      have hdenom_pos : 0 < (9 * t ^ 2 + 4) * Real.sqrt (9 * t ^ 2 + 4) := by positivity
      rw [hsimp, abs_div, abs_of_pos hdenom_pos, div_le_iff₀ hdenom_pos]
      have h18 : |-18 * t| = 18 * |t| := by rw [abs_mul]; norm_num
      rw [h18]
      have habs : 3 * |t| ≤ 9 * t ^ 2 + 4 := by nlinarith [sq_abs t]
      nlinarith
  have hmk3 : UniformContinuous (fun q : ℝ × ℝ × ℝ => mk3 q.1 q.2.1 q.2.2) := by
    let hclm : (ℝ × ℝ × ℝ) →L[ℝ] E 3 :=
      { toFun := fun q => mk3 q.1 q.2.1 q.2.2
        map_add' := fun a b => by ext i; fin_cases i <;> rfl
        map_smul' := fun c a => by ext i; fin_cases i <;> rfl
        cont := continuous_mk3 }
    exact hclm.uniformContinuous
  exact hmk3.comp (hlip1.uniformContinuous.prodMk
    (uniformContinuous_const.prodMk hlip2.uniformContinuous))

lemma uniformContinuous_normalField : UniformContinuous normalField :=
  uniformContinuous_normalVec.comp uniformContinuous_paramT_cuspS

lemma inner_normalField_mfderiv (p : cuspS) (v : E 2) :
    letI := surfaceCharts
    ⟪normalField p, mfderiv (𝓡 2) (𝓡 3) (Subtype.val : cuspS → E 3) p v⟫_ℝ = 0 := by
  let _ := surfaceCharts
  have _ : IsManifold (𝓡 2) 1 cuspS := isManifold_cuspS
  have hp0 : 0 < p.1 0 := p.2.1
  let L : E 2 →L[ℝ] E 3 :=
    equiv21.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ (E 2)).prod
        (((3 / 2 : ℝ) * paramT p.1) • EuclideanSpace.proj (0 : Fin 2)))
  have hL_fderiv : HasFDerivAt (writtenInExtChartAt (𝓡 2) (𝓡 3) p (Subtype.val : cuspS → E 3))
      L (extChartAt (𝓡 2) p p) := by
    have h_ev : writtenInExtChartAt (𝓡 2) (𝓡 3) p (Subtype.val : cuspS → E 3) =ᶠ[𝓝 ((chartAt (E 2) p) p)]
        (fun u : E 2 => mk3 (u 0) (u 1) (if 0 < p.1 2 then u 0 * Real.sqrt (u 0) else -(u 0 * Real.sqrt (u 0)))) := by
      have hopen : IsOpen {u : E 2 | 0 < u 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
      have hmem : (chartAt (E 2) p) p ∈ {u : E 2 | 0 < u 0} := by
        show 0 < ((if 0 < p.1 2 then chartPos else chartNeg) p) 0
        split_ifs <;> exact hp0
      filter_upwards [hopen.mem_nhds hmem] with u hu
      show ((if 0 < p.1 2 then chartPos else chartNeg).symm u).1 = _
      split_ifs with h2
      · change (chartPos.invFun u).1 = _
        dsimp only [chartPos]
        rw [dif_pos hu]
      · change (chartNeg.invFun u).1 = _
        dsimp only [chartNeg]
        rw [dif_pos hu]
    have hval : ((chartAt (E 2) p) p) 0 = p.1 0 := by
      show ((if 0 < p.1 2 then chartPos else chartNeg) p) 0 = p.1 0
      split_ifs <;> rfl
    have hd_coord : HasFDerivAt
        (fun u : E 2 => if 0 < p.1 2 then u 0 * Real.sqrt (u 0) else -(u 0 * Real.sqrt (u 0)))
        (((3 / 2 : ℝ) * paramT p.1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
        ((chartAt (E 2) p) p) := by
      have hproj : HasFDerivAt (fun u : E 2 => u 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ((chartAt (E 2) p) p) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      have hsqrt_r : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (p.1 0))) (p.1 0) :=
        Real.hasDerivAt_sqrt (ne_of_gt hp0)
      have heq_d : 1 * Real.sqrt (p.1 0) + p.1 0 * (1 / (2 * Real.sqrt (p.1 0))) =
          (3 / 2 : ℝ) * Real.sqrt (p.1 0) := by
        have hs : Real.sqrt (p.1 0) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp0)
        have hsq : Real.sqrt (p.1 0) ^ 2 = p.1 0 := Real.sq_sqrt (le_of_lt hp0)
        field_simp [hs]
        nlinarith
      have hmul_r : HasDerivAt (fun x : ℝ => x * Real.sqrt x) ((3 / 2 : ℝ) * Real.sqrt (p.1 0)) (p.1 0) := by
        rw [← heq_d]
        exact (hasDerivAt_id (p.1 0)).mul hsqrt_r
      have hmul_r' : HasDerivAt (fun x : ℝ => x * Real.sqrt x)
          ((3 / 2 : ℝ) * Real.sqrt (p.1 0)) (((chartAt (E 2) p) p) 0) := by
        rw [hval]
        exact hmul_r
      have hcomp := hmul_r'.comp_hasFDerivAt ((chartAt (E 2) p) p) hproj
      split_ifs with h2
      · have ht : paramT p.1 = Real.sqrt (p.1 0) := by simp [paramT, le_of_lt h2]
        rw [ht]
        exact hcomp
      · have h2' : ¬ 0 ≤ p.1 2 := not_le.mpr (lt_of_le_of_ne (not_lt.mp h2) (cuspS_two_ne_zero p.2))
        have ht : paramT p.1 = -Real.sqrt (p.1 0) := by simp [paramT, h2']
        rw [ht, mul_neg, neg_smul]
        exact hcomp.neg
    have hfull : HasFDerivAt
        (fun u : E 2 => mk3 (u 0) (u 1) (if 0 < p.1 2 then u 0 * Real.sqrt (u 0) else -(u 0 * Real.sqrt (u 0))))
        L ((chartAt (E 2) p) p) := by
      have hprod := (hasFDerivAt_id ((chartAt (E 2) p) p)).prodMk hd_coord
      have heq : (fun u : E 2 => equiv21 (u, if 0 < p.1 2 then u 0 * Real.sqrt (u 0) else -(u 0 * Real.sqrt (u 0)))) =
          (fun u : E 2 => mk3 (u 0) (u 1) (if 0 < p.1 2 then u 0 * Real.sqrt (u 0) else -(u 0 * Real.sqrt (u 0)))) := by
        ext u i; fin_cases i <;> rfl
      rw [← heq]
      exact equiv21.hasFDerivAt.comp ((chartAt (E 2) p) p) hprod
    exact hfull.congr_of_eventuallyEq h_ev
  have hL : HasMFDerivAt (𝓡 2) (𝓡 3) (Subtype.val : cuspS → E 3) p L := by
    refine ⟨continuous_subtype_val.continuousAt, ?_⟩
    exact hL_fderiv.hasFDerivWithinAt
  have hmf : mfderiv (𝓡 2) (𝓡 3) (Subtype.val : cuspS → E 3) p v = L v := by
    rw [hL.mfderiv]
    rfl
  have hLv : L v = mk3 (v 0) (v 1) ((3 / 2 : ℝ) * paramT p.1 * v 0) := rfl
  rw [hmf, hLv]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [normalField, normalVec, mk3_zero, mk3_one, mk3_two, star_trivial, mul_zero,
    add_zero]
  ring

lemma no_smooth_embedding
    (smoothCharts : ChartedSpace (EuclideanHalfSpace 2) (closure cuspS))
    (_hMan : letI := smoothCharts; IsManifold (𝓡∂ 2) 1 (closure cuspS))
    (hEmb : letI := smoothCharts; IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) 1 (Subtype.val : closure cuspS → E 3)) :
    False := by
  let _ := smoothCharts
  have _ : IsManifold (𝓡∂ 2) 1 (closure cuspS) := _hMan
  let p0 : closure cuspS := ⟨0, zero_mem_closure_cuspS⟩
  obtain ⟨F, _, _, hImm⟩ := hEmb.isImmersion
  have hImm0 := hImm p0
  let domC := hImm0.domChart
  let codC := hImm0.codChart
  let eqv := hImm0.equiv
  have hp0_dom : p0 ∈ domC.source := hImm0.mem_domChart_source
  have hp0_cod : (0 : E 3) ∈ codC.source := hImm0.mem_codChart_source
  have hcod_atlas : codC ∈ IsManifold.maximalAtlas (𝓡 3) 1 (E 3) := hImm0.codChart_mem_maximalAtlas
  have hsub : domC.source ⊆ Subtype.val ⁻¹' codC.source := hImm0.source_subset_preimage_source
  have hEqOn : EqOn ((codC.extend (𝓡 3)) ∘ Subtype.val ∘ (domC.extend (𝓡∂ 2)).symm)
      (eqv ∘ (·, (0 : F))) (domC.extend (𝓡∂ 2)).target := hImm0.writtenInCharts
  let u0 : E 2 := (domC.extend (𝓡∂ 2)) p0
  have hu0_tgt : u0 ∈ (domC.extend (𝓡∂ 2)).target :=
    (domC.extend (𝓡∂ 2)).map_source (by rwa [domC.extend_source])
  have hu0_nonneg : 0 ≤ u0 0 := by
    have : u0 ∈ range (𝓡∂ 2) := domC.extend_target_subset_range hu0_tgt
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  have hcod_c1 : ContDiffOn ℝ 1 codC codC.source := by
    have hcomp := IsManifold.compatible_of_mem_maximalAtlas hcod_atlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡 3) (n := 1) (0 : E 3))
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hcomp
    simpa [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] using hcomp.2
  have hcod_symm_c1 : ContDiffOn ℝ 1 codC.symm codC.target := by
    have hcomp := IsManifold.compatible_of_mem_maximalAtlas hcod_atlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡 3) (n := 1) (0 : E 3))
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hcomp
    simpa [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] using hcomp.1
  let incl : E 2 →L[ℝ] E 3 := eqv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (E 2) F)
  let Φ : E 2 → E 3 := fun u => codC.symm (incl u)
  have hΦ_u0 : Φ u0 = 0 := by
    have h1 := hEqOn hu0_tgt
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
      id_eq] at h1
    have h2 : (domC.extend (𝓡∂ 2)).symm u0 = p0 :=
      (domC.extend (𝓡∂ 2)).left_inv (by rwa [domC.extend_source])
    rw [h2] at h1
    change codC.symm (eqv (u0, 0)) = 0
    rw [← h1]
    exact codC.left_inv hp0_cod
  have h_incl_u0 : incl u0 ∈ codC.target := by
    have h1 := hEqOn hu0_tgt
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
      id_eq] at h1
    have h2 : (domC.extend (𝓡∂ 2)).symm u0 = p0 :=
      (domC.extend (𝓡∂ 2)).left_inv (by rwa [domC.extend_source])
    rw [h2] at h1
    change eqv (u0, 0) ∈ codC.target
    rw [← h1]
    exact codC.map_source hp0_cod
  have hΦ_c1 : ContDiffAt ℝ 1 Φ u0 := by
    have hsymm_at : ContDiffAt ℝ 1 codC.symm (incl u0) :=
      hcod_symm_c1.contDiffAt (codC.open_target.mem_nhds h_incl_u0)
    exact hsymm_at.comp u0 incl.contDiff.contDiffAt
  have hcod_at : ContDiffAt ℝ 1 codC 0 :=
    hcod_c1.contDiffAt (codC.open_source.mem_nhds hp0_cod)
  have hΦ_fderiv : HasFDerivAt Φ (fderiv ℝ Φ u0) u0 :=
    (hΦ_c1.differentiableAt (by norm_num)).hasFDerivAt
  have hL_inj : Function.Injective (fderiv ℝ Φ u0) := by
    have hsymm_diff : DifferentiableAt ℝ codC.symm (incl u0) :=
      (hcod_symm_c1.contDiffAt (codC.open_target.mem_nhds h_incl_u0)).differentiableAt (by norm_num)
    have hcod_diff : DifferentiableAt ℝ codC 0 := hcod_at.differentiableAt (by norm_num)
    have hcomp_id : (codC ∘ codC.symm) =ᶠ[𝓝 (incl u0)] id := by
      filter_upwards [codC.open_target.mem_nhds h_incl_u0] with y hy
      exact codC.right_inv hy
    have hcod_at_symm : HasFDerivAt codC (fderiv ℝ codC 0) (codC.symm (incl u0)) := by
      change HasFDerivAt codC (fderiv ℝ codC 0) (Φ u0)
      rw [hΦ_u0]
      exact hcod_diff.hasFDerivAt
    have hchain := (hcod_at_symm.comp (incl u0) hsymm_diff.hasFDerivAt).congr_of_eventuallyEq hcomp_id.symm
    have hcomp_eq : (fderiv ℝ codC 0).comp (fderiv ℝ codC.symm (incl u0)) =
        ContinuousLinearMap.id ℝ (E 3) :=
      hchain.unique (hasFDerivAt_id (incl u0))
    have hΦ_chain : fderiv ℝ Φ u0 = (fderiv ℝ codC.symm (incl u0)).comp incl :=
      (hsymm_diff.hasFDerivAt.comp u0 incl.hasFDerivAt).fderiv
    rw [hΦ_chain]
    intro v1 v2 h
    have h1 : incl v1 = incl v2 := by
      have h2 := congrArg (fderiv ℝ codC 0) h
      have h3 : ((fderiv ℝ codC 0).comp (fderiv ℝ codC.symm (incl u0))) (incl v1) =
          ((fderiv ℝ codC 0).comp (fderiv ℝ codC.symm (incl u0))) (incl v2) := h2
      simpa [hcomp_eq] using h3
    have h3 : (v1, (0 : F)) = (v2, (0 : F)) := eqv.injective h1
    exact congrArg Prod.fst h3
  have hΦ_in_C : ∀ u ∈ (domC.extend (𝓡∂ 2)).target, Φ u ∈ cuspC := by
    intro u hu
    have h1 := hEqOn hu
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
      id_eq] at h1
    set q : closure cuspS := (domC.extend (𝓡∂ 2)).symm u
    have hq_dom : q ∈ domC.source := by
      rw [← domC.extend_source (I := 𝓡∂ 2)]
      exact (domC.extend (𝓡∂ 2)).map_target hu
    have hq_cod : q.1 ∈ codC.source := hsub hq_dom
    have hΦq : Φ u = q.1 := by
      change codC.symm (eqv (u, 0)) = q.1
      rw [← h1]
      exact codC.left_inv hq_cod
    rw [hΦq, ← closure_cuspS]
    exact q.2
  have hL_two_pos : ∀ v : E 2, 0 < v 0 → (fderiv ℝ Φ u0 v) 2 = 0 := by
    intro v hv
    have hpre_nhds : (𝓡∂ 2).symm ⁻¹' domC.target ∈ 𝓝 u0 := by
      have hopen : IsOpen ((𝓡∂ 2).symm ⁻¹' domC.target) :=
        domC.open_target.preimage (𝓡∂ 2).continuous_symm
      refine hopen.mem_nhds ?_
      exact (domC.extend_target (I := 𝓡∂ 2) ▸ hu0_tgt).1
    have hline : Tendsto (fun s : ℝ => u0 + s • v) (𝓝[>] (0 : ℝ)) (𝓝 u0) := by
      have hcont : Continuous (fun s : ℝ => u0 + s • v) := continuous_const.add (continuous_id.smul continuous_const)
      have h0 : u0 + (0 : ℝ) • v = u0 := by simp
      exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds |> fun h => by rwa [h0] at h
    have hev_tgt : ∀ᶠ s in 𝓝[>] (0 : ℝ), u0 + s • v ∈ (domC.extend (𝓡∂ 2)).target := by
      filter_upwards [hline.eventually hpre_nhds, self_mem_nhdsWithin] with s hs hpos
      rw [domC.extend_target]
      refine ⟨hs, ?_⟩
      rw [range_modelWithCornersEuclideanHalfSpace]
      simp only [mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have : 0 < s := hpos
      nlinarith
    have hslope : Tendsto (fun s : ℝ => s⁻¹ • (Φ (u0 + s • v) - Φ u0)) (𝓝[>] (0 : ℝ))
        (𝓝 (fderiv ℝ Φ u0 v)) := by
      have h1 : HasDerivAt (fun s : ℝ => Φ (u0 + s • v)) (fderiv ℝ Φ u0 v) 0 := by
        have hline_d : HasDerivAt (fun s : ℝ => u0 + s • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u0
        have hΦ_at : HasFDerivAt Φ (fderiv ℝ Φ u0) (u0 + (0 : ℝ) • v) := by
          simpa using hΦ_fderiv
        exact hΦ_at.comp_hasDerivAt 0 hline_d
      have h2 := h1.tendsto_slope_zero_right
      simpa [slope_def_module] using h2
    have hslope2 : Tendsto (fun s : ℝ => s⁻¹ * (Φ (u0 + s • v)) 2) (𝓝[>] (0 : ℝ))
        (𝓝 ((fderiv ℝ Φ u0 v) 2)) := by
      have h := ((EuclideanSpace.proj (2 : Fin 3)).continuous.tendsto _).comp hslope
      simpa [Function.comp_def, hΦ_u0] using h
    have hslope0 : Tendsto (fun s : ℝ => s⁻¹ * (Φ (u0 + s • v)) 0) (𝓝[>] (0 : ℝ))
        (𝓝 ((fderiv ℝ Φ u0 v) 0)) := by
      have h := ((EuclideanSpace.proj (0 : Fin 3)).continuous.tendsto _).comp hslope
      simpa [Function.comp_def, hΦ_u0] using h
    have hlhs : Tendsto (fun s : ℝ => (s⁻¹ * (Φ (u0 + s • v)) 2) ^ 2) (𝓝[>] (0 : ℝ))
        (𝓝 (((fderiv ℝ Φ u0 v) 2) ^ 2)) := hslope2.pow 2
    have hrhs : Tendsto (fun s : ℝ => s * (s⁻¹ * (Φ (u0 + s • v)) 0) ^ 3) (𝓝[>] (0 : ℝ))
        (𝓝 (0 * ((fderiv ℝ Φ u0 v) 0) ^ 3)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul (hslope0.pow 3)
    have heq : (fun s : ℝ => (s⁻¹ * (Φ (u0 + s • v)) 2) ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun s : ℝ => s * (s⁻¹ * (Φ (u0 + s • v)) 0) ^ 3) := by
      filter_upwards [hev_tgt, self_mem_nhdsWithin] with s hs hpos
      have hmem := hΦ_in_C (u0 + s • v) hs
      have hs0 : s ≠ 0 := ne_of_gt hpos
      have hsq := hmem.2
      field_simp [hs0]
      linarith
    have hlim_eq : ((fderiv ℝ Φ u0 v) 2) ^ 2 = 0 * ((fderiv ℝ Φ u0 v) 0) ^ 3 :=
      tendsto_nhds_unique (hlhs.congr' heq) hrhs
    simp only [zero_mul, sq_eq_zero_iff] at hlim_eq
    exact hlim_eq
  have hL_two : ∀ v : E 2, (fderiv ℝ Φ u0 v) 2 = 0 := by
    intro v
    let e0 : E 2 := mk2 1 0
    let c : ℝ := |v 0| + 1
    let v1 : E 2 := v + c • e0
    let v2 : E 2 := c • e0
    have hv1 : 0 < v1 0 := by
      simp only [v1, e0, c, PiLp.add_apply, PiLp.smul_apply, mk2_zero, smul_eq_mul, mul_one]
      linarith [neg_abs_le (v 0)]
    have hv2 : 0 < v2 0 := by
      simp only [v2, e0, c, PiLp.smul_apply, mk2_zero, smul_eq_mul, mul_one]
      positivity
    have h1 := hL_two_pos v1 hv1
    have h2 := hL_two_pos v2 hv2
    have hdiff : v = v1 - v2 := by simp [v1, v2]
    rw [hdiff, map_sub]
    simp [h1, h2]
  let ψ : E 2 → E 2 := projXY ∘ Φ
  let Lψ : E 2 →L[ℝ] E 2 := projXY.comp (fderiv ℝ Φ u0)
  have hLψ_inj : Function.Injective Lψ := by
    intro v1 v2 h
    apply hL_inj
    ext i
    fin_cases i
    · exact congrFun (congrArg WithLp.ofLp h) 0
    · exact congrFun (congrArg WithLp.ofLp h) 1
    · simp [hL_two v1, hL_two v2]
  let eψ : E 2 ≃L[ℝ] E 2 := ContinuousLinearEquiv.ofBijective Lψ
    (LinearMap.ker_eq_bot.mpr hLψ_inj)
    (LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective (f := Lψ.toLinearMap) hLψ_inj))
  have hψ_c1 : ContDiffAt ℝ 1 ψ u0 := projXY.contDiff.contDiffAt.comp u0 hΦ_c1
  have hψ_fd : HasFDerivAt ψ (eψ : E 2 →L[ℝ] E 2) u0 := projXY.hasFDerivAt.comp u0 hΦ_fderiv
  let locH := hψ_c1.toOpenPartialHomeomorph ψ hψ_fd one_ne_zero
  have hu0_loc : u0 ∈ locH.source := hψ_c1.mem_toOpenPartialHomeomorph_source hψ_fd one_ne_zero
  have hcont_ext : ContinuousAt (domC.extend (𝓡∂ 2)) p0 :=
    (domC.continuousOn_extend).continuousAt (by rw [domC.extend_source]; exact domC.open_source.mem_nhds hp0_dom)
  have hnhds_p0 : domC.source ∩ (domC.extend (𝓡∂ 2)) ⁻¹' locH.source ∈ 𝓝 p0 :=
    Filter.inter_mem (domC.open_source.mem_nhds hp0_dom)
      (hcont_ext.preimage_mem_nhds (locH.open_source.mem_nhds hu0_loc))
  rw [Metric.mem_nhds_iff] at hnhds_p0
  obtain ⟨δ, hδ, hball⟩ := hnhds_p0
  let ε : ℝ := min (1 / 2) (Real.sqrt (δ / 2))
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 2 := min_le_left _ _
  have hε_sq : ε ^ 2 ≤ δ / 2 := by
    have h1 : ε ≤ Real.sqrt (δ / 2) := min_le_right _ _
    calc ε ^ 2 ≤ (Real.sqrt (δ / 2)) ^ 2 := by nlinarith
      _ = δ / 2 := Real.sq_sqrt (by linarith)
  let qp : closure cuspS := ⟨mk3 (ε ^ 2) 0 (ε ^ 3), by rw [closure_cuspS]; exact mk3_cube_mem_cuspC ε 0⟩
  let qm : closure cuspS := ⟨mk3 (ε ^ 2) 0 (-(ε ^ 3)), by
    rw [closure_cuspS]
    refine ⟨sq_nonneg ε, ?_⟩
    simp only [mk3_two, mk3_zero]
    ring⟩
  have hdist_qp : dist qp p0 < δ := by
    change dist (mk3 (ε ^ 2) 0 (ε ^ 3)) 0 < δ
    rw [dist_zero_right]
    have hnsq : ‖mk3 (ε ^ 2) 0 (ε ^ 3)‖ ^ 2 = ε ^ 4 + ε ^ 6 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [abs_of_pos hε_pos]
      ring
    have hlt : ε ^ 4 + ε ^ 6 < δ ^ 2 := by
      have h4 : ε ^ 4 ≤ (δ / 2) ^ 2 := by nlinarith
      have hε2_le : ε ^ 2 ≤ 1 := by nlinarith
      have h6 : ε ^ 6 ≤ ε ^ 4 := by
        calc ε ^ 6 = ε ^ 4 * ε ^ 2 := by ring
          _ ≤ ε ^ 4 * 1 := mul_le_mul_of_nonneg_left hε2_le (by positivity)
          _ = ε ^ 4 := mul_one _
      nlinarith
    nlinarith [norm_nonneg (mk3 (ε ^ 2) 0 (ε ^ 3))]
  have hdist_qm : dist qm p0 < δ := by
    change dist (mk3 (ε ^ 2) 0 (-(ε ^ 3))) 0 < δ
    rw [dist_zero_right]
    have hnsq : ‖mk3 (ε ^ 2) 0 (-(ε ^ 3))‖ ^ 2 = ε ^ 4 + ε ^ 6 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [abs_of_pos hε_pos]
      ring
    have hlt : ε ^ 4 + ε ^ 6 < δ ^ 2 := by
      have h4 : ε ^ 4 ≤ (δ / 2) ^ 2 := by nlinarith
      have hε2_le : ε ^ 2 ≤ 1 := by nlinarith
      have h6 : ε ^ 6 ≤ ε ^ 4 := by
        calc ε ^ 6 = ε ^ 4 * ε ^ 2 := by ring
          _ ≤ ε ^ 4 * 1 := mul_le_mul_of_nonneg_left hε2_le (by positivity)
          _ = ε ^ 4 := mul_one _
      nlinarith
    nlinarith [norm_nonneg (mk3 (ε ^ 2) 0 (-(ε ^ 3)))]
  have hqp_mem := hball hdist_qp
  have hqm_mem := hball hdist_qm
  let up : E 2 := (domC.extend (𝓡∂ 2)) qp
  let um : E 2 := (domC.extend (𝓡∂ 2)) qm
  have hΦ_up : Φ up = qp.1 := by
    have h1 := hEqOn ((domC.extend (𝓡∂ 2)).map_source (by rw [domC.extend_source]; exact hqp_mem.1))
    change codC ((domC.extend (𝓡∂ 2)).symm up).1 = eqv (up, 0) at h1
    have hinv : (domC.extend (𝓡∂ 2)).symm up = qp :=
      (domC.extend (𝓡∂ 2)).left_inv (by rw [domC.extend_source]; exact hqp_mem.1)
    rw [hinv] at h1
    change codC.symm (eqv (up, 0)) = qp.1
    rw [← h1]
    exact codC.left_inv (hsub hqp_mem.1)
  have hΦ_um : Φ um = qm.1 := by
    have h1 := hEqOn ((domC.extend (𝓡∂ 2)).map_source (by rw [domC.extend_source]; exact hqm_mem.1))
    change codC ((domC.extend (𝓡∂ 2)).symm um).1 = eqv (um, 0) at h1
    have hinv : (domC.extend (𝓡∂ 2)).symm um = qm :=
      (domC.extend (𝓡∂ 2)).left_inv (by rw [domC.extend_source]; exact hqm_mem.1)
    rw [hinv] at h1
    change codC.symm (eqv (um, 0)) = qm.1
    rw [← h1]
    exact codC.left_inv (hsub hqm_mem.1)
  have hψ_eq : locH up = locH um := by
    change ψ up = ψ um
    simp only [ψ, Function.comp_apply, hΦ_up, hΦ_um, projXY, qp, qm]
    rfl
  have hu_eq : up = um := locH.injOn hqp_mem.2 hqm_mem.2 hψ_eq
  have hq_eq : qp.1 = qm.1 := by rw [← hΦ_up, ← hΦ_um, hu_eq]
  have h2_eq : (qp.1) 2 = (qm.1) 2 := congrFun (congrArg WithLp.ofLp hq_eq) 2
  simp only [qp, qm, mk3_two] at h2_eq
  have : 0 < ε ^ 3 := by positivity
  linarith

end OMA.P_mo_464387

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464387.main) := by
  intro hmain
  have hres :=
    hmain OMA.P_mo_464387.cuspS OMA.P_mo_464387.surfaceCharts OMA.P_mo_464387.closureCharts
      OMA.P_mo_464387.normalField OMA.P_mo_464387.isManifold_cuspS
      OMA.P_mo_464387.isSmoothEmbedding_cuspS
      (by
        rw [OMA.P_mo_464387.boundary_closure_cuspS, Set.image_empty]
        exact OMA.P_mo_464387.isC1Curve_empty)
      (fun p => ⟨OMA.P_mo_464387.norm_normalVec _, OMA.P_mo_464387.inner_normalField_mfderiv p⟩)
      OMA.P_mo_464387.uniformContinuous_normalField
  obtain ⟨smoothCharts, hMan, hEmb⟩ := hres
  exact OMA.P_mo_464387.no_smooth_embedding smoothCharts hMan hEmb
