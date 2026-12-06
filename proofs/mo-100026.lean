import OMAStatements.S_mo_100026
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Compactification.OnePoint.Basic

open scoped BigOperators ContDiff Manifold Topology
open Filter OnePoint Set TopologicalSpace

open OMA.S_mo_100026

namespace OMA.P_mo_100026

/-- The defining relation of the blow-up of `ℂ²` at the origin inside `ℂ² × OnePoint ℂ`. -/
def blowupPred (p : Coordinates 2 × OnePoint ℂ) : Prop :=
  p.2.elim (p.1 0 = 0) (fun t => p.1 1 = t * p.1 0)

/-- The blow-up of `ℂ²` at the origin. -/
abbrev Blowup : Type :=
  { p : Coordinates 2 × OnePoint ℂ // blowupPred p }

lemma isClosed_blowupSet : IsClosed { p : Coordinates 2 × OnePoint ℂ | blowupPred p } := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨y, q⟩ hq
  simp only [mem_compl_iff, mem_setOf_eq, blowupPred] at hq
  cases q using OnePoint.rec with
  | infty =>
    simp only [OnePoint.elim_infty] at hq
    set r : ℝ := ‖y 0‖ / 2
    have hr : 0 < r := half_pos (norm_pos_iff.mpr hq)
    set M : ℝ := (‖y 1‖ + 1) / r
    let Uy : Set (Coordinates 2) := { y' | ‖y' 0 - y 0‖ < r ∧ ‖y' 1 - y 1‖ < 1 }
    let Uq : Set (OnePoint ℂ) := ((↑) '' Metric.closedBall (0 : ℂ) M)ᶜ
    have hUy_open : IsOpen Uy := by
      refine IsOpen.inter ?_ ?_
      · exact isOpen_lt ((continuous_apply 0).sub continuous_const).norm continuous_const
      · exact isOpen_lt ((continuous_apply 1).sub continuous_const).norm continuous_const
    have hUq_open : IsOpen Uq :=
      OnePoint.isOpen_compl_image_coe.mpr ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
    have hmem : (y, (∞ : OnePoint ℂ)) ∈ Uy ×ˢ Uq := by
      refine ⟨⟨?_, ?_⟩, OnePoint.infty_notMem_image_coe⟩
      · simpa using hr
      · simp
    refine Filter.mem_of_superset ((hUy_open.prod hUq_open).mem_nhds hmem) ?_
    rintro ⟨y', q'⟩ ⟨⟨h0, h1⟩, hq'⟩
    dsimp only at h0 h1 hq'
    simp only [mem_compl_iff, mem_setOf_eq, blowupPred]
    have hy'0 : r < ‖y' 0‖ := by
      have htri : ‖y 0‖ - ‖y' 0‖ ≤ ‖y' 0 - y 0‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le (y 0) (y' 0)
      have hr2 : 2 * r = ‖y 0‖ := mul_div_cancel₀ _ two_ne_zero
      linarith
    have hy'1 : ‖y' 1‖ < ‖y 1‖ + 1 := by
      have htri : ‖y' 1‖ - ‖y 1‖ ≤ ‖y' 1 - y 1‖ := norm_sub_norm_le (y' 1) (y 1)
      linarith
    cases q' using OnePoint.rec with
    | infty =>
      simp only [OnePoint.elim_infty]
      intro hzero
      rw [hzero, norm_zero] at hy'0
      linarith
    | coe t =>
      simp only [OnePoint.elim_some]
      have htM : M < ‖t‖ := by
        by_contra hle
        push_neg at hle
        apply hq'
        exact ⟨t, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, rfl⟩
      intro heq
      have hnorm : ‖y' 1‖ = ‖t‖ * ‖y' 0‖ := by
        rw [heq, norm_mul]
      have hMr : M * r = ‖y 1‖ + 1 := div_mul_cancel₀ _ hr.ne'
      have hprod : M * r < ‖t‖ * ‖y' 0‖ := by
        have hMnn : 0 ≤ M := div_nonneg (by positivity) hr.le
        calc M * r ≤ M * ‖y' 0‖ := mul_le_mul_of_nonneg_left hy'0.le hMnn
          _ < ‖t‖ * ‖y' 0‖ := mul_lt_mul_of_pos_right htM (hr.trans hy'0)
      linarith
  | coe t =>
    simp only [OnePoint.elim_some] at hq
    let S : Set (Coordinates 2 × ℂ) := { p | p.1 1 ≠ p.2 * p.1 0 }
    have hS_open : IsOpen S :=
      isOpen_ne_fun ((continuous_apply 1).comp continuous_fst)
        (continuous_snd.mul ((continuous_apply 0).comp continuous_fst))
    let f : Coordinates 2 × ℂ → Coordinates 2 × OnePoint ℂ := Prod.map id (↑)
    have hf_open : IsOpenMap f := IsOpenMap.id.prodMap OnePoint.isOpenMap_coe
    refine Filter.mem_of_superset ((hf_open S hS_open).mem_nhds ⟨(y, t), hq, rfl⟩) ?_
    rintro ⟨y', q'⟩ ⟨⟨y'', t''⟩, hne, heq⟩
    simp only [f, Prod.map_apply, id_eq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    simpa [blowupPred, S] using hne

noncomputable def invCoord (q : OnePoint ℂ) : ℂ :=
  q.elim 0 (fun t => t⁻¹)

noncomputable def invToOnePoint (s : ℂ) : OnePoint ℂ :=
  if s = 0 then OnePoint.infty else ((s⁻¹ : ℂ) : OnePoint ℂ)

lemma continuousOn_invCoord : ContinuousOn invCoord { q : OnePoint ℂ | q ≠ (0 : ℂ) } := by
  intro q hq
  refine ContinuousAt.continuousWithinAt ?_
  cases q using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty']
    change Tendsto (fun t : ℂ => t⁻¹) (coclosedCompact ℂ) (𝓝 0)
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded
  | coe t =>
    rw [OnePoint.continuousAt_coe]
    have ht : t ≠ 0 := fun h => hq (by simp [h])
    exact continuousAt_inv₀ ht

lemma continuous_invToOnePoint : Continuous invToOnePoint := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s = 0
  · subst hs
    rw [ContinuousAt, invToOnePoint, if_pos rfl]
    rw [← nhdsNE_sup_pure, tendsto_sup]
    refine ⟨?_, ?_⟩
    · have h1 : Tendsto (fun t : ℂ => ((t⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 OnePoint.infty) := by
        have hinv : Tendsto (fun t : ℂ => t⁻¹) (𝓝[≠] (0 : ℂ)) (coclosedCompact ℂ) := by
          rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
          exact Filter.tendsto_inv₀_nhdsNE_zero
        exact OnePoint.tendsto_coe_infty.comp hinv
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [mem_compl_iff, mem_singleton_iff] at ht
      simp [invToOnePoint, ht]
    · rw [tendsto_pure_left]
      intro u hu
      simpa [invToOnePoint] using mem_of_mem_nhds hu
  · have hcont : ContinuousAt (fun t : ℂ => ((t⁻¹ : ℂ) : OnePoint ℂ)) s :=
      OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hs)
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht
    simp [invToOnePoint, ht]

noncomputable def chart0 : OpenPartialHomeomorph Blowup (Coordinates 2) where
  toFun x := ![x.1.1 0, x.1.2.elim 0 id]
  invFun c := ⟨(![c 0, c 1 * c 0], (c 1 : OnePoint ℂ)), by simp [blowupPred]⟩
  source := { x : Blowup | x.1.2 ≠ OnePoint.infty }
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := OnePoint.coe_ne_infty _
  left_inv' x hx := by
    rcases x with ⟨⟨y, q⟩, hq⟩
    cases q using OnePoint.rec with
    | infty => exact (hx rfl).elim
    | coe t =>
      simp only [OnePoint.elim_some, id_eq] at hq ⊢
      apply Subtype.ext
      apply Prod.ext
      · ext i
        fin_cases i
        · simp
        · simpa using hq.symm
      · simp
  right_inv' c _ := by
    ext i
    fin_cases i <;> simp
  open_source := isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val)
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    rw [continuousAt_pi]
    intro i
    fin_cases i
    · exact ((continuous_apply (0 : Fin 2)).comp (continuous_fst.comp continuous_subtype_val)).continuousAt
    · have hq : ContinuousAt (fun q : OnePoint ℂ => q.elim 0 id) x.1.2 := by
        rcases OnePoint.ne_infty_iff_exists.mp hx with ⟨t, ht⟩
        rw [← ht, OnePoint.continuousAt_coe]
        exact continuous_id.continuousAt
      exact ContinuousAt.comp (f := fun y : Blowup => y.1.2) hq
        (continuous_snd.comp continuous_subtype_val).continuousAt
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ ?_
    · rw [continuous_pi_iff]
      intro i
      fin_cases i
      · exact continuous_apply (0 : Fin 2)
      · exact (continuous_apply (1 : Fin 2)).mul (continuous_apply (0 : Fin 2))
    · exact OnePoint.continuous_coe.comp (continuous_apply 1)

noncomputable def chart1 : OpenPartialHomeomorph Blowup (Coordinates 2) where
  toFun x := ![x.1.1 1, invCoord x.1.2]
  invFun c := ⟨(![c 1 * c 0, c 0], invToOnePoint (c 1)), by
    by_cases h : c 1 = 0
    · simp [blowupPred, invToOnePoint, h]
    · simp [blowupPred, invToOnePoint, h, mul_assoc]⟩
  source := { x : Blowup | x.1.2 ≠ (0 : ℂ) }
  target := Set.univ
  map_source' _ _ := trivial
  map_target' c _ := by
    simp only [mem_setOf_eq]
    by_cases h : c 1 = 0
    · simp [invToOnePoint, h]
    · simp [invToOnePoint, h, inv_ne_zero h]
  left_inv' x hx := by
    rcases x with ⟨⟨y, q⟩, hq⟩
    cases q using OnePoint.rec with
    | infty =>
      simp only [blowupPred, OnePoint.elim_infty] at hq
      apply Subtype.ext
      apply Prod.ext
      · ext i
        fin_cases i
        · simp [invCoord, hq]
        · simp [invCoord]
      · simp [invCoord, invToOnePoint]
    | coe t =>
      simp only [blowupPred, OnePoint.elim_some] at hq
      have ht : t ≠ 0 := fun h => hx (by simp [h])
      apply Subtype.ext
      apply Prod.ext
      · ext i
        fin_cases i
        · simp [invCoord, hq, inv_mul_cancel_left₀ ht]
        · simp [invCoord]
      · simp [invCoord, invToOnePoint, inv_ne_zero ht]
  right_inv' c _ := by
    ext i
    fin_cases i
    · simp
    · by_cases h : c 1 = 0
      · simp [invCoord, invToOnePoint, h]
      · simp [invCoord, invToOnePoint, h]
  open_source := isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val)
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    rw [continuousAt_pi]
    intro i
    fin_cases i
    · exact ((continuous_apply (1 : Fin 2)).comp (continuous_fst.comp continuous_subtype_val)).continuousAt
    · have hinv : ContinuousAt invCoord x.1.2 :=
        continuousOn_invCoord.continuousAt (isOpen_ne.mem_nhds hx)
      exact ContinuousAt.comp (f := fun y : Blowup => y.1.2) hinv
        (continuous_snd.comp continuous_subtype_val).continuousAt
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ ?_
    · rw [continuous_pi_iff]
      intro i
      fin_cases i
      · exact (continuous_apply (1 : Fin 2)).mul (continuous_apply (0 : Fin 2))
      · exact continuous_apply (0 : Fin 2)
    · exact continuous_invToOnePoint.comp (continuous_apply 1)

open scoped Classical in
noncomputable instance : ChartedSpace (Coordinates 2) Blowup where
  atlas := {chart0, chart1}
  chartAt x := if x.1.2 = OnePoint.infty then chart1 else chart0
  mem_chart_source x := by
    by_cases h : x.1.2 = OnePoint.infty
    · simp [h, chart1]
    · simp [h, chart0]
  chart_mem_atlas x := by
    by_cases h : x.1.2 = OnePoint.infty
    · simp [h]
    · simp [h]

lemma chartAt_eq_chart1 {x : Blowup} (h : x.1.2 = OnePoint.infty) :
    chartAt (Coordinates 2) x = chart1 := by
  classical
  exact if_pos h

lemma chartAt_eq_chart0 {x : Blowup} (h : x.1.2 ≠ OnePoint.infty) :
    chartAt (Coordinates 2) x = chart0 := by
  classical
  exact if_neg h

lemma transition_contDiffOn :
    ContDiffOn ℂ ω (fun c : Coordinates 2 => ![c 1 * c 0, (c 1)⁻¹])
      { c : Coordinates 2 | c 1 ≠ 0 } := by
  intro c hc
  refine ContDiffAt.contDiffWithinAt ?_
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact (contDiffAt_apply ℂ ℂ (1 : Fin 2) c).mul (contDiffAt_apply ℂ ℂ (0 : Fin 2) c)
  · exact (contDiffAt_apply ℂ ℂ (1 : Fin 2) c).inv hc

lemma chart0_apply (x : Blowup) : chart0 x = ![x.1.1 0, x.1.2.elim 0 id] := rfl
lemma chart0_symm_apply (c : Coordinates 2) :
    (chart0.symm c).1 = (![c 0, c 1 * c 0], (c 1 : OnePoint ℂ)) := rfl
lemma chart1_apply (x : Blowup) : chart1 x = ![x.1.1 1, invCoord x.1.2] := rfl
lemma chart1_symm_apply (c : Coordinates 2) :
    (chart1.symm c).1 = (![c 1 * c 0, c 0], invToOnePoint (c 1)) := rfl

lemma chart0_symm_trans_chart1 :
    ContDiffOn ℂ ω (chart0.symm ≫ₕ chart1) (chart0.symm ≫ₕ chart1).source := by
  have hsub : (chart0.symm ≫ₕ chart1).source ⊆ { c : Coordinates 2 | c 1 ≠ 0 } := by
    intro c hc
    have h1 : (chart0.symm c).1.2 ≠ (0 : ℂ) := hc.2
    rw [chart0_symm_apply] at h1
    intro h0
    exact h1 (by simp [h0])
  refine (transition_contDiffOn.mono hsub).congr ?_
  intro c hc
  ext i
  change (chart1 (chart0.symm c)) i = ![c 1 * c 0, (c 1)⁻¹] i
  rw [chart1_apply, chart0_symm_apply]
  fin_cases i <;> simp [invCoord]

lemma chart1_symm_trans_chart0 :
    ContDiffOn ℂ ω (chart1.symm ≫ₕ chart0) (chart1.symm ≫ₕ chart0).source := by
  have hsub : (chart1.symm ≫ₕ chart0).source ⊆ { c : Coordinates 2 | c 1 ≠ 0 } := by
    intro c hc
    have h1 : (chart1.symm c).1.2 ≠ OnePoint.infty := hc.2
    rw [chart1_symm_apply] at h1
    intro h0
    exact h1 (by simp [invToOnePoint, h0])
  refine (transition_contDiffOn.mono hsub).congr ?_
  intro c hc
  have hne : c 1 ≠ 0 := hsub hc
  ext i
  change (chart0 (chart1.symm c)) i = ![c 1 * c 0, (c 1)⁻¹] i
  rw [chart0_apply, chart1_symm_apply]
  fin_cases i <;> simp [invToOnePoint, hne]

instance : IsManifold 𝓘(ℂ, Coordinates 2) ω Blowup := by
  refine isManifold_of_contDiffOn 𝓘(ℂ, Coordinates 2) ω Blowup ?_
  intro e e' he he'
  simp only [atlas, mem_insert_iff, mem_singleton_iff] at he he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, preimage_id_eq, range_id, inter_univ]
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · refine contDiffOn_id.congr ?_
    intro c hc
    exact chart0.right_inv hc.1
  · exact chart0_symm_trans_chart1
  · exact chart1_symm_trans_chart0
  · refine contDiffOn_id.congr ?_
    intro c hc
    exact chart1.right_inv hc.1

instance : SecondCountableTopology Blowup := by
  let B : Set (Set (Coordinates 2)) := countableBasis (Coordinates 2)
  let b : Set (Set Blowup) := ((fun s => chart0.symm '' s) '' B) ∪ ((fun s => chart1.symm '' s) '' B)
  have hb_count : b.Countable :=
    ((countable_countableBasis (Coordinates 2)).image _).union
      ((countable_countableBasis (Coordinates 2)).image _)
  have hb_basis : IsTopologicalBasis b := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro u (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · have hs_open : IsOpen s := isOpen_of_mem_countableBasis hs
        have heq : chart0.symm '' s = chart0.source ∩ chart0 ⁻¹' s := by
          ext x
          constructor
          · rintro ⟨c, hc, rfl⟩
            exact ⟨chart0.map_target trivial, by simpa [chart0.right_inv trivial] using hc⟩
          · rintro ⟨hx, hcx⟩
            exact ⟨chart0 x, hcx, chart0.left_inv hx⟩
        dsimp only
        rw [heq]
        exact chart0.continuousOn_toFun.isOpen_inter_preimage chart0.open_source hs_open
      · have hs_open : IsOpen s := isOpen_of_mem_countableBasis hs
        have heq : chart1.symm '' s = chart1.source ∩ chart1 ⁻¹' s := by
          ext x
          constructor
          · rintro ⟨c, hc, rfl⟩
            exact ⟨chart1.map_target trivial, by simpa [chart1.right_inv trivial] using hc⟩
          · rintro ⟨hx, hcx⟩
            exact ⟨chart1 x, hcx, chart1.left_inv hx⟩
        dsimp only
        rw [heq]
        exact chart1.continuousOn_toFun.isOpen_inter_preimage chart1.open_source hs_open
    · intro x u hx hu
      by_cases hinf : x.1.2 = OnePoint.infty
      · have hx1 : x ∈ chart1.source := by simp [chart1, hinf]
        have hopen : IsOpen (chart1.symm ⁻¹' (u ∩ chart1.source)) := by
          have : chart1.symm ⁻¹' (u ∩ chart1.source) = chart1.target ∩ chart1.symm ⁻¹' (u ∩ chart1.source) := by
            simp [chart1]
          rw [this]
          exact chart1.continuousOn_invFun.isOpen_inter_preimage chart1.open_target
            (hu.inter chart1.open_source)
        have hmem : chart1 x ∈ chart1.symm ⁻¹' (u ∩ chart1.source) := by
          simp [chart1.left_inv hx1, hx, hx1]
        rcases (isBasis_countableBasis (Coordinates 2)).exists_subset_of_mem_open hmem hopen with
          ⟨s, hsB, hxs, hsu⟩
        refine ⟨chart1.symm '' s, Or.inr ⟨s, hsB, rfl⟩, ⟨chart1 x, hxs, chart1.left_inv hx1⟩, ?_⟩
        rintro _ ⟨c, hc, rfl⟩
        exact (hsu hc).1
      · have hx0 : x ∈ chart0.source := by simp [chart0, hinf]
        have hopen : IsOpen (chart0.symm ⁻¹' (u ∩ chart0.source)) := by
          have : chart0.symm ⁻¹' (u ∩ chart0.source) = chart0.target ∩ chart0.symm ⁻¹' (u ∩ chart0.source) := by
            simp [chart0]
          rw [this]
          exact chart0.continuousOn_invFun.isOpen_inter_preimage chart0.open_target
            (hu.inter chart0.open_source)
        have hmem : chart0 x ∈ chart0.symm ⁻¹' (u ∩ chart0.source) := by
          simp [chart0.left_inv hx0, hx, hx0]
        rcases (isBasis_countableBasis (Coordinates 2)).exists_subset_of_mem_open hmem hopen with
          ⟨s, hsB, hxs, hsu⟩
        refine ⟨chart0.symm '' s, Or.inl ⟨s, hsB, rfl⟩, ⟨chart0 x, hxs, chart0.left_inv hx0⟩, ?_⟩
        rintro _ ⟨c, hc, rfl⟩
        exact (hsu hc).1
  exact hb_basis.secondCountableTopology hb_count

/-- The blow-up projection `Blowup → ℂ²`. -/
def proj (x : Blowup) : Coordinates 2 := x.1.1

lemma continuous_proj : Continuous proj :=
  continuous_fst.comp continuous_subtype_val

lemma isProperMap_proj : IsProperMap proj :=
  isProperMap_fst_of_compactSpace.comp isClosed_blowupSet.isProperMap_subtypeVal

lemma surjective_proj : Function.Surjective proj := by
  intro y
  by_cases h0 : y 0 = 0
  · exact ⟨⟨(y, OnePoint.infty), by simpa [blowupPred] using h0⟩, rfl⟩
  · refine ⟨⟨(y, ((y 1 / y 0 : ℂ) : OnePoint ℂ)), ?_⟩, rfl⟩
    simp [blowupPred, div_mul_cancel₀ _ h0]

lemma contMDiff_proj :
    ContMDiff 𝓘(ℂ, Coordinates 2) 𝓘(ℂ, Coordinates 2) ω proj := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_proj.continuousAt, ?_⟩
  have h1 : ContDiff ℂ ω (fun c : Coordinates 2 => ![c 0, c 1 * c 0]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · simpa using contDiff_apply ℂ ℂ (0 : Fin 2)
    · simpa using (contDiff_apply ℂ ℂ (1 : Fin 2)).mul (contDiff_apply ℂ ℂ (0 : Fin 2))
  have h2 : ContDiff ℂ ω (fun c : Coordinates 2 => ![c 1 * c 0, c 0]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · simpa using (contDiff_apply ℂ ℂ (1 : Fin 2)).mul (contDiff_apply ℂ ℂ (0 : Fin 2))
    · simpa using contDiff_apply ℂ ℂ (0 : Fin 2)
  by_cases hinf : x.1.2 = OnePoint.infty
  · have hchart : chartAt (Coordinates 2) x = chart1 := chartAt_eq_chart1 hinf
    have hfun : (↑(chartAt (Coordinates 2) (proj x)) ∘ proj ∘
        ↑(chartAt (Coordinates 2) x).symm) =
        fun c : Coordinates 2 => ![c 1 * c 0, c 0] := by
      ext c i
      simp only [hchart, chartAt_self_eq, proj, Function.comp_apply,
        OpenPartialHomeomorph.refl_apply]
      rfl
    simpa [extChartAt, hfun] using h2.contDiffWithinAt
  · have hchart : chartAt (Coordinates 2) x = chart0 := chartAt_eq_chart0 hinf
    have hfun : (↑(chartAt (Coordinates 2) (proj x)) ∘ proj ∘
        ↑(chartAt (Coordinates 2) x).symm) =
        fun c : Coordinates 2 => ![c 0, c 1 * c 0] := by
      ext c i
      simp only [hchart, chartAt_self_eq, proj, Function.comp_apply,
        OpenPartialHomeomorph.refl_apply]
      rfl
    simpa [extChartAt, hfun] using h1.contDiffWithinAt

lemma isConnected_onePoint_complex : IsConnected (Set.univ : Set (OnePoint ℂ)) := by
  have hconn : IsConnected (Set.range ((↑) : ℂ → OnePoint ℂ)) := by
    rw [← Set.image_univ]
    exact isConnected_univ.image _ OnePoint.continuous_coe.continuousOn
  have hclos : closure (Set.range ((↑) : ℂ → OnePoint ℂ)) = Set.univ :=
    OnePoint.denseRange_coe.closure_eq
  rw [← hclos]
  exact hconn.closure

lemma fiber_compact_connected (y : Coordinates 2) :
    IsCompact (proj ⁻¹' {y}) ∧ IsConnected (proj ⁻¹' {y}) := by
  by_cases hy : y = 0
  · subst hy
    let emb : OnePoint ℂ → Blowup := fun q =>
      ⟨(0, q), by cases q using OnePoint.rec <;> simp [blowupPred]⟩
    have hemb_cont : Continuous emb :=
      Continuous.subtype_mk (continuous_const.prodMk continuous_id) _
    have hpre : proj ⁻¹' {(0 : Coordinates 2)} = emb '' Set.univ := by
      ext x
      constructor
      · intro hx
        refine ⟨x.1.2, trivial, ?_⟩
        apply Subtype.ext
        apply Prod.ext
        · exact hx.symm
        · rfl
      · rintro ⟨q, -, rfl⟩
        rfl
    rw [hpre]
    exact ⟨isCompact_univ.image hemb_cont, isConnected_onePoint_complex.image emb hemb_cont.continuousOn⟩
  · have hsub : ∀ x₁ x₂ : Blowup, proj x₁ = y → proj x₂ = y → x₁ = x₂ := by
      intro x₁ x₂ h₁ h₂
      apply Subtype.ext
      apply Prod.ext
      · exact h₁.trans h₂.symm
      · have hp1 : blowupPred (y, x₁.1.2) := by
          have heq : (y, x₁.1.2) = x₁.1 := Prod.ext h₁.symm rfl
          rw [heq]
          exact x₁.2
        have hp2 : blowupPred (y, x₂.1.2) := by
          have heq : (y, x₂.1.2) = x₂.1 := Prod.ext h₂.symm rfl
          rw [heq]
          exact x₂.2
        by_cases hy0 : y 0 = 0
        · have hy1 : y 1 ≠ 0 := by
            intro h1
            apply hy
            ext i
            fin_cases i <;> simp [hy0, h1]
          cases hq1 : x₁.1.2 using OnePoint.rec with
          | infty =>
            cases hq2 : x₂.1.2 using OnePoint.rec with
            | infty => rfl
            | coe t₂ =>
              simp [blowupPred, hq2, hy0] at hp2
              exact (hy1 hp2).elim
          | coe t₁ =>
            simp [blowupPred, hq1, hy0] at hp1
            exact (hy1 hp1).elim
        · cases hq1 : x₁.1.2 using OnePoint.rec with
          | infty =>
            simp [blowupPred, hq1] at hp1
            exact (hy0 hp1).elim
          | coe t₁ =>
            cases hq2 : x₂.1.2 using OnePoint.rec with
            | infty =>
              simp [blowupPred, hq2] at hp2
              exact (hy0 hp2).elim
            | coe t₂ =>
              simp [blowupPred, hq1] at hp1
              simp [blowupPred, hq2] at hp2
              have ht : t₁ = t₂ := mul_right_cancel₀ hy0 (hp1.symm.trans hp2)
              simp [ht]
    rcases surjective_proj y with ⟨x₀, hx₀⟩
    have hpre : proj ⁻¹' {y} = {x₀} := by
      ext x
      constructor
      · intro hx
        exact hsub x x₀ hx hx₀
      · rintro rfl
        exact hx₀
    rw [hpre]
    exact ⟨isCompact_singleton, isConnected_singleton⟩

lemma fiberEquations_proj (x z : Blowup) :
    fiberEquations (n := 2) proj x z = proj z - proj x := rfl

lemma germsGeneratedBy_refl {r : ℕ} (x : Blowup) (g : Blowup → Coordinates r) :
    germsGeneratedBy (m := 2) x g g := by
  intro i
  refine ⟨fun j _ => if j = i then 1 else 0, ?_, ?_⟩
  · intro j
    exact contMDiffAt_const
  · refine Filter.Eventually.of_forall fun z => ?_
    simp

lemma hasMFDerivAt_proj_chart0 (x : Blowup) (hx : x.1.2 ≠ OnePoint.infty) :
    let t := x.1.2.elim 0 id
    let z := x.1.1 0
    let L : Coordinates 2 →L[ℂ] Coordinates 2 :=
      ContinuousLinearMap.pi fun i =>
        Fin.cases (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2))
          (fun _ => t • ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2) +
            z • ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)) i
    HasMFDerivAt 𝓘(ℂ, Coordinates 2) 𝓘(ℂ, Coordinates 2) proj x L := by
  intro t z L
  refine ⟨continuous_proj.continuousAt, ?_⟩
  have hchart : chartAt (Coordinates 2) x = chart0 := chartAt_eq_chart0 hx
  have hfun : writtenInExtChartAt 𝓘(ℂ, Coordinates 2) 𝓘(ℂ, Coordinates 2) x proj =
      fun c : Coordinates 2 => ![c 0, c 1 * c 0] := by
    ext c i
    simp only [writtenInExtChartAt, extChartAt, hchart, chartAt_self_eq, proj, Function.comp_apply]
    rfl
  rw [hfun]
  have hc0 : (extChartAt 𝓘(ℂ, Coordinates 2) x) x = ![z, t] := by
    ext i
    fin_cases i <;> simp [extChartAt, hchart, chart0, z, t]
  rw [hc0]
  have hfd : HasFDerivAt (fun c : Coordinates 2 => ![c 0, c 1 * c 0]) L ![z, t] := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).hasFDerivAt
    · have h0 : HasFDerivAt (fun c : Coordinates 2 => c 0)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)) ![z, t] :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).hasFDerivAt
      have h1 : HasFDerivAt (fun c : Coordinates 2 => c 1)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)) ![z, t] :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).hasFDerivAt
      have hmul : HasFDerivAt (fun c : Coordinates 2 => c 1 * c 0)
          ((![z, t] : Coordinates 2) 1 • ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2) +
            (![z, t] : Coordinates 2) 0 • ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)) ![z, t] :=
        h1.mul h0
      change HasFDerivAt (fun c : Coordinates 2 => c 1 * c 0)
        (t • ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2) +
          z • ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)) ![z, t]
      simpa using hmul
  exact hfd.hasFDerivWithinAt

lemma hasMFDerivAt_proj_chart1 (x : Blowup) (hx : x.1.2 = OnePoint.infty) :
    let w := x.1.1 1
    let L : Coordinates 2 →L[ℂ] Coordinates 2 :=
      ContinuousLinearMap.pi fun i =>
        Fin.cases (w • ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2))
          (fun _ => ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)) i
    HasMFDerivAt 𝓘(ℂ, Coordinates 2) 𝓘(ℂ, Coordinates 2) proj x L := by
  intro w L
  refine ⟨continuous_proj.continuousAt, ?_⟩
  have hchart : chartAt (Coordinates 2) x = chart1 := chartAt_eq_chart1 hx
  have hfun : writtenInExtChartAt 𝓘(ℂ, Coordinates 2) 𝓘(ℂ, Coordinates 2) x proj =
      fun c : Coordinates 2 => ![c 1 * c 0, c 0] := by
    ext c i
    simp only [writtenInExtChartAt, extChartAt, hchart, chartAt_self_eq, proj, Function.comp_apply]
    rfl
  rw [hfun]
  have hc0 : (extChartAt 𝓘(ℂ, Coordinates 2) x) x = ![w, 0] := by
    ext i
    fin_cases i <;> simp [extChartAt, hchart, chart1, w, hx, invCoord]
  rw [hc0]
  have hfd : HasFDerivAt (fun c : Coordinates 2 => ![c 1 * c 0, c 0]) L ![w, 0] := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · have h0 : HasFDerivAt (fun c : Coordinates 2 => c 0)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)) ![w, 0] :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).hasFDerivAt
      have h1 : HasFDerivAt (fun c : Coordinates 2 => c 1)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)) ![w, 0] :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).hasFDerivAt
      have hmul : HasFDerivAt (fun c : Coordinates 2 => c 1 * c 0)
          ((0 : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2) +
            w • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)) ![w, 0] :=
        h1.mul h0
      have heq : (0 : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2) +
          w • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2) =
          w • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2) := by
        ext v
        simp
      rw [heq] at hmul
      exact hmul
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).hasFDerivAt
  exact hfd.hasFDerivWithinAt

lemma surjective_mfderiv_proj_of_ne_zero (x : Blowup) (hfx : proj x ≠ 0) :
    Function.Surjective (mfderiv 𝓘(ℂ, Coordinates 2) 𝓘(ℂ, Coordinates 2) proj x) := by
  by_cases hinf : x.1.2 = OnePoint.infty
  · have hw : x.1.1 1 ≠ 0 := by
      intro h1
      have h0 : x.1.1 0 = 0 := by simpa [blowupPred, hinf] using x.2
      apply hfx
      ext i
      fin_cases i <;> simp [proj, h0, h1]
    have hmf := hasMFDerivAt_proj_chart1 x hinf
    rw [hmf.mfderiv]
    intro v
    refine ⟨![v 1, v 0 / x.1.1 1], ?_⟩
    funext i
    fin_cases i
    · change x.1.1 1 * (v 0 / x.1.1 1) = v 0
      exact mul_div_cancel₀ _ hw
    · rfl
  · have hz : x.1.1 0 ≠ 0 := by
      intro h0
      rcases OnePoint.ne_infty_iff_exists.mp hinf with ⟨t, ht⟩
      have h1 : x.1.1 1 = 0 := by
        have hp := x.2
        simp [blowupPred, ← ht, h0] at hp
        exact hp
      apply hfx
      ext i
      fin_cases i <;> simp [proj, h0, h1]
    have hmf := hasMFDerivAt_proj_chart0 x hinf
    rw [hmf.mfderiv]
    intro v
    set t := x.1.2.elim 0 id
    refine ⟨![v 0, (v 1 - t * v 0) / x.1.1 0], ?_⟩
    funext i
    fin_cases i
    · rfl
    · change t * v 0 + x.1.1 0 * ((v 1 - t * v 0) / x.1.1 0) = v 1
      rw [mul_div_cancel₀ _ hz]
      ring

lemma contMDiffAt_chart0_coord1 (x : Blowup) (hx : x.1.2 ≠ OnePoint.infty) :
    ContMDiffAt 𝓘(ℂ, Coordinates 2) 𝓘(ℂ) ω (fun z : Blowup => chart0 z 1) x := by
  rw [contMDiffAt_iff]
  have hchart : chartAt (Coordinates 2) x = chart0 := chartAt_eq_chart0 hx
  refine ⟨?_, ?_⟩
  · exact ((continuous_apply (1 : Fin 2)).continuousAt.comp
      (chart0.continuousOn_toFun.continuousAt (chart0.open_source.mem_nhds hx)))
  · have hfun : (↑(chartAt ℂ (chart0 x 1)) ∘ (fun z : Blowup => chart0 z 1) ∘
        ↑(chartAt (Coordinates 2) x).symm) = fun c : Coordinates 2 => c 1 := by
      ext c
      simp only [hchart, chartAt_self_eq, Function.comp_apply, OpenPartialHomeomorph.refl_apply]
      exact congrFun (chart0.right_inv trivial) 1
    simpa [extChartAt, hfun] using (contDiff_apply ℂ ℂ (1 : Fin 2) (n := ω)).contDiffWithinAt

lemma contMDiffAt_chart1_coord1 (x : Blowup) (hx : x.1.2 = OnePoint.infty) :
    ContMDiffAt 𝓘(ℂ, Coordinates 2) 𝓘(ℂ) ω (fun z : Blowup => chart1 z 1) x := by
  rw [contMDiffAt_iff]
  have hchart : chartAt (Coordinates 2) x = chart1 := chartAt_eq_chart1 hx
  have hx1 : x ∈ chart1.source := by simp [chart1, hx]
  refine ⟨?_, ?_⟩
  · exact ((continuous_apply (1 : Fin 2)).continuousAt.comp
      (chart1.continuousOn_toFun.continuousAt (chart1.open_source.mem_nhds hx1)))
  · have hfun : (↑(chartAt ℂ (chart1 x 1)) ∘ (fun z : Blowup => chart1 z 1) ∘
        ↑(chartAt (Coordinates 2) x).symm) = fun c : Coordinates 2 => c 1 := by
      ext c
      simp only [hchart, chartAt_self_eq, Function.comp_apply, OpenPartialHomeomorph.refl_apply]
      exact congrFun (chart1.right_inv trivial) 1
    simpa [extChartAt, hfun] using (contDiff_apply ℂ ℂ (1 : Fin 2) (n := ω)).contDiffWithinAt

lemma smoothReducedFiberAt_proj (x : Blowup) :
    smoothReducedFiberAt (m := 2) (n := 2) proj x := by
  by_cases hfx : proj x ≠ 0
  · refine ⟨2, fiberEquations (n := 2) proj x, by simp [fiberEquations_proj], ?_, ?_,
      germsGeneratedBy_refl x _, germsGeneratedBy_refl x _⟩
    · have hsub : ContMDiff 𝓘(ℂ, Coordinates 2) 𝓘(ℂ, Coordinates 2) ω
          (fun y : Coordinates 2 => y - proj x) :=
        contMDiff_iff_contDiff.mpr (contDiff_id.sub contDiff_const)
      exact (hsub (proj x)).comp x (contMDiff_proj x)
    · have hsurj := surjective_mfderiv_proj_of_ne_zero x hfx
      have heq : mfderiv 𝓘(ℂ, Coordinates 2) 𝓘(ℂ, Coordinates 2) (fiberEquations (n := 2) proj x) x =
          mfderiv 𝓘(ℂ, Coordinates 2) 𝓘(ℂ, Coordinates 2) proj x := by
        have hdiff : HasMFDerivAt 𝓘(ℂ, Coordinates 2) 𝓘(ℂ, Coordinates 2)
            (fun y : Coordinates 2 => y - proj x) (proj x) (ContinuousLinearMap.id ℂ (Coordinates 2)) :=
          hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id (proj x)).sub_const (proj x))
        have hproj : MDifferentiableAt 𝓘(ℂ, Coordinates 2) 𝓘(ℂ, Coordinates 2) proj x :=
          (contMDiff_proj x).mdifferentiableAt (by simp)
        have hcomp := hdiff.comp x hproj.hasMFDerivAt
        have hmf := hcomp.mfderiv
        change mfderiv 𝓘(ℂ, Coordinates 2) 𝓘(ℂ, Coordinates 2) (fiberEquations (n := 2) proj x) x =
          (ContinuousLinearMap.id ℂ (Coordinates 2)).comp
            (mfderiv 𝓘(ℂ, Coordinates 2) 𝓘(ℂ, Coordinates 2) proj x) at hmf
        exact hmf.trans (ContinuousLinearMap.id_comp _)
      rw [heq]
      exact hsurj
  · push Not at hfx
    by_cases hinf : x.1.2 = OnePoint.infty
    · let g : Blowup → Coordinates 1 := fun z _ => proj z 1
      refine ⟨1, g, ?_, ?_, ?_, ?_, ?_⟩
      · ext i
        simp [g, hfx]
      · have hlin : ContMDiff 𝓘(ℂ, Coordinates 2) 𝓘(ℂ, Coordinates 1) ω
            (fun y : Coordinates 2 => (fun _ : Fin 1 => y 1)) := by
          rw [contMDiff_iff_contDiff]
          rw [contDiff_pi]
          intro _
          exact contDiff_apply ℂ ℂ (1 : Fin 2)
        exact (hlin (proj x)).comp x (contMDiff_proj x)
      · let L : Coordinates 2 →L[ℂ] Coordinates 1 :=
          ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)
        have hmf : HasMFDerivAt 𝓘(ℂ, Coordinates 2) 𝓘(ℂ, Coordinates 1) g x L := by
          refine ⟨(continuous_pi fun _ => (continuous_apply 1).comp continuous_proj).continuousAt, ?_⟩
          have hfun : writtenInExtChartAt 𝓘(ℂ, Coordinates 2) 𝓘(ℂ, Coordinates 1) x g =
              fun c : Coordinates 2 => fun _ : Fin 1 => c 0 := by
            have hchart : chartAt (Coordinates 2) x = chart1 := chartAt_eq_chart1 hinf
            ext c i
            simp only [writtenInExtChartAt, extChartAt, hchart, chartAt_self_eq, g, proj,
              Function.comp_apply]
            rfl
          rw [hfun]
          have hfd : HasFDerivAt (fun c : Coordinates 2 => fun _ : Fin 1 => c 0) L
              ((extChartAt 𝓘(ℂ, Coordinates 2) x) x) := by
            rw [hasFDerivAt_pi]
            intro _
            exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).hasFDerivAt
          exact hfd.hasFDerivWithinAt
        rw [hmf.mfderiv]
        intro v
        refine ⟨![v 0, 0], ?_⟩
        funext i
        fin_cases i
        rfl
      · intro i
        refine ⟨fun j _ => if j = 1 then 1 else 0, fun _ => contMDiffAt_const, ?_⟩
        refine Filter.Eventually.of_forall fun z => ?_
        simp [g, fiberEquations_proj, hfx]
      · intro i
        fin_cases i
        · refine ⟨fun _ z => chart1 z 1, fun _ => contMDiffAt_chart1_coord1 x hinf, ?_⟩
          have hx1 : x ∈ chart1.source := by simp [chart1, hinf]
          filter_upwards [chart1.open_source.mem_nhds hx1] with z hz
          simp only [Fin.sum_univ_one, fiberEquations_proj, hfx, sub_zero, g]
          rcases z with ⟨⟨y, q⟩, hq⟩
          cases q using OnePoint.rec with
          | infty =>
            simp only [blowupPred, OnePoint.elim_infty] at hq
            simp [proj, chart1, invCoord, hq]
          | coe t =>
            simp only [blowupPred, OnePoint.elim_some] at hq
            have ht : t ≠ 0 := fun h => hz (by simp [h])
            simp [proj, chart1, invCoord, hq, inv_mul_cancel_left₀ ht]
        · refine ⟨fun _ _ => 1, fun _ => contMDiffAt_const, ?_⟩
          refine Filter.Eventually.of_forall fun z => ?_
          simp [g, fiberEquations_proj, hfx]
    · let g : Blowup → Coordinates 1 := fun z _ => proj z 0
      refine ⟨1, g, ?_, ?_, ?_, ?_, ?_⟩
      · ext i
        simp [g, hfx]
      · have hlin : ContMDiff 𝓘(ℂ, Coordinates 2) 𝓘(ℂ, Coordinates 1) ω
            (fun y : Coordinates 2 => (fun _ : Fin 1 => y 0)) := by
          rw [contMDiff_iff_contDiff]
          rw [contDiff_pi]
          intro _
          exact contDiff_apply ℂ ℂ (0 : Fin 2)
        exact (hlin (proj x)).comp x (contMDiff_proj x)
      · let L : Coordinates 2 →L[ℂ] Coordinates 1 :=
          ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)
        have hmf : HasMFDerivAt 𝓘(ℂ, Coordinates 2) 𝓘(ℂ, Coordinates 1) g x L := by
          refine ⟨(continuous_pi fun _ => (continuous_apply 0).comp continuous_proj).continuousAt, ?_⟩
          have hfun : writtenInExtChartAt 𝓘(ℂ, Coordinates 2) 𝓘(ℂ, Coordinates 1) x g =
              fun c : Coordinates 2 => fun _ : Fin 1 => c 0 := by
            have hchart : chartAt (Coordinates 2) x = chart0 := chartAt_eq_chart0 hinf
            ext c i
            simp only [writtenInExtChartAt, extChartAt, hchart, chartAt_self_eq, g, proj,
              Function.comp_apply]
            rfl
          rw [hfun]
          have hfd : HasFDerivAt (fun c : Coordinates 2 => fun _ : Fin 1 => c 0) L
              ((extChartAt 𝓘(ℂ, Coordinates 2) x) x) := by
            rw [hasFDerivAt_pi]
            intro _
            exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).hasFDerivAt
          exact hfd.hasFDerivWithinAt
        rw [hmf.mfderiv]
        intro v
        refine ⟨![v 0, 0], ?_⟩
        funext i
        fin_cases i
        rfl
      · intro i
        refine ⟨fun j _ => if j = 0 then 1 else 0, fun _ => contMDiffAt_const, ?_⟩
        refine Filter.Eventually.of_forall fun z => ?_
        simp [g, fiberEquations_proj, hfx]
      · intro i
        fin_cases i
        · refine ⟨fun _ _ => 1, fun _ => contMDiffAt_const, ?_⟩
          refine Filter.Eventually.of_forall fun z => ?_
          simp [g, fiberEquations_proj, hfx]
        · refine ⟨fun _ z => chart0 z 1, fun _ => contMDiffAt_chart0_coord1 x hinf, ?_⟩
          have hx0 : x ∈ chart0.source := hinf
          filter_upwards [chart0.open_source.mem_nhds hx0] with z hz
          simp only [Fin.sum_univ_one, fiberEquations_proj, hfx, sub_zero, g]
          rcases z with ⟨⟨y, q⟩, hq⟩
          cases q using OnePoint.rec with
          | infty => exact (hz rfl).elim
          | coe t =>
            simp only [blowupPred, OnePoint.elim_some] at hq
            have hc : chart0 ⟨(y, (t : OnePoint ℂ)), hq⟩ 1 = t := rfl
            simp [proj, hc, hq]

lemma not_homeomorph_fibers :
    ¬ Nonempty ({x : Blowup // proj x = 0} ≃ₜ {x : Blowup // proj x = ![1, 0]}) := by
  rintro ⟨e⟩
  let x₁ : {x : Blowup // proj x = 0} :=
    ⟨⟨(0, OnePoint.infty), by simp [blowupPred]⟩, rfl⟩
  let x₂ : {x : Blowup // proj x = 0} :=
    ⟨⟨(0, (0 : ℂ)), by simp [blowupPred]⟩, rfl⟩
  have hne : x₁ ≠ x₂ := by
    intro h
    have hq : (∞ : OnePoint ℂ) = (0 : ℂ) :=
      congrArg (fun a : {x : Blowup // proj x = 0} => a.1.1.2) h
    exact OnePoint.infty_ne_coe (0 : ℂ) hq
  have hsub : e x₁ = e x₂ := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact (e x₁).2.trans (e x₂).2.symm
    · have h1 : (e x₁).1.1.1 = ![1, 0] := (e x₁).2
      have h2 : (e x₂).1.1.1 = ![1, 0] := (e x₂).2
      have hp1 := (e x₁).1.2
      have hp2 := (e x₂).1.2
      rw [blowupPred, h1] at hp1
      rw [blowupPred, h2] at hp2
      cases hq1 : (e x₁).1.1.2 using OnePoint.rec with
      | infty =>
        simp [hq1] at hp1
      | coe t₁ =>
        cases hq2 : (e x₂).1.1.2 using OnePoint.rec with
        | infty =>
          simp [hq2] at hp2
        | coe t₂ =>
          simp [hq1] at hp1
          simp [hq2] at hp2
          simp [hp1.symm, hp2.symm]
  exact hne (e.injective hsub)

end OMA.P_mo_100026

theorem OMA.solution : type_of% @OMA.S_mo_100026.main := by
  refine ⟨2, 2, OMA.P_mo_100026.Blowup, Coordinates 2,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, OMA.P_mo_100026.proj,
    OMA.P_mo_100026.contMDiff_proj, OMA.P_mo_100026.isProperMap_proj,
    OMA.P_mo_100026.surjective_proj, OMA.P_mo_100026.fiber_compact_connected,
    OMA.P_mo_100026.smoothReducedFiberAt_proj, 0, ![1, 0], ?_,
    OMA.P_mo_100026.not_homeomorph_fibers⟩
  intro x hx
  apply OMA.P_mo_100026.surjective_mfderiv_proj_of_ne_zero x
  rw [hx]
  intro h0
  have : (1 : ℂ) = 0 := by simpa using congrFun h0 0
  exact one_ne_zero this
