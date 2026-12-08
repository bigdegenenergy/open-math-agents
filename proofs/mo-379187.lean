import OMAStatements.S_mo_379187

open OMA.S_mo_379187
open Set MeasureTheory Filter
open scoped ContDiff

namespace OMA.P_mo_379187

lemma jump_impossible {E : Type*} [NormedAddCommGroup E] {c : E}
    (hc : c ≠ 0) (f : ℝ → E) (hf : ContinuousOn f (Ioo 0 2))
    (he : f =ᵐ[volume.restrict (Ioo 0 2)] (Ioi (1 : ℝ)).indicator (fun _ => c)) :
    False := by
  have hleft : Ioc (0 : ℝ) 1 ⊆ Ioo 0 2 := by intro t ht; exact ⟨ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩
  have hright : Ioo (1 : ℝ) 2 ⊆ Ioo 0 2 := by intro t ht; exact ⟨lt_trans (by norm_num) ht.1, ht.2⟩
  have hl : f =ᵐ[volume.restrict (Ioc 0 1)] (fun _ => (0 : E)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hleft he,
      ae_restrict_mem measurableSet_Ioc] with t ht hm
    rw [ht, indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from not_lt.mpr hm.2)]
  have hr : f =ᵐ[volume.restrict (Ioo 1 2)] (fun _ => c) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hright he,
      ae_restrict_mem measurableSet_Ioo] with t ht hm
    rw [ht, indicator_of_mem (show t ∈ Ioi (1 : ℝ) from hm.1)]
  have el := Measure.eqOn_Ioc_of_ae_eq volume hl (hf.mono hleft) continuousOn_const
  have er := Measure.eqOn_Ioo_of_ae_eq volume hr (hf.mono hright) continuousOn_const
  have hrc : Ico (1 : ℝ) 2 ⊆ Ioo 0 2 := by
    intro t ht; exact ⟨lt_of_lt_of_le (by norm_num) ht.1, ht.2⟩
  have er' : EqOn f (fun _ => c) (Ico 1 2) :=
    er.of_subset_closure (hf.mono hrc) continuousOn_const
      (by intro t ht; exact ⟨ht.1.le, ht.2⟩)
      (by rw [closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)]; intro t ht; exact ⟨ht.1, ht.2.le⟩)
  exact hc ((er' (by norm_num : (1 : ℝ) ∈ Ico 1 2)).symm.trans
    (el (by norm_num : (1 : ℝ) ∈ Ioc 0 1)))

end OMA.P_mo_379187

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379187.main) := by
  classical
  intro H
  let Ω : Set (Point 1) := Metric.ball 0 1
  have hfront : frontier Ω = Metric.sphere 0 1 := frontier_ball 0 (by norm_num)
  have hnorm : ∀ x ∈ frontier Ω, ‖x‖ = 1 := by
    intro x hx
    simpa [hfront, Metric.mem_sphere, dist_zero_right] using hx
  have h : SmoothBoundary Ω := by
    refine ⟨fun x => ‖x‖ ^ 2 - 1, (contDiff_norm_sq ℝ).sub contDiff_const, ?_, ?_⟩
    · ext x
      change ‖x - 0‖ < 1 ↔ ‖x‖ ^ 2 - 1 < 0
      rw [sub_zero]
      constructor <;> intro hx <;> nlinarith [norm_nonneg x]
    · intro x hx hzero
      have hh := congrArg (fun L : Point 1 →L[ℝ] ℝ => L x)
        (toDual_gradient (𝕜 := ℝ) (f := fun y : Point 1 => ‖y‖ ^ 2 - 1) (x := x))
      rw [hzero, map_zero, fderiv_sub_const, fderiv_norm_sq_apply] at hh
      simp [real_inner_self_eq_norm_sq, hnorm x hx] at hh
  let a : Point 1 := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
  have ha : a ∈ frontier Ω := by
    rw [hfront, Metric.mem_sphere, dist_zero_right]
    have hs : ‖a‖ ^ 2 = 1 := by simp [EuclideanSpace.real_norm_sq_eq, a]
    nlinarith [norm_nonneg a]
  have hsub : frontier Ω ⊆ {a, -a} := by
    intro x hx
    have hs := EuclideanSpace.real_norm_sq_eq x
    rw [hnorm x hx] at hs
    simp only [Fin.sum_univ_one, one_pow] at hs
    have he : x 0 = 1 ∨ x 0 = -1 := by
      by_cases hh : x 0 = 1
      · exact Or.inl hh
      · right
        have hmul : (x 0 - 1) * (x 0 + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp hmul with h1 | h2
        · exact False.elim (hh (by linarith))
        · linarith
    rcases he with he | he
    · apply mem_insert_iff.mpr
      left
      apply PiLp.ext
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simpa [a] using he
    · apply mem_insert_iff.mpr
      right
      apply mem_singleton_iff.mpr
      apply PiLp.ext
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simpa [a] using he
  have hμ : surfaceMeasure Ω univ = Measure.hausdorffMeasure 0 (frontier Ω) := by
    simp [surfaceMeasure]
  have hpos : 1 ≤ surfaceMeasure Ω univ := by
    rw [hμ]
    exact Measure.one_le_hausdorffMeasure_zero_of_nonempty ⟨a, ha⟩
  haveI : IsFiniteMeasure (surfaceMeasure Ω) := by
    constructor
    rw [hμ]
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    have hh := measure_union_le (μ := (Measure.hausdorffMeasure 0 : Measure (Point 1)))
      ({a} : Set (Point 1)) {-a}
    simp only [Measure.hausdorffMeasure_zero_singleton] at hh
    exact lt_of_le_of_lt hh (by norm_num)
  let c : Lp ℝ 2 (surfaceMeasure Ω) := Lp.const 2 (surfaceMeasure Ω) 1
  have hc : c ≠ 0 := by
    intro he
    have hh := Lp.coeFn_const (p := (2 : ENNReal)) (μ := surfaceMeasure Ω) (c := (1 : ℝ))
    change (fun x => c x) =ᵐ[surfaceMeasure Ω] (fun _ => 1) at hh
    rw [he] at hh
    have hn : ∀ᵐ x ∂(surfaceMeasure Ω), (0 : ℝ) = 1 :=
      (Lp.coeFn_zero ℝ 2 (surfaceMeasure Ω)).symm.trans hh
    simp [ae_iff] at hn
    simpa [hn] using hpos
  let ν := outwardNormal Ω h
  have hb : (c, 0) ∈ boundaryHOneSubmodule Ω ν := by
    apply Submodule.le_topologicalClosure _ (Submodule.subset_span _)
    refine ⟨fun _ => 1, contDiff_const, Lp.coeFn_const 2 (surfaceMeasure Ω) 1, ?_⟩
    filter_upwards [Lp.coeFn_zero (Point 1) 2 (surfaceMeasure Ω)] with x hx
    simpa [gradient_fun_const] using hx
  let b : BoundaryHOne Ω ν := ⟨(c, 0), hb⟩
  let g : ℝ → BoundaryHOne Ω ν := (Ioi (1 : ℝ)).indicator (fun _ => b)
  have hg : MemLp g ⊤ (timeMeasure 2) := (memLp_top_const b).indicator measurableSet_Ioi
  obtain ⟨u, hu, _, _⟩ := H 1 (by norm_num) 2 (by norm_num) Ω
    Metric.isOpen_ball (Metric.isConnected_ball (by norm_num)) Metric.isBounded_ball h g hg
  let f : ℝ → Lp ℝ 2 (surfaceMeasure Ω) := fun t => (u t).val.2.2
  have hf : ContinuousOn f (Ioo 0 2) :=
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).comp_continuousOn hu.1
  apply OMA.P_mo_379187.jump_impossible hc f hf
  filter_upwards [hu.2.2.2.2.1] with t ht
  change f t = (g t).val.1 at ht
  rw [ht]
  by_cases hm : t ∈ Ioi (1 : ℝ) <;> simp [g, hm, b]
