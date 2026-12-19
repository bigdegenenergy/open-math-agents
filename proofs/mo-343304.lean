import OMAStatements.S_mo_343304

open OMA.S_mo_343304
open TopologicalSpace Filter
open scoped Manifold ContDiff Topology

namespace OMA.P_mo_343304

noncomputable def height (x : ℝ) : ℝ :=
  1 / 2 + (x - 1 / 2) * (Real.smoothTransition (2 - 8 * x) +
    Real.smoothTransition (8 * x - 6))

lemma height_smooth : ContDiff ℝ ∞ height := by
  unfold height
  fun_prop

lemma height_left {x : ℝ} (h : x ≤ 1 / 8) : height x = x := by
  unfold height
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

lemma height_right {x : ℝ} (h : 7 / 8 ≤ x) : height x = x := by
  unfold height
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

lemma height_middle {x : ℝ} (hl : 1 / 4 ≤ x) (hr : x ≤ 3 / 4) :
    height x = 1 / 2 := by
  unfold height
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

lemma height_left_bounds {x : ℝ} (h : x ≤ 1 / 2) : x ≤ height x ∧ height x ≤ 1 / 2 := by
  unfold height
  rw [Real.smoothTransition.zero_of_nonpos (show 8 * x - 6 ≤ 0 by linarith), add_zero]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (Real.smoothTransition.le_one (2 - 8 * x)))]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (Real.smoothTransition.nonneg (2 - 8 * x))]

lemma height_right_bounds {x : ℝ} (h : 1 / 2 ≤ x) : 1 / 2 ≤ height x ∧ height x ≤ x := by
  unfold height
  rw [Real.smoothTransition.zero_of_nonpos (show 2 - 8 * x ≤ 0 by linarith), zero_add]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (Real.smoothTransition.nonneg (8 * x - 6))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (Real.smoothTransition.le_one (8 * x - 6)))]

noncomputable def F : C^∞⟮𝓡∂ 1, Interval; 𝓡∂ 1, Interval⟯ := by
  let f (x : Interval) : Interval := ⟨height x, by
    have hx := x.2
    rcases le_total (x : ℝ) (1 / 2) with h | h
    · obtain ⟨hl, hr⟩ := height_left_bounds h
      exact ⟨hx.1.trans hl, hr.trans (by norm_num)⟩
    · obtain ⟨hl, hr⟩ := height_right_bounds h
      exact ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hl, hr.trans hx.2⟩⟩
  refine ⟨f, contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨?_, ?_⟩⟩
  · exact (height_smooth.continuous.comp continuous_subtype_val).subtype_mk _
  · exact height_smooth.comp_contMDiff contMDiff_subtypeVal_Icc

lemma endpoint_iff (x : Interval) :
    x = ⊥ ∨ x = ⊤ ↔ F x = ⊥ ∨ F x = ⊤ := by
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl (Subtype.ext (height_left (by norm_num)))
    · exact Or.inr (Subtype.ext (height_right (by norm_num)))
  · rintro (h | h)
    · left
      have he : height (x : ℝ) = 0 := congrArg Subtype.val h
      apply Subtype.ext
      change (x : ℝ) = 0
      rcases le_total (x : ℝ) (1 / 2) with hx | hx
      · exact le_antisymm ((height_left_bounds hx).1.trans_eq he) x.2.1
      · linarith [(height_right_bounds hx).1]
    · right
      have he : height (x : ℝ) = 1 := congrArg Subtype.val h
      apply Subtype.ext
      change (x : ℝ) = 1
      rcases le_total (x : ℝ) (1 / 2) with hx | hx
      · linarith [(height_left_bounds hx).2]
      · exact le_antisymm x.2.2 (he.symm.trans_le (height_right_bounds hx).2)

lemma F_bordism : IsBordismHeight F := by
  refine ⟨F.contMDiff.continuous.isProperMap, ?_, ?_⟩
  · intro x
    simpa only [boundary_Icc, Set.mem_insert_iff, Set.mem_singleton_iff] using endpoint_iff x
  · intro x hx
    have he : (fun y : Interval => (F y : ℝ)) =ᶠ[𝓝 x] (Subtype.val : Interval → ℝ) := by
      rcases (endpoint_iff x).mpr hx with rfl | rfl
      · have hn : ∀ᶠ y : Interval in 𝓝 (⊥ : Interval), (y : ℝ) < 1 / 8 :=
          continuous_subtype_val.continuousAt.eventually (gt_mem_nhds (by norm_num))
        filter_upwards [hn] with y hy using height_left hy.le
      · have hn : ∀ᶠ y : Interval in 𝓝 (⊤ : Interval), 7 / 8 < (y : ℝ) :=
          continuous_subtype_val.continuousAt.eventually (lt_mem_nhds (by norm_num))
        filter_upwards [hn] with y hy using height_right hy.le
    rw [he.mfderiv_eq]
    change Function.Surjective
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Interval → ℝ) x)
    intro z
    refine ⟨(show ℝ from z) • 1, ?_⟩
    rw [map_smul, mfderiv_subtypeVal_Icc_one]
    change (show ℝ from z) * (1 : ℝ) = (show ℝ from z)
    exact mul_one _

end OMA.P_mo_343304

open OMA.P_mo_343304

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343304.main) := by
  intro h
  let U : Opens Interval := ⊤
  let V : Opens Interval := ⟨F ⁻¹' (U : Set Interval), U.isOpen.preimage F.contMDiff.continuous⟩
  let R := C^∞⟮𝓡∂ 1, U; 𝓘(ℝ), ℝ⟯
  let S := C^∞⟮𝓡∂ 1, V; 𝓘(ℝ), ℝ⟯
  let p : R →+* S := sectionPullback F U
  have hf : p.Flat := h 1 Interval F F_bordism U
  letI : Algebra R S := p.toAlgebra
  letI : Module.Flat R S := hf
  let c : Interval := ⟨1 / 2, by constructor <;> norm_num⟩
  let a : R := ⟨fun x => ((x : Interval) : ℝ) - 1 / 2,
    (contMDiff_subtypeVal_Icc.comp contMDiff_subtype_val).sub contMDiff_const⟩
  have ha : IsSMulRegular R a := by
    intro f g hfg
    let e (x : Interval) : U := ⟨x, Set.mem_univ x⟩
    have hd := dense_compl_singleton c
    have he : Set.EqOn (fun x => f (e x)) (fun x => g (e x)) ({c}ᶜ : Set Interval) := by
      intro x hx
      have hn : (x : ℝ) - 1 / 2 ≠ 0 := by
        intro hz
        exact hx (Subtype.ext (sub_eq_zero.mp hz))
      have hm := congrArg (fun k : R => k (e x)) hfg
      change ((x : ℝ) - 1 / 2) * f (e x) = ((x : ℝ) - 1 / 2) * g (e x) at hm
      exact mul_left_cancel₀ hn hm
    have hc : Continuous e := continuous_id.subtype_mk _
    have hh := he.closure (f.contMDiff.continuous.comp hc) (g.contMDiff.continuous.comp hc)
    rw [hd.closure_eq] at hh
    exact ContMDiffMap.ext fun x => hh (Set.mem_univ x.val)
  let b : S := ⟨fun x => expNegInvGlue (((x : Interval) : ℝ) - 1 / 4) *
    expNegInvGlue (3 / 4 - ((x : Interval) : ℝ)), by
      apply ContDiff.comp_contMDiff (g := fun x : ℝ =>
        expNegInvGlue (x - 1 / 4) * expNegInvGlue (3 / 4 - x))
      · exact (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
          (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
      · exact contMDiff_subtypeVal_Icc.comp contMDiff_subtype_val⟩
  have hab : (p a) * b = 0 := by
    apply ContMDiffMap.ext
    intro x
    change (height (x.val : ℝ) - 1 / 2) *
      (expNegInvGlue ((x.val : ℝ) - 1 / 4) * expNegInvGlue (3 / 4 - (x.val : ℝ))) = 0
    by_cases hl : 1 / 4 ≤ (x.val : ℝ)
    · by_cases hr : (x.val : ℝ) ≤ 3 / 4
      · rw [height_middle hl hr, sub_self, zero_mul]
      · rw [expNegInvGlue.zero_of_nonpos (show 3 / 4 - (x.val : ℝ) ≤ 0 by linarith),
          mul_zero, mul_zero]
    · rw [expNegInvGlue.zero_of_nonpos (show (x.val : ℝ) - 1 / 4 ≤ 0 by linarith),
        zero_mul, mul_zero]
  have hreg : IsSMulRegular S (p a) := ha.of_flat
  have hz : b = 0 := hreg (hab.trans (mul_zero (p a)).symm)
  let x : V := ⟨c, Set.mem_univ _⟩
  have hz' := congrArg (fun k : S => k x) hz
  change expNegInvGlue (1 / 2 - 1 / 4) * expNegInvGlue (3 / 4 - 1 / 2) = 0 at hz'
  exact (mul_pos (expNegInvGlue.pos_of_pos (by norm_num))
    (expNegInvGlue.pos_of_pos (by norm_num))).ne' hz'
