import OMAStatements.S_mo_488320

open OMA.S_mo_488320
open MeasureTheory Set Filter

namespace OMA.P_mo_488320

def bump (y : ℝ) : ℝ := max 0 (1 - |y|)

lemma bump_cont : Continuous bump := by
  unfold bump
  fun_prop

lemma bump_nonneg (y : ℝ) : 0 ≤ bump y := le_max_left _ _

lemma bump_le (y : ℝ) : bump y ≤ 1 := by
  unfold bump
  exact max_le (by norm_num) (by linarith [abs_nonneg y])

noncomputable def op (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (∫ t in Icc (0 : ℝ) 1, f t) * bump y

lemma local_integrable (f : ℝ → ℝ) (hf : LocalP 1 f) :
    Integrable f (volume.restrict (Icc (0 : ℝ) 1)) := by
  have h := hf 0 1
  simpa [memLp_one_iff_integrable] using h

lemma op_local : LocalOperator 1 op := by
  refine ⟨?_, ?_, ?_, ?_, 0, 1, 1, by norm_num, ?_⟩
  · intro f g hf hg
    funext y
    change (∫ t in Icc (0 : ℝ) 1, f t + g t) * bump y =
      (∫ t in Icc (0 : ℝ) 1, f t) * bump y +
      (∫ t in Icc (0 : ℝ) 1, g t) * bump y
    rw [integral_add (local_integrable f hf) (local_integrable g hg), add_mul]
  · intro c f hf
    funext y
    change (∫ t in Icc (0 : ℝ) 1, c * f t) * bump y =
      c * ((∫ t in Icc (0 : ℝ) 1, f t) * bump y)
    rw [integral_const_mul, mul_assoc]
  · intro f g hf hg h
    unfold op
    rw [integral_congr_ae (ae_restrict_of_ae h)]
  · intro f hf
    constructor
    · unfold op
      exact continuous_const.mul bump_cont
    · apply tendsto_const_nhds.congr'
      filter_upwards [isCompact_Icc.compl_mem_cocompact (s := Icc (-1 : ℝ) 1)] with y hy
      have h : 1 ≤ |y| := by
        by_contra! hh
        exact hy ⟨(abs_lt.mp hh).1.le, (abs_lt.mp hh).2.le⟩
      simp [op, bump, max_eq_left (by linarith : 1 - |y| ≤ 0)]
  · intro f hf y
    simp only [op, abs_mul, abs_of_nonneg (bump_nonneg y), ENNReal.ofReal_one, one_mul]
    calc
      |∫ t in Icc (0 : ℝ) 1, f t| * bump y ≤ |∫ t in Icc (0 : ℝ) 1, f t| :=
        mul_le_of_le_one_right (abs_nonneg _) (bump_le y)
      _ ≤ ∫ t in Icc (0 : ℝ) 1, |f t| := abs_integral_le_integral_abs
      _ = (eLpNorm f 1 (volume.restrict (Icc (0 : ℝ) 1))).toReal := by
        rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm
          (local_integrable f hf).aestronglyMeasurable]
        simp [Real.norm_eq_abs]

lemma plane_const : PlaneP 1 (fun _ _ => 1) := by
  intro a b c d
  haveI : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Icc])
  haveI : IsFiniteMeasure (volume.restrict (Icc c d)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Icc])
  exact memLp_const 1

lemma const_out (x y : ℝ) : tensor op (fun _ _ => 1) x y = bump y := by
  have h : (∫ t in Icc (0 : ℝ) 1, (1 : ℝ)) = 1 := by
    rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Icc]
    norm_num
  simp [tensor, op, h]

end OMA.P_mo_488320

open OMA.P_mo_488320

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488320.main) := by
  intro h
  obtain ⟨K, hK, h⟩ := h 1 (by norm_num) op op_local
  have hosc : squareOsc (fun _ _ => 1) 0 := by
    intro a b l hl
    exact ⟨1, by simp⟩
  obtain ⟨_, hout⟩ := h (fun _ _ => 1) 0 plane_const (by norm_num) hosc
  obtain ⟨c, hc⟩ := hout 0 0 1 (by norm_num)
  have hlt : ∃ y ∈ Icc (0 : ℝ) 1, (0 : ℝ) < |bump y - c| := by
    by_cases h : c = 1
    · refine ⟨1, by simp, ?_⟩
      norm_num [bump, h]
    · refine ⟨0, by simp, ?_⟩
      simpa [bump, abs_pos, sub_ne_zero] using Ne.symm h
  have hp : 0 < ∫ y in (0 : ℝ)..1, |bump y - c| := by
    have hh := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (a := (0 : ℝ)) (b := 1) (f := fun _ => (0 : ℝ)) (g := fun y => |bump y - c|)
      (by norm_num) continuous_const.continuousOn
      ((bump_cont.sub continuous_const).abs.continuousOn)
      (fun y hy => abs_nonneg _) hlt
    simpa using hh
  simp only [const_out, zero_add, intervalIntegral.integral_const, sub_zero, one_smul,
    mul_zero, zero_mul] at hc
  linarith
