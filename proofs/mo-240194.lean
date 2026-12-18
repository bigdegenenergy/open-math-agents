import OMAStatements.S_mo_240194

open Set OMA.S_mo_240194
open scoped ContDiff

namespace OMA.P_mo_240194

noncomputable def intervalGauge (x : ℝ) : ℂ :=
  Complex.exp ((↑(Real.smoothTransition (2 * x - 1 / 2) * Real.pi) : ℂ) * Complex.I)

lemma intervalGauge_smooth : ContDiff ℝ ∞ intervalGauge := by
  have harg : ContDiff ℝ ∞ (fun x : ℝ => 2 * x - 1 / 2) := by fun_prop
  have hphase : ContDiff ℝ ∞
      (fun x : ℝ => Real.smoothTransition (2 * x - 1 / 2) * Real.pi) :=
    (Real.smoothTransition.contDiff.comp harg).mul contDiff_const
  unfold intervalGauge
  exact ((Complex.ofRealCLM.contDiff.comp hphase).mul contDiff_const).cexp

lemma intervalGauge_left {x : ℝ} (hx : x ≤ 1 / 4) : intervalGauge x = 1 := by
  unfold intervalGauge
  rw [Real.smoothTransition.zero_of_nonpos (show 2 * x - 1 / 2 ≤ 0 by linarith)]
  simp

lemma intervalGauge_right {x : ℝ} (hx : 3 / 4 ≤ x) : intervalGauge x = -1 := by
  unfold intervalGauge
  rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * x - 1 / 2 by linarith), one_mul,
    Complex.exp_pi_mul_I]

lemma cauchyData_eq_diagonal (v : ℂ × ℂ) : v ∈ cauchyData ↔ v.2 = v.1 := by
  constructor
  · rintro ⟨f, hf, hD, rfl⟩
    have hd := hf.differentiable (by simp)
    refine constant_of_has_deriv_right_zero (a := 0) (b := 1)
      hf.continuous.continuousOn ?_ 1 (by simp)
    intro x hx
    have hz : deriv f x = 0 :=
      (mul_eq_zero.mp (hD x (mem_Icc_of_Ico hx))).resolve_left Complex.I_ne_zero
    simpa only [hz] using (hd x).hasDerivAt.hasDerivWithinAt (s := Ici x)
  · intro hv
    refine ⟨fun _ => v.1, contDiff_const, ?_, Prod.ext rfl hv.symm⟩
    simp [intervalDirac]

lemma calderon_projection (v : ℂ × ℂ) : graphProjection 1 v = v ↔ v ∈ cauchyData := by
  rw [cauchyData_eq_diagonal]
  constructor
  · intro hv
    have h := congrArg Prod.fst hv
    change ((v.1 + (star (1 : ℂ)) * v.2) / 2) = v.1 at h
    simp only [star_one, one_mul] at h
    linear_combination 2 * h
  · intro hv
    apply Prod.ext <;> simp [graphProjection, hv]

lemma index_value : tripleIndex 1 (-1) 1 = 1 := by
  simp only [tripleIndex, star_neg, star_one, one_mul, mul_one, Complex.arg_one,
    Complex.arg_neg_one, sub_zero]
  field_simp [Real.pi_ne_zero]
  norm_num

end OMA.P_mo_240194

open OMA.P_mo_240194

theorem OMA.solution : type_of% @OMA.S_mo_240194.main := by
  have h0 : intervalGauge 0 = 1 := intervalGauge_left (by norm_num)
  have h1 : intervalGauge 1 = -1 := intervalGauge_right (by norm_num)
  refine ⟨intervalGauge, -1, 1, 1, intervalGauge_smooth, ?_, ?_, by simp, by simp, by simp,
    calderon_projection, ?_, by rw [index_value]; exact one_ne_zero⟩
  · intro x
    exact Complex.norm_exp_ofReal_mul_I _
  · refine ⟨1 / 4, by norm_num, by norm_num, ?_, ?_⟩
    · intro x hx
      rw [h0, intervalGauge_left hx.2]
    · intro x hx
      rw [h1, intervalGauge_right (by linarith [hx.1])]
  · intro v
    apply Prod.ext <;> simp [graphProjection, boundaryAction, h0, h1]
    ring
