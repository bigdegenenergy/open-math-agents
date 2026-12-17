import OMAStatements.S_mo_74267

namespace OMA.P_mo_74267

open OMA.S_mo_74267
open MeasureTheory

private noncomputable def root (z : ℂ) : ℂ :=
  (1 - z) ^ ((2 : ℂ)⁻¹) / 2

private lemma root_squared (z : ℂ) :
    (2 * root z) * (2 * root z) = 1 - z := by
  have h : 2 * root z = (1 - z) ^ ((2 : ℂ)⁻¹) := by
    unfold root
    ring
  rw [h, ← pow_two, Complex.cpow_ofNat_inv_pow]

private lemma root_solves : SolvesBeltrami (fun _ => 0) root := by
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa [disk, Metric.mem_ball, dist_zero_right] using hz
  have hs : 1 - z ∈ Complex.slitPlane := by
    simpa [sub_eq_add_neg] using
      Complex.mem_slitPlane_of_norm_lt_one (z := -z) (by simpa using hz')
  have hd : DifferentiableAt ℂ root z := by
    unfold root
    exact ((differentiableAt_id.const_sub (1 : ℂ)).cpow_const hs).div_const _
  refine ⟨hd.restrictScalars ℝ, ?_⟩
  rw [hd.fderiv_restrictScalars ℝ]
  simp only [zero_mul]
  change (fderiv ℂ root z) 1 + Complex.I * (fderiv ℂ root z) Complex.I = 0
  have hi : fderiv ℂ root z Complex.I = Complex.I * fderiv ℂ root z 1 := by
    simpa only [smul_eq_mul, mul_one] using
      (fderiv ℂ root z).map_smul Complex.I (1 : ℂ)
  rw [hi, ← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel]

private lemma zero_sobolev : Sobolev 3 (fun _ => 0) := by
  refine ⟨MemLp.zero', fun _ => 0, fun _ => 0, MemLp.zero', MemLp.zero', ?_, ?_⟩ <;>
    intro φ _ _ _ <;>
    simp

private lemma no_extension :
    ¬ ∃ F : ℂ → ℂ, Set.EqOn F root disk ∧ ContDiffOn ℝ 1 F closedDisk := by
  rintro ⟨F, hF, hreg⟩
  let G : ℂ → ℂ := fun z => 2 * F z
  have hG : ContDiffOn ℝ 1 G closedDisk := contDiffOn_const.mul hreg
  have hsq : Set.EqOn (fun z => G z * G z) (fun z : ℂ => 1 - z) disk := by
    intro z hz
    simpa only [G, hF hz] using root_squared z
  have hclosure : closure disk = closedDisk := closure_ball (0 : ℂ) one_ne_zero
  have hsq' : Set.EqOn (fun z => G z * G z) (fun z : ℂ => 1 - z) closedDisk :=
    hsq.of_subset_closure (hG.continuousOn.mul hG.continuousOn)
      (by fun_prop) Metric.ball_subset_closedBall hclosure.ge
  have h1 : (1 : ℂ) ∈ closedDisk := by simp [closedDisk]
  have hzero : G 1 = 0 := eq_zero_of_mul_self_eq_zero (by simpa using hsq' h1)
  have hdG := ((hG 1 h1).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have hdSq : HasFDerivWithinAt (fun z => G z * G z) (0 : ℂ →L[ℝ] ℂ) closedDisk 1 := by
    have hm := hdG.mul hdG
    simp only [hzero, zero_smul, add_zero] at hm
    exact hm
  have hd0 : HasFDerivWithinAt (fun z : ℂ => 1 - z) (0 : ℂ →L[ℝ] ℂ) closedDisk 1 :=
    hdSq.congr' hsq'.symm h1
  have hd1 := ((hasFDerivAt_id (𝕜 := ℝ) (1 : ℂ)).const_sub (1 : ℂ)).hasFDerivWithinAt
    (s := closedDisk)
  have hu : UniqueDiffOn ℝ closedDisk :=
    uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1)
      ((Metric.nonempty_ball.mpr zero_lt_one).mono Metric.ball_subset_interior_closedBall)
  have he := hu.eq h1 hd0 hd1
  have he1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) he
  simp at he1

end OMA.P_mo_74267

open OMA.S_mo_74267 OMA.P_mo_74267 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_74267.main) := by
  intro h
  have hμ : Set.MapsTo (fun _ : ℂ => (0 : ℂ)) disk disk := by
    intro z hz
    simp [disk]
  exact no_extension
    (h 3 (by norm_num) (fun _ => 0) hμ zero_sobolev analyticOnNhd_const root root_solves).2
