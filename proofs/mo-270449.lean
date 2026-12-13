import OMAStatements.S_mo_270449

open OMA.S_mo_270449

namespace OMA.P_mo_270449

theorem area_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (hx : inner ℝ x x ≤ 1) (hy : inner ℝ y y ≤ 1) :
    0 ≤ areaSq x y ∧ areaSq x y ≤ 1 := by
  unfold areaSq
  constructor
  · rw [sub_nonneg, pow_two]
    exact real_inner_mul_inner_self_le x y
  · have hprod : inner ℝ x x * inner ℝ y y ≤ 1 := by
      calc
        _ ≤ 1 * 1 := mul_le_mul hx hy real_inner_self_nonneg (by norm_num)
        _ = 1 := one_mul 1
    exact (sub_le_self _ (sq_nonneg _)).trans hprod

theorem area_mul_curv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E → E → ℝ) (x y : E) (h : areaSq x y ≠ 0) :
    areaSq x y * secCurv R x y = R x y :=
  mul_div_cancel₀ _ h

end OMA.P_mo_270449

open OMA.P_mo_270449

theorem OMA.solution : type_of% @OMA.S_mo_270449.main := by
  intro TP TF V _ _ _ _ _ _ RP RF X Y v hxx hyy hxy
  have hprod : prodAreaSq X Y = 1 := by
    simp [prodAreaSq, hxx, hyy, hxy]
  have hcurv : assocSecCurv RP RF X Y v =
      RP X.1 Y.1 + RF X.2 Y.2 + (3 / 4 : ℝ) * ‖v‖ ^ 2 := by
    simp [assocSecCurv, hprod]
  have hcorr : 0 ≤ (3 / 4 : ℝ) * ‖v‖ ^ 2 := by positivity
  have hpx : inner ℝ X.1 X.1 ≤ 1 := by
    unfold prodInner at hxx
    linarith [real_inner_self_nonneg (x := X.2)]
  have hpy : inner ℝ Y.1 Y.1 ≤ 1 := by
    unfold prodInner at hyy
    linarith [real_inner_self_nonneg (x := Y.2)]
  have hfx : inner ℝ X.2 X.2 ≤ 1 := by
    unfold prodInner at hxx
    linarith [real_inner_self_nonneg (x := X.1)]
  have hfy : inner ℝ Y.2 Y.2 ≤ 1 := by
    unfold prodInner at hyy
    linarith [real_inner_self_nonneg (x := Y.1)]
  obtain ⟨hp0, hp1⟩ := area_bounds X.1 Y.1 hpx hpy
  obtain ⟨hf0, hf1⟩ := area_bounds X.2 Y.2 hfx hfy
  refine ⟨⟨hp0, hp1, hf0, hf1⟩, ?_, ?_, ?_⟩
  · intro hp hf
    rw [hcurv, area_mul_curv RP _ _ hp, area_mul_curv RF _ _ hf]
  · intro hf hp
    rw [hcurv, hf, add_zero, area_mul_curv RP _ _ hp]
    exact ⟨rfl, le_add_of_nonneg_right hcorr⟩
  · intro hx hy hf
    have hp : areaSq X.1 Y.1 = 1 := by
      simpa [prodAreaSq, prodInner, hx, hy, areaSq] using hprod
    have hrf : RF X.2 Y.2 = 0 := by rw [hx, hy, hf]
    have hrp : secCurv RP X.1 Y.1 = RP X.1 Y.1 := by
      simp [secCurv, hp]
    rw [hcurv, hrf, add_zero, hrp]
    refine ⟨hp, rfl, le_add_of_nonneg_right hcorr, ?_⟩
    constructor
    · rintro h rfl
      simp at h
    · intro hv
      have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hpos : 0 < (3 / 4 : ℝ) * ‖v‖ ^ 2 := by positivity
      linarith
