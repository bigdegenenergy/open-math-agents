import OMAStatements.S_arxiv_1908_10766

-- Credit: @bigdegenenergy

open Set MeasureTheory

namespace OMA.S_arxiv_1908_10766

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def radialDeriv (x : Plane) (a b : ℝ) : Plane →L[ℝ] Plane :=
  a • ContinuousLinearMap.id ℝ Plane + (b • innerSL ℝ x).smulRight x

-- The two-dimensional determinant of a scalar map plus a radial rank-one map.
private theorem det_radialDeriv (x : Plane) (a b : ℝ) :
    (radialDeriv x a b).det = a ^ 2 + a * b * ‖x‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let M := LinearMap.toMatrix e.toBasis e.toBasis (radialDeriv x a b).toLinearMap
  have hM (i j : Fin 2) : M i j = a * (if i = j then 1 else 0) + b * x j * x i := by
    have he (v : Plane) (i : Fin 2) : e.toBasis.repr v i = v i := rfl
    have hb (i j : Fin 2) : e j i = (if i = j then 1 else 0) := by
      change (EuclideanSpace.basisFun (Fin 2) ℝ j) i = _
      rw [EuclideanSpace.basisFun_apply]
      by_cases h : i = j
      · subst i; simp
      · simp [EuclideanSpace.single, h]
    have hi : innerSL ℝ x (e j) = x j := by
      rw [innerSL_apply_apply, real_inner_comm, ← OrthonormalBasis.repr_apply_apply]
      rfl
    dsimp only [M]
    rw [LinearMap.toMatrix_apply]
    change e.toBasis.repr (radialDeriv x a b (e j)) i = _
    rw [he]
    simp only [radialDeriv, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, hi, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb]
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  change LinearMap.det (radialDeriv x a b).toLinearMap = _
  rw [← LinearMap.det_toMatrix e.toBasis, show
    LinearMap.toMatrix e.toBasis e.toBasis (radialDeriv x a b).toLinearMap = M from rfl,
    Matrix.det_fin_two, hM, hM, hM, hM, hnorm]
  norm_num
  ring

private theorem deriv_area (ε : ℝ) (x : Plane) (hr : 0 < ‖x‖) (hs : ε < ‖x‖ ^ 2) :
    ∃ D : Plane →L[ℝ] Plane, HasFDerivAt (Φ ε) D x ∧ D.det = 1 := by
  let r : ℝ := ‖x‖
  let s : ℝ := Real.sqrt (r ^ 2 - ε)
  let a : ℝ := s / r
  let c : ℝ := (r / s * r - s) / r ^ 2
  have hr' : r ≠ 0 := ne_of_gt hr
  have hs' : s ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hs)).ne'
  have hn : HasFDerivAt (fun y : Plane => ‖y‖) ((1 / r) • innerSL ℝ x) x := by
    have h := (hasFDerivAt_id x).norm_sq.sqrt (pow_ne_zero 2 hr')
    simp only [id_eq, Real.sqrt_sq (norm_nonneg _), ContinuousLinearMap.comp_id] at h
    apply h.congr_fderiv
    rw [← ofNat_smul_eq_nsmul (R := ℝ), smul_smul,
      show (1 / (2 * r) : ℝ) * 2 = 1 / r by field_simp]
  have hg : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 - ε) / t) c r := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have h := ((hp.sub_const ε).sqrt (show r ^ 2 - ε ≠ 0 from (sub_pos.2 hs).ne')).div
      (hasDerivAt_id r) hr'
    apply h.congr_deriv
    change ((2 * r / (2 * s)) * r - s * 1) / r ^ 2 = c
    have hcancel : 2 * r / (2 * s) = r / s := by field_simp
    rw [hcancel, mul_one]
  have ha : HasFDerivAt (fun y : Plane => Real.sqrt (‖y‖ ^ 2 - ε) / ‖y‖)
      ((c / r) • innerSL ℝ x) x := by
    have h := hg.comp_hasFDerivAt x hn
    rw [smul_smul, ← div_eq_mul_one_div] at h
    exact h
  refine ⟨radialDeriv x a (c / r), ha.smul (hasFDerivAt_id x), ?_⟩
  rw [det_radialDeriv]
  change a ^ 2 + a * (c / r) * r ^ 2 = 1
  dsimp [a, c]
  field_simp
  <;> ring

private theorem norm_Φ (ε : ℝ) (x : Plane) (hx : 0 < ‖x‖) :
    ‖Φ ε x‖ = Real.sqrt (‖x‖ ^ 2 - ε) := by
  rw [Φ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hx.le),
    div_mul_cancel₀ _ hx.ne']

private theorem injOn_Φ (ε : ℝ) (U : Set Plane)
    (h : ∀ x ∈ U, 0 < ‖x‖ ∧ ε < ‖x‖ ^ 2) : InjOn (Φ ε) U := by
  intro x hx y hy heq
  have hn := congrArg norm heq
  rw [norm_Φ ε x (h x hx).1, norm_Φ ε y (h y hy).1] at hn
  have hq := congrArg (fun t : ℝ => t ^ 2) hn
  change Real.sqrt (‖x‖ ^ 2 - ε) ^ 2 = Real.sqrt (‖y‖ ^ 2 - ε) ^ 2 at hq
  rw [Real.sq_sqrt (sub_nonneg.2 (h x hx).2.le),
    Real.sq_sqrt (sub_nonneg.2 (h y hy).2.le)] at hq
  have hr : ‖x‖ = ‖y‖ := by nlinarith [(h x hx).1, (h y hy).1]
  have ha : Real.sqrt (‖x‖ ^ 2 - ε) / ‖x‖ ≠ 0 :=
    (div_pos (Real.sqrt_pos.2 (sub_pos.2 (h x hx).2)) (h x hx).1).ne'
  unfold Φ at heq
  rw [← hr] at heq
  have heq' := congrArg (fun z : Plane => (Real.sqrt (‖x‖ ^ 2 - ε) / ‖x‖)⁻¹ • z) heq
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using heq'

end OMA.S_arxiv_1908_10766

open OMA.S_arxiv_1908_10766 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1908_10766.main := by
  intro ε U hε hU hd
  have hp : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hc := hd.closure_right hU
  rw [closure_ball _ hp.ne'] at hc
  have h (x : Plane) (hx : x ∈ U) : 0 < ‖x‖ ∧ ε < ‖x‖ ^ 2 := by
    have hh := Set.disjoint_left.1 hc hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hh
    exact ⟨hp.trans hh, by nlinarith [Real.sq_sqrt hε.le]⟩
  classical
  have hD (x : Plane) (hx : x ∈ U) := deriv_area ε x (h x hx).1 (h x hx).2
  let D (x : Plane) : Plane →L[ℝ] Plane := if hx : x ∈ U then (hD x hx).choose else 0
  have hD' (x : Plane) (hx : x ∈ U) : HasFDerivAt (Φ ε) (D x) x ∧ (D x).det = 1 := by
    simpa only [D, dif_pos hx] using (hD x hx).choose_spec
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hU.measurableSet
    (fun x hx => (hD' x hx).1.hasFDerivWithinAt) (injOn_Φ ε U h)]
  calc
    (∫⁻ x in U, ENNReal.ofReal |(D x).det|) = ∫⁻ _ in U, (1 : ENNReal) := by
      refine setLIntegral_congr_fun hU.measurableSet (fun x hx => ?_)
      simp [(hD' x hx).2]
    _ = volume U := by simp
