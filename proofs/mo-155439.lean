import OMAStatements.S_mo_155439

namespace OMA.P_mo_155439

noncomputable section

open OMA.S_mo_155439
open Polynomial WeierstrassCurve

local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ


local instance (W : Affine ℚ) : CharZero (CurveField W) :=
  Algebra.charZero_of_charZero ℚ (CurveField W)

private lemma evalEquation {K : Type} [Field K] [Algebra ℚ K]
    (W : Affine ℚ) (i : RatFunc ℚ →+* K) (y : K) :
    (equation W).eval₂ i y =
      y^2 + (algebraMap ℚ K W.a₁ * i RatFunc.X + algebraMap ℚ K W.a₃) * y -
        (i RatFunc.X ^ 3 + algebraMap ℚ K W.a₂ * i RatFunc.X ^ 2 +
          algebraMap ℚ K W.a₄ * i RatFunc.X + algebraMap ℚ K W.a₆) := by
  simp only [equation, Affine.polynomial, eval₂_map, eval₂_sub, eval₂_add, eval₂_mul,
    eval₂_pow, eval₂_X, eval₂_C, RingHom.comp_apply, map_add, map_mul, map_pow,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
    RingHom.map_rat_algebraMap]

private lemma model_relation :
    yCoord model ^ 2 - yCoord model =
      xCoord model ^ 3 - xCoord model ^ 2 - 10 * xCoord model - 20 := by
  let i := algebraMap (RatFunc ℚ) (CurveField model)
  have h : (equation model).eval₂ i (yCoord model) = 0 :=
    AdjoinRoot.eval₂_root (equation model)
  have hx : i RatFunc.X = xCoord model := rfl
  rw [evalEquation, hx] at h
  norm_num [model] at h
  linear_combination h

private lemma baseX_ne (q : ℚ) : (RatFunc.X : RatFunc ℚ) ≠ algebraMap ℚ _ q :=
  fun h => RatFunc.transcendental_X (h ▸ isAlgebraic_algebraMap (A := RatFunc ℚ) q)

private lemma modelX_ne (q : ℚ) : xCoord model ≠ algebraMap ℚ _ q := by
  rw [xCoord, IsScalarTower.algebraMap_apply ℚ (RatFunc ℚ) (CurveField model)]
  exact fun h => baseX_ne q ((algebraMap (RatFunc ℚ) (CurveField model)).injective h)

private lemma mapX_transcendental_base : Transcendental ℚ (mapX (RatFunc.X : RatFunc ℚ)) := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨c, hc⟩
  let t : RatFunc ℚ := RatFunc.X
  have h5 : t - 5 ≠ 0 := sub_ne_zero.mpr (by simpa [t] using baseX_ne 5)
  have h16 : t - 16 ≠ 0 := sub_ne_zero.mpr (by simpa [t] using baseX_ne 16)
  have hclear :
      RatFunc.C c * (t-5)^2 * (t-16)^2 =
        t * (t-5)^2 * (t-16)^2 + 110*(t-5)*(t-16)^2 + 121*(t-16)^2 +
          1452*(t-16)*(t-5)^2 + 14641*(t-5)^2 := by
    rw [← hc]
    unfold mapX
    change (t + 110/(t-5) + 121/(t-5)^2 + 1452/(t-16) + 14641/(t-16)^2) *
        (t-5)^2 * (t-16)^2 = _
    field_simp [h5, h16]
  have hp :
      C c * (X-5)^2 * (X-16)^2 =
        X * (X-5)^2 * (X-16)^2 + 110*(X-5)*(X-16)^2 + 121*(X-16)^2 +
          1452*(X-16)*(X-5)^2 + 14641*(X-5)^2 := by
    apply RatFunc.algebraMap_injective ℚ
    simpa only [map_add, map_mul, map_sub, map_pow, map_ofNat, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, t] using hclear
  have he := congrArg (fun p : Polynomial ℚ => p.eval 5) hp
  norm_num [eval_add, eval_mul, eval_sub, eval_pow] at he

private lemma mapX_transcendental : Transcendental ℚ (mapX (xCoord model)) := by
  have hm : algebraMap (RatFunc ℚ) (CurveField model) (mapX RatFunc.X) =
      mapX (xCoord model) := by
    simp only [mapX, xCoord, map_add, map_div₀, map_sub, map_pow, map_ofNat]
  rw [← hm, transcendental_algebraMap_iff
    (algebraMap (RatFunc ℚ) (CurveField model)).injective]
  exact mapX_transcendental_base

private lemma linearY_ne_zero (a b : RatFunc ℚ) (hb : b ≠ 0) :
    algebraMap (RatFunc ℚ) (CurveField model) a +
      algebraMap (RatFunc ℚ) (CurveField model) b * yCoord model ≠ 0 := by
  let p : Polynomial (RatFunc ℚ) := C b * X + C a
  have hd : p.natDegree = 1 := by
    dsimp only [p]
    rw [natDegree_add_C, natDegree_C_mul_X _ hb]
  have he : (equation model).natDegree = 2 := by
    unfold equation
    rw [natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℚ), Affine.natDegree_polynomial]
  have hn := AdjoinRoot.mk_ne_zero_of_natDegree_lt
    (f := equation model) (Affine.monic_polynomial.map _) (g := p)
      (fun hg => by simp [hg] at hd) (by omega)
  simpa only [p, map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    ← AdjoinRoot.algebraMap_eq, yCoord, add_comm] using hn

private lemma jDenominator_ne : jDenominator (xCoord model) (yCoord model) ≠ 0 := by
  let t : RatFunc ℚ := RatFunc.X
  let f := algebraMap (RatFunc ℚ) (CurveField model)
  have h₁ := linearY_ne_zero (-5*t + 19) 1 one_ne_zero
  have h₂ := linearY_ne_zero (4*t^2 - 29*t + 51) (4-t)
    (sub_ne_zero.mpr (by simpa [t] using (baseX_ne 4).symm))
  change f (-5*t + 19) + f 1 * yCoord model ≠ 0 at h₁
  change f (4*t^2 - 29*t + 51) + f (4-t) * yCoord model ≠ 0 at h₂
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, one_mul] at h₁ h₂
  change (-5*xCoord model + 19) + yCoord model ≠ 0 at h₁
  change (4*xCoord model^2 - 29*xCoord model + 51) +
    (4-xCoord model) * yCoord model ≠ 0 at h₂
  unfold jDenominator
  apply mul_ne_zero
  · convert h₁ using 1
    ring
  · apply pow_ne_zero 2
    convert h₂ using 1
    ring

private lemma rational_identity (z : CurveField model) (h5 : z - 5 ≠ 0) (h16 : z - 16 ≠ 0) :
    (4*z^3 - 4*z^2 - 40*z - 79) * mapXDerivative z ^ 2 =
      4 * mapX z ^ 3 - 4 * mapX z ^ 2 - 31280 * mapX z - 1054319 := by
  unfold mapXDerivative mapX
  field_simp [h5, h16]
  ring

private lemma image_relation :
    mapY (xCoord model) (yCoord model) ^ 2 + mapY (xCoord model) (yCoord model) =
      mapX (xCoord model) ^ 3 - mapX (xCoord model) ^ 2 -
        7820 * mapX (xCoord model) - 263580 := by
  let z := xCoord model
  let w := yCoord model
  have hv : (2*w-1)^2 = 4*z^3 - 4*z^2 - 40*z - 79 := by
    have h : w^2 - w = z^3 - z^2 - 10*z - 20 := model_relation
    linear_combination 4 * h
  have h5 : z - 5 ≠ 0 := sub_ne_zero.mpr (by simpa [z] using modelX_ne 5)
  have h16 : z - 16 ≠ 0 := sub_ne_zero.mpr (by simpa [z] using modelX_ne 16)
  change mapY z w ^ 2 + mapY z w = _
  calc
    _ = (((2*w-1) * mapXDerivative z)^2 - 1) / 4 := by unfold mapY; ring
    _ = _ := by
      rw [mul_pow, hv, rational_identity z h5 h16]
      change _ = mapX z ^ 3 - mapX z ^ 2 - 7820 * mapX z - 263580
      ring

end

end OMA.P_mo_155439

theorem OMA.solution : type_of% @OMA.S_mo_155439.main := by
  open OMA.S_mo_155439 OMA.P_mo_155439 in
  refine ⟨jDenominator_ne, ?_⟩
  let z := mapX (xCoord model)
  let w := mapY (xCoord model) (yCoord model)
  let g : Polynomial ℚ →+* CurveField model := (Polynomial.aeval z).toRingHom
  have hg : Function.Injective g := transcendental_iff_injective.mp mapX_transcendental
  let i : RatFunc ℚ →+* CurveField model := IsFractionRing.lift hg
  have hi : i RatFunc.X = z := by
    rw [← RatFunc.algebraMap_X]
    exact (IsFractionRing.lift_algebraMap hg Polynomial.X).trans (Polynomial.aeval_X z)
  have hroot : (equation target).eval₂ i w = 0 := by
    rw [evalEquation, hi]
    norm_num [target]
    have h : w^2 + w = z^3 - z^2 - 7820*z - 263580 := image_relation
    linear_combination h
  refine ⟨(AdjoinRoot.lift i w hroot).toRatAlgHom, ?_, ?_⟩
  · exact (AdjoinRoot.lift_of hroot).trans hi
  · exact AdjoinRoot.lift_root hroot
