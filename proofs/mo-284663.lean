import OMAStatements.S_mo_284663

namespace OMA.P_mo_284663

open OMA.S_mo_284663
open Function Metric Module Submodule
open scoped Manifold ContDiff unitInterval Cardinal

noncomputable section

private theorem compactConnectedPair {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [CompactSpace M] [ConnectedSpace M] (hne : ∃ x y : M, x ≠ y) :
    CompactConnectedPair n M := by
  refine ⟨inferInstance, inferInstance, inferInstance, hne, contMDiff_snd, contMDiff_fst,
    contMDiff_id.prodMk contMDiff_id, contMDiff_snd.prodMk contMDiff_fst, ?_⟩
  exact contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)

private abbrev Ambient := EuclideanSpace ℝ (Fin 3)
private abbrev Plane := EuclideanSpace ℝ (Fin 2)

local instance : Fact (finrank ℝ Ambient = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private def north : SphereTwo :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

private theorem sphereNorm (x : SphereTwo) : ‖(x : Ambient)‖ = 1 :=
  norm_eq_of_mem_sphere x

private theorem northNeSouth : north ≠ -north :=
  ne_neg_of_mem_unit_sphere ℝ north

private def shift (t : I) (x : SphereTwo) : Ambient :=
  (x : Ambient) + ((t : ℝ) / 2) • (north : Ambient)

private theorem shiftNeZero (t : I) (x : SphereTwo) : shift t x ≠ 0 := by
  intro h
  have hx : (x : Ambient) = -(((t : ℝ) / 2) • (north : Ambient)) :=
    eq_neg_of_add_eq_zero_left h
  have hn := congrArg norm hx
  rw [sphereNorm x, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by have := t.property.1; positivity), sphereNorm north, mul_one] at hn
  have ht := t.property.2
  linarith

private theorem boostMem (t : I) (x : SphereTwo) :
    ‖shift t x‖⁻¹ • shift t x ∈ sphere (0 : Ambient) 1 := by
  have hn : 0 < ‖shift t x‖ := norm_pos_iff.mpr (shiftNeZero t x)
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

private def boost (t : I) (x : SphereTwo) : SphereTwo :=
  ⟨‖shift t x‖⁻¹ • shift t x, boostMem t x⟩

private theorem boostFixOfShift (t : I) (x : SphereTwo) (a : ℝ) (ha : 0 < a)
    (hs : shift t x = a • (x : Ambient)) : boost t x = x := by
  apply Subtype.ext
  change ‖shift t x‖⁻¹ • shift t x = (x : Ambient)
  rw [hs, norm_smul, Real.norm_of_nonneg ha.le, sphereNorm, mul_one,
    smul_smul, inv_mul_cancel₀ ha.ne', one_smul]

private theorem boostZero (x : SphereTwo) : boost 0 x = x := by
  apply boostFixOfShift 0 x 1 zero_lt_one
  simp [shift]

private theorem shiftSmooth :
    ContMDiff (𝓡 2) 𝓘(ℝ, Ambient) ∞ (shift 1) := by
  have hc : ContMDiff (𝓡 2) 𝓘(ℝ, Ambient) ∞ (Subtype.val : SphereTwo → Ambient) :=
    contMDiff_coe_sphere
  exact hc.add contMDiff_const

private def scale (x : SphereTwo) : ℝ := ‖shift 1 x‖⁻¹

private theorem scaleSmooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ scale := by
  intro x
  have hx : ‖shift 1 x‖ ≠ 0 := norm_ne_zero_iff.mpr (shiftNeZero 1 x)
  exact ((contDiffAt_norm ℝ (shiftNeZero 1 x)).inv hx).contMDiffAt.comp x
    (shiftSmooth x)

private theorem boostSmooth : ContMDiff (𝓡 2) (𝓡 2) ∞ (boost 1) := by
  exact (scaleSmooth.smul shiftSmooth).codRestrict_sphere (n := 2) (boostMem 1)

private def sphereEnd : C(SphereTwo, SphereTwo) :=
  ⟨boost 1, boostSmooth.continuous⟩

private theorem sphereHomotopic : (ContinuousMap.id SphereTwo).Homotopic sphereEnd := by
  refine ⟨{ toFun := fun p => boost p.1 p.2
            continuous_toFun := ?_
            map_zero_left := boostZero
            map_one_left := fun _ => rfl }⟩
  apply continuous_induced_rng.2
  change Continuous (fun p : I × SphereTwo => ‖shift p.1 p.2‖⁻¹ • shift p.1 p.2)
  have hc : Continuous (fun p : I × SphereTwo => shift p.1 p.2) := by
    unfold shift
    fun_prop
  exact (hc.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (shiftNeZero p.1 p.2))).smul hc

private theorem shiftOfFixed (x : SphereTwo) (hx : boost 1 x = x) :
    shift 1 x = ‖shift 1 x‖ • (x : Ambient) := by
  have hn : ‖shift 1 x‖ ≠ 0 := norm_ne_zero_iff.mpr (shiftNeZero 1 x)
  have h : ‖shift 1 x‖⁻¹ • shift 1 x = (x : Ambient) := congrArg Subtype.val hx
  simpa only [smul_smul, mul_inv_cancel₀ hn, one_smul]
    using congrArg (fun z : Ambient => ‖shift 1 x‖ • z) h

private theorem fixedOfPoles (x : SphereTwo) :
    boost 1 x = x ↔ x = north ∨ x = -north := by
  constructor
  · intro hx
    let a := ‖shift 1 x‖
    have hs : (x : Ambient) + (1 / 2 : ℝ) • (north : Ambient) = a • (x : Ambient) := by
      simpa [shift, a] using shiftOfFixed x hx
    have h : (1 / 2 : ℝ) • (north : Ambient) = (a - 1) • (x : Ambient) := by
      rw [sub_smul, one_smul, ← hs]
      abel
    have ha : |a - 1| = (1 / 2 : ℝ) := by
      have hnorm := congrArg norm h
      simpa [norm_smul, Real.norm_eq_abs, sphereNorm, abs_of_nonneg
        (by norm_num : 0 ≤ (1 / 2 : ℝ))] using hnorm.symm
    rcases (abs_eq (by norm_num : 0 ≤ (1 / 2 : ℝ))).mp ha with hp | hm
    · left
      exact Subtype.ext (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0)
        (by simpa only [hp] using h.symm))
    · right
      apply Subtype.ext
      apply smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0)
      simpa only [coe_neg_sphere, smul_neg, neg_smul, neg_neg, hm] using
        congrArg Neg.neg h.symm
  · rintro (rfl | rfl)
    · apply boostFixOfShift 1 north (3 / 2) (by norm_num)
      change (north : Ambient) + (1 / 2 : ℝ) • (north : Ambient) = _
      module
    · apply boostFixOfShift 1 (-north) (1 / 2) (by norm_num)
      change -(north : Ambient) + (1 / 2 : ℝ) • (north : Ambient) = (1 / 2 : ℝ) • -(north : Ambient)
      module

private theorem scaleNeOne (x : SphereTwo) (hx : boost 1 x = x) : scale x ≠ 1 := by
  intro hc
  have hn : ‖shift 1 x‖ = 1 := inv_eq_one.mp hc
  have hs := shiftOfFixed x hx
  rw [hn, one_smul] at hs
  have h : (x : Ambient) + (1 / 2 : ℝ) • (north : Ambient) = (x : Ambient) + 0 := by
    simpa [shift] using hs
  rcases smul_eq_zero.mp (add_left_cancel h) with h₁ | h₂
  · norm_num at h₁
  · have := sphereNorm north
    rw [h₂, norm_zero] at this
    norm_num at this

private theorem boostDerivative (x : SphereTwo) (hx : boost 1 x = x) :
    mfderiv (𝓡 2) (𝓡 2) (boost 1) x =
      scale x • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  let c : SphereTwo → Ambient := Subtype.val
  let C (y : SphereTwo) : Plane →L[ℝ] Ambient := mvfderiv (𝓡 2) c y
  let D := C x
  let L : Plane →L[ℝ] Plane := mfderiv (𝓡 2) (𝓡 2) (boost 1) x
  let P := (ℝ ∙ (x : Ambient))ᗮ
  let p := P.orthogonalProjectionOnto
  have hcr : ContMDiff (𝓡 2) 𝓘(ℝ, Ambient) ∞ c := contMDiff_coe_sphere
  have hcd := (hcr x).mdifferentiableAt (by simp)
  have hsd := (shiftSmooth x).mdifferentiableAt (by simp)
  have had := (scaleSmooth x).mdifferentiableAt (by simp)
  have hfd := (boostSmooth x).mdifferentiableAt (by simp)
  have hD : D.range = P := range_mvfderiv_subtypeVal (n := 2) x
  have hinj : Injective D := injective_mvfderiv_subtypeVal_sphere (n := 2) x
  have hproj (v : EuclideanSpace ℝ (Fin 2)) : (p (D v) : Ambient) = D v := by
    have hv : D v ∈ P := hD ▸ (show D v ∈ D.range from ⟨v, rfl⟩)
    exact congrArg Subtype.val (P.orthogonalProjectionOnto_mem_subspace_eq_self ⟨D v, hv⟩)
  have hp : p (shift 1 x) = 0 := by
    rw [shiftOfFixed x hx, map_smul]
    simp [p, P, Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]
  have hshift : mvfderiv (𝓡 2) (shift 1) x = D := by
    change mvfderiv (𝓡 2) (fun y => c y + (1 / 2 : ℝ) • (north : Ambient)) x = D
    rw [mvfderiv_fun_add hcd mdifferentiableAt_const, mvfderiv_const, add_zero]
  have hcomp : (c ∘ boost 1) = fun y => scale y • shift 1 y := rfl
  have heq : mvfderiv (𝓡 2) (c ∘ boost 1) x = D.comp L := calc
    _ = (C (boost 1 x)).comp L := mfderiv_comp_of_eq hcd hfd hx
    _ = _ := congrArg (fun T : Plane →L[ℝ] Ambient => T.comp L) (congrArg C hx)
  rw [hcomp, mvfderiv_fun_smul had hsd, hshift] at heq
  change L = scale x • ContinuousLinearMap.id ℝ Plane
  apply ContinuousLinearMap.ext
  intro v
  apply hinj
  have hv := congrArg (fun T : Plane →L[ℝ] Ambient => T v) heq
  change scale x • D v + (mvfderiv (𝓡 2) scale x v) • shift 1 x = D (L v) at hv
  have hprojv := congrArg p hv
  rw [map_add, map_smul, map_smul, hp, smul_zero, add_zero] at hprojv
  change D (L v) = D (scale x • v)
  rw [map_smul]
  simpa only [Submodule.coe_smul, hproj] using congrArg Subtype.val hprojv.symm

private theorem localDetPositive (x : SphereTwo) (hx : boost 1 x = x) :
    0 < localDet (n := 2) (boost 1) x := by
  let L : Plane →L[ℝ] Plane := mfderiv (𝓡 2) (𝓡 2) (boost 1) x
  change 0 < LinearMap.det (L.toLinearMap - (LinearMap.id : Plane →ₗ[ℝ] Plane))
  have hL : L = scale x • ContinuousLinearMap.id ℝ Plane := boostDerivative x hx
  rw [hL]
  have hlin : (scale x • ContinuousLinearMap.id ℝ Plane).toLinearMap - LinearMap.id =
      (scale x - 1) • (LinearMap.id : Plane →ₗ[ℝ] Plane) := by
    apply LinearMap.ext
    intro v
    simp [sub_smul]
  rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr (scaleNeOne x hx))

private theorem sphereIntersection : PairGraphIntersection 2 SphereTwo 2 := by
  classical
  have hp : 0 < localDet (n := 2) sphereEnd north :=
    localDetPositive north ((fixedOfPoles north).mpr (Or.inl rfl))
  have hm : 0 < localDet (n := 2) sphereEnd (-north) :=
    localDetPositive (-north) ((fixedOfPoles (-north)).mpr (Or.inr rfl))
  refine ⟨sphereEnd, {north, -north}, boostSmooth, sphereHomotopic, ?_, ?_, ?_⟩
  · intro x
    simpa only [Finset.mem_insert, Finset.mem_singleton] using (show sphereEnd x = x ↔ x = north ∨ x = -north from fixedOfPoles x).symm
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp.ne'
    · exact hm.ne'
  · rw [Finset.sum_insert (by simpa using northNeSouth), Finset.sum_singleton,
      if_pos hp, if_pos hm]
    norm_num

private def circleEnd : C(Circle, Circle) :=
  ⟨fun x => Circle.exp Real.pi * x, continuous_const.mul continuous_id⟩

private theorem circleHomotopic : (ContinuousMap.id Circle).Homotopic circleEnd := by
  refine ⟨{ toFun := fun p => Circle.exp ((p.1 : ℝ) * Real.pi) * p.2
            continuous_toFun := ?_
            map_zero_left := fun x => by simp
            map_one_left := fun x => by simp [circleEnd] }⟩
  exact (Circle.exp.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).mul continuous_snd

private theorem circleIntersection : PairGraphIntersection 1 Circle 0 := by
  classical
  refine ⟨circleEnd, ∅, contMDiff_mul_left, circleHomotopic, ?_, by simp, by simp⟩
  intro x
  refine ⟨by simp, fun hx => ?_⟩
  have he : Circle.exp Real.pi * x = 1 * x := by simpa [circleEnd] using hx
  exact (Circle.exp_pi_ne_one (mul_right_cancel he)).elim

private theorem ambientCard : Cardinal.mk Ambient = 𝔠 := by
  rw [Cardinal.mk_congr (WithLp.equiv 2 (Fin 3 → ℝ)), Cardinal.mk_arrow]
  simp only [Cardinal.lift_id, Cardinal.mk_real, Cardinal.mk_fin]
  exact Cardinal.power_nat_eq Cardinal.aleph0_le_continuum (by decide : 1 ≤ 3)

private theorem sphereCard {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} [Fact (finrank ℝ E = n + 1)] (hn : 0 < n)
    (hE : Cardinal.mk E = 𝔠) (v : sphere (0 : E) 1) :
    Cardinal.mk (sphere (0 : E) 1) = 𝔠 := by
  apply le_antisymm
  · rw [← hE]
    exact Cardinal.mk_le_of_injective Subtype.val_injective
  · let s := stereographic' n v
    have hsi : Injective s.symm := fun a b h => by
      have ha : a ∈ s.target := by simp [s]
      have hb : b ∈ s.target := by simp [s]
      simpa only [s.right_inv ha, s.right_inv hb] using congrArg s h
    let e : ℝ → EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩
    have he : Injective e := fun a b h => by
      simpa [e] using congrArg (fun z : EuclideanSpace ℝ (Fin n) => z ⟨0, hn⟩) h
    rw [← Cardinal.mk_real]
    exact Cardinal.mk_le_of_injective (hsi.comp he)

private theorem sphereCircleEquiv : Nonempty (SphereTwo ≃ Circle) := by
  let : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  apply Cardinal.eq.mp
  exact (sphereCard (n := 2) (by decide) ambientCard north).trans
    (sphereCard (n := 1) (by decide) Cardinal.mk_complex (1 : Circle)).symm

private theorem sphereConnected : ConnectedSpace SphereTwo := by
  apply isConnected_iff_connectedSpace.mp
  exact isConnected_sphere (by simp [← finrank_eq_rank]) 0 (by norm_num)

private theorem result : type_of% @OMA.S_mo_284663.main := by
  let : ConnectedSpace SphereTwo := sphereConnected
  refine ⟨compactConnectedPair ⟨north, -north, northNeSouth⟩, sphereIntersection,
    compactConnectedPair ⟨Circle.exp Real.pi, 1, Circle.exp_pi_ne_one⟩,
    circleIntersection, ?_⟩
  rintro ⟨Q, hQ, hs, hc⟩
  have he := hQ SphereTwo Circle sphereCircleEquiv
  omega

end

end OMA.P_mo_284663

theorem OMA.solution : type_of% @OMA.S_mo_284663.main :=
  OMA.P_mo_284663.result
