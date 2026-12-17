import OMAStatements.S_mo_172158

namespace OMA.P_mo_172158

open OMA.S_mo_172158
open scoped Manifold ContDiff InnerProductSpace
open Set Function

noncomputable section

abbrev E := Coord 3
abbrev Sphere := Metric.sphere (0 : E) 1

instance sphereDim : Fact (Module.finrank ℝ E = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

def vec (a b c : ℝ) : E := WithLp.toLp 2 ![a, b, c]

@[simp] theorem vec_zero (a b c : ℝ) : vec a b c 0 = a := rfl
@[simp] theorem vec_one (a b c : ℝ) : vec a b c 1 = b := rfl
@[simp] theorem vec_two (a b c : ℝ) : vec a b c 2 = c := rfl

def inclusion (p : Sphere) : E := p.val

theorem smooth_inclusion : ContMDiff (Model 2) 𝓘(ℝ, E) ∞ inclusion :=
  contMDiff_coe_sphere

def tangentInclusion (p : Sphere) : TangentSpace (Model 2) p →L[ℝ] E :=
  mvfderiv (Model 2) inclusion p

theorem tangent_injective (p : Sphere) : Injective (tangentInclusion p) :=
  injective_mvfderiv_subtypeVal_sphere p

theorem norm_sq (p : E) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

theorem sphere_eq (p : Sphere) :
    inclusion p 0 ^ 2 + inclusion p 1 ^ 2 + inclusion p 2 ^ 2 = 1 := by
  rw [← norm_sq]
  simp [inclusion, norm_eq_of_mem_sphere p]

theorem mem_sphere_of_sq {p : E} (hp : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1) :
    p ∈ Metric.sphere (0 : E) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hb := norm_nonneg p
  nlinarith [norm_sq p]

theorem mem_tangent_iff (p : Sphere) (w : E) :
    w ∈ (tangentInclusion p).range ↔
      inclusion p 0 * w 0 + inclusion p 1 * w 1 + inclusion p 2 * w 2 = 0 := by
  change w ∈ (mvfderiv (Model 2) (Subtype.val : Sphere → E) p).range ↔ _
  rw [range_mvfderiv_subtypeVal (n := 2) p]
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [inclusion, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem tangent_eq (p : Sphere) (v : TangentSpace (Model 2) p) :
    inclusion p 0 * tangentInclusion p v 0 + inclusion p 1 * tangentInclusion p v 1 +
      inclusion p 2 * tangentInclusion p v 2 = 0 :=
  (mem_tangent_iff p _).mp ⟨v, rfl⟩

def volume (j : ℕ) : Coord j [⋀^Fin j]→L[ℝ] ℝ :=
  ContinuousMultilinearMap.alternatization
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin j) ℝ).compContinuousLinearMap
      (fun i => EuclideanSpace.proj i))

theorem volume_det (j : ℕ) (v : Fin j → Coord j) :
    volume j v = Matrix.det (Matrix.of fun i k => v i k) := by
  rw [volume, ContinuousMultilinearMap.alternatization_apply_apply, Matrix.det_apply]
  rfl

def determinant (p v w : E) : ℝ :=
  p 0 * v 1 * w 2 - p 0 * v 2 * w 1 -
  p 1 * v 0 * w 2 + p 1 * v 2 * w 0 +
  p 2 * v 0 * w 1 - p 2 * v 1 * w 0

theorem volume_three (p v w : E) : volume 3 ![p, v, w] = determinant p v w := by
  rw [volume_det, Matrix.det_fin_three, determinant]
  rfl

def speed : ℝ := 4 * Real.pi

theorem speed_ne : speed ≠ 0 := by
  unfold speed
  positivity

def sphereForm (p : Sphere) : TangentSpace (Model 2) p [⋀^Fin 2]→L[ℝ] ℝ :=
  speed⁻¹ • (((volume 3).curryLeft (inclusion p)).compContinuousLinearMap (tangentInclusion p))

theorem sphereForm_apply (p : Sphere) (v w : TangentSpace (Model 2) p) :
    sphereForm p ![v, w] =
      speed⁻¹ * determinant (inclusion p) (tangentInclusion p v) (tangentInclusion p w) := by
  rw [sphereForm, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  convert volume_three (inclusion p) (tangentInclusion p v) (tangentInclusion p w) using 2
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 400000 in
theorem sphere_nondegenerate (p : Sphere) (v : TangentSpace (Model 2) p)
    (h : ∀ w, sphereForm p ![v, w] = 0) : v = 0 := by
  let a := inclusion p
  let u := tangentInclusion p v
  let w := vec (a 1 * u 2 - a 2 * u 1) (a 2 * u 0 - a 0 * u 2) (a 0 * u 1 - a 1 * u 0)
  have hw : w ∈ (tangentInclusion p).range := by
    apply (mem_tangent_iff p w).mpr
    change a 0 * w 0 + a 1 * w 1 + a 2 * w 2 = 0
    simp only [w, vec_zero, vec_one, vec_two]
    ring
  obtain ⟨w', hw'⟩ := hw
  have hv := h w'
  rw [sphereForm_apply, mul_eq_zero] at hv
  have hv' : determinant a u w = 0 := by
    calc
      determinant a u w = determinant a u (tangentInclusion p w') :=
        congrArg (determinant a u) hw'.symm
      _ = 0 := hv.resolve_left (inv_ne_zero speed_ne)
  have hp : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := sphere_eq p
  have hu : a 0 * u 0 + a 1 * u 1 + a 2 * u 2 = 0 := tangent_eq p v
  have hsq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 0 := by
    simp only [determinant, w, vec_zero, vec_one, vec_two] at hv'
    linear_combination hv' - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * hp +
      (a 0 * u 0 + a 1 * u 1 + a 2 * u 2) * hu
  have u0 : u 0 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
  have u1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 2)]
  have u2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  apply tangent_injective p
  change u = tangentInclusion p 0
  rw [map_zero]
  ext i
  fin_cases i <;> assumption

abbrev unitVector (i : Fin 2) : Coord 2 := EuclideanSpace.single i 1

set_option maxHeartbeats 400000 in
theorem reconstruct_form (f : Coord 2 [⋀^Fin 2]→L[ℝ] ℝ) :
    f = (f ![unitVector 0, unitVector 1]) • volume 2 := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext_alternating
  intro v hv
  have hne : v 0 ≠ v 1 := hv.ne (by decide)
  have v0 : v 0 = 0 ∨ v 0 = 1 := by
    have h := (v 0).isLt
    change (v 0).val < 2 at h
    exact Or.imp Fin.ext Fin.ext (by omega)
  have v1 : v 1 = 0 ∨ v 1 = 1 := by
    have h := (v 1).isLt
    change (v 1).val < 2 at h
    exact Or.imp Fin.ext Fin.ext (by omega)
  have h01 : (![unitVector 0, unitVector 1] ∘ Equiv.swap (0 : Fin 2) 1) =
      ![unitVector 1, unitVector 0] := by
    funext i
    fin_cases i <;> simp [Function.comp_def]
  have hswap := f.toAlternatingMap.map_swap ![unitVector 0, unitVector 1]
    (by decide : (0 : Fin 2) ≠ 1)
  rw [h01] at hswap
  change f ![unitVector 1, unitVector 0] = _ at hswap
  have hv' : v = ![0, 1] ∨ v = ![1, 0] := by
    rcases v0 with h0 | h0 <;> rcases v1 with h1 | h1
    · exact (hne (h0.trans h1.symm)).elim
    · exact Or.inl (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))
    · exact Or.inr (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))
    · exact (hne (h0.trans h1.symm)).elim
  rw [ContinuousAlternatingMap.coe_toAlternatingMap, ContinuousAlternatingMap.coe_toAlternatingMap]
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rcases hv' with rfl | rfl
  · rw [show (fun i => EuclideanSpace.single (![0, 1] i) (1 : ℝ)) =
        ![unitVector 0, unitVector 1] by funext i; fin_cases i <;> rfl]
    change f ![unitVector 0, unitVector 1] =
      (f ![unitVector 0, unitVector 1] • volume 2) ![unitVector 0, unitVector 1]
    simp [ContinuousAlternatingMap.smul_apply, volume_det, Matrix.det_fin_two, unitVector]
  · rw [show (fun i => EuclideanSpace.single (![1, 0] i) (1 : ℝ)) =
        ![unitVector 1, unitVector 0] by funext i; fin_cases i <;> rfl]
    change f ![unitVector 1, unitVector 0] =
      (f ![unitVector 0, unitVector 1] • volume 2) ![unitVector 1, unitVector 0]
    simp [hswap, ContinuousAlternatingMap.smul_apply, volume_det, Matrix.det_fin_two, unitVector]

theorem three_form_zero (f : Coord 2 [⋀^Fin 3]→L[ℝ] ℝ) : f = 0 := by
  ext v
  apply f.toAlternatingMap.map_linearDependent
  intro hv
  have hb := hv.fintype_card_le_finrank
  norm_num at hb

set_option maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
theorem smooth_closed :
    ∀ p : Sphere,
      let c := chartAt (Coord 2) p
      let a : Coord 2 → Coord 2 [⋀^Fin 2]→L[ℝ] ℝ :=
        fun y => (sphereForm (c.symm y)).compContinuousLinearMap
          ((mfderiv (Model 2) (Model 2) c.symm y).comp
            (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap)
      ContDiffOn ℝ ∞ a c.target ∧ ∀ y ∈ c.target, extDerivWithin a c.target y = 0 := by
  intro p c a
  refine ⟨?_, fun y _ => three_form_zero _⟩
  let param : Coord 2 → E := inclusion ∘ c.symm
  have hs : ContMDiffOn (Model 2) (Model 2) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hp : ContDiffOn ℝ ∞ param c.target := (smooth_inclusion.comp_contMDiffOn hs).contDiffOn
  have hp' (v : Coord 2) :
      ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ param c.target y v) c.target :=
    (contDiffOn_fderivWithin_apply hp c.open_target.uniqueDiffOn (by simp)).comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun _ hy => ⟨hy, trivial⟩)
  have hdet : ContDiffOn ℝ ∞ (fun y =>
      speed⁻¹ * determinant (param y) (fderivWithin ℝ param c.target y (unitVector 0))
        (fderivWithin ℝ param c.target y (unitVector 1))) c.target := by
    unfold determinant
    have hproj (i : Fin 3) : ContDiff ℝ ∞ (EuclideanSpace.proj (𝕜 := ℝ) i) :=
      (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff
    fun_prop (disch := first | exact hp | apply hp' | apply hproj)
  refine (hdet.smul (contDiffOn_const (c := volume 2))).congr fun y hy => ?_
  have hchain :
      fderivWithin ℝ param c.target y =
        (tangentInclusion (c.symm y)).comp
          ((mfderiv (Model 2) (Model 2) c.symm y).comp
            (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap) := by
    have hI : MDifferentiableAt (Model 2) 𝓘(ℝ, E) inclusion (c.symm y) :=
      (smooth_inclusion _).mdifferentiableAt (by simp)
    have hc : MDifferentiableAt (Model 2) (Model 2) c.symm y :=
      (hs.contMDiffAt (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
    rw [fderivWithin_of_isOpen c.open_target hy, ← mfderiv_eq_fderiv]
    exact mfderiv_comp y hI hc
  rw [reconstruct_form (a y)]
  congr 1
  rw [show a y ![unitVector 0, unitVector 1] =
    sphereForm (c.symm y)
      ![((mfderiv (Model 2) (Model 2) c.symm y).comp
        (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap) (unitVector 0),
        ((mfderiv (Model 2) (Model 2) c.symm y).comp
        (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap) (unitVector 1)] by
      rfl]
  rw [sphereForm_apply]
  simp only [hchain] <;> rfl

def sphereManifold : SymplecticManifold 2 where
  Point := Sphere
  form := sphereForm
  nondegenerate := sphere_nondegenerate
  smoothClosed := smooth_closed

abbrev coordinate (i : Fin 3) : E →L[ℝ] ℝ := EuclideanSpace.proj i

def rotation (θ : ℝ) : E →L[ℝ] E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![
      Real.cos θ • coordinate 0 - Real.sin θ • coordinate 1,
      Real.sin θ • coordinate 0 + Real.cos θ • coordinate 1,
      coordinate 2])

theorem rotation_apply (θ : ℝ) (x : E) :
    rotation θ x = vec (Real.cos θ * x 0 - Real.sin θ * x 1)
      (Real.sin θ * x 0 + Real.cos θ * x 1) (x 2) := by
  ext i
  fin_cases i <;> simp [rotation, vec]

theorem rotation_zero (x : E) : rotation 0 x = x := by
  rw [rotation_apply]
  ext i
  fin_cases i <;> simp

theorem rotation_add (s t : ℝ) (x : E) :
    rotation (s + t) x = rotation s (rotation t x) := by
  rw [rotation_apply, rotation_apply, rotation_apply]
  ext i
  fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

theorem rotation_period (z : ℤ) (x : E) : rotation (z * (2 * Real.pi)) x = x := by
  rw [rotation_apply]
  ext i
  have hz : Real.sin (z * (2 * Real.pi)) = 0 := by
    simpa using Real.sin_add_int_mul_two_pi 0 z
  fin_cases i <;> simp [Real.cos_int_mul_two_pi, hz]

theorem rotation_det (θ : ℝ) (x y z : E) :
    determinant (rotation θ x) (rotation θ y) (rotation θ z) = determinant x y z := by
  calc
    _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * determinant x y z := by
      simp only [rotation_apply, determinant, vec_zero, vec_one, vec_two]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

theorem rotation_mem (θ : ℝ) (p : Sphere) :
    rotation θ (inclusion p) ∈ Metric.sphere (0 : E) 1 := by
  apply mem_sphere_of_sq
  simp only [rotation_apply, vec_zero, vec_one, vec_two]
  have h := Real.sin_sq_add_cos_sq θ
  have hp := sphere_eq p
  linear_combination hp + (inclusion p 0 ^ 2 + inclusion p 1 ^ 2) * h

def ambientAction (q : Lie 1 × Sphere) : E :=
  rotation (speed * q.1 0) (inclusion q.2)

theorem ambientAction_mem (q : Lie 1 × Sphere) :
    ambientAction q ∈ Metric.sphere (0 : E) 1 :=
  rotation_mem _ _

abbrev actSphere (t : Lie 1) (p : Sphere) : Sphere :=
  Set.codRestrict ambientAction _ ambientAction_mem (t, p)

noncomputable abbrev ActionModel := 𝓘(ℝ, Lie 1).prod (Model 2)

theorem smooth_action_time : ContMDiff ActionModel 𝓘(ℝ) ∞
    (fun q : Lie 1 × Sphere => speed * q.1 0) := by
  have ht : ContMDiff 𝓘(ℝ, Lie 1) 𝓘(ℝ) ∞ (fun t : Lie 1 => speed * t 0) :=
    (contDiff_const.mul (contDiff_apply ℝ ℝ 0)).contMDiff
  exact ht.comp contMDiff_fst

theorem smooth_action_point : ContMDiff ActionModel 𝓘(ℝ, E) ∞
    (fun q : Lie 1 × Sphere => inclusion q.2) :=
  smooth_inclusion.comp contMDiff_snd

set_option maxHeartbeats 400000 in
theorem smooth_ambient_action_coord (i : Fin 3) :
    ContMDiff ActionModel 𝓘(ℝ) ∞ (fun q : Lie 1 × Sphere => ambientAction q i) := by
  have hcos : ContMDiff ActionModel 𝓘(ℝ) ∞
      (fun q : Lie 1 × Sphere => Real.cos (speed * q.1 0)) :=
    Real.contDiff_cos.contMDiff.comp smooth_action_time
  have hsin : ContMDiff ActionModel 𝓘(ℝ) ∞
      (fun q : Lie 1 × Sphere => Real.sin (speed * q.1 0)) :=
    Real.contDiff_sin.contMDiff.comp smooth_action_time
  have hx (j : Fin 3) : ContMDiff ActionModel 𝓘(ℝ) ∞
      (fun q : Lie 1 × Sphere => inclusion q.2 j) :=
    (coordinate j).contMDiff.comp smooth_action_point
  simp only [ambientAction, rotation_apply]
  fin_cases i
  · change ContMDiff ActionModel 𝓘(ℝ) ∞ (fun q : Lie 1 × Sphere =>
      Real.cos (speed * q.1 0) * inclusion q.2 0 - Real.sin (speed * q.1 0) * inclusion q.2 1)
    exact (hcos.mul (hx 0)).sub (hsin.mul (hx 1))
  · change ContMDiff ActionModel 𝓘(ℝ) ∞ (fun q : Lie 1 × Sphere =>
      Real.sin (speed * q.1 0) * inclusion q.2 0 + Real.cos (speed * q.1 0) * inclusion q.2 1)
    exact (hsin.mul (hx 0)).add (hcos.mul (hx 1))
  · exact hx 2

theorem smooth_ambient_action_coords : ContMDiff ActionModel 𝓘(ℝ, Fin 3 → ℝ) ∞
    (fun q => (ambientAction q).ofLp) :=
  contMDiff_pi_space.mpr smooth_ambient_action_coord

set_option maxHeartbeats 3000000 in
theorem smooth_ambient_action : ContMDiff ActionModel 𝓘(ℝ, E) ∞ ambientAction :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.contMDiff.comp
    smooth_ambient_action_coords

set_option maxHeartbeats 3000000 in
theorem smooth_act : ContMDiff ActionModel (Model 2) ∞
    (Set.codRestrict ambientAction _ ambientAction_mem : Lie 1 × Sphere → Sphere) :=
  smooth_ambient_action.codRestrict_sphere (n := 2) ambientAction_mem

set_option maxHeartbeats 400000 in
theorem smooth_fixed_act (t : Lie 1) :
    ContMDiff (Model 2) (Model 2) ∞ (actSphere t) := by
  have hconst : ContMDiff (Model 2) 𝓘(ℝ, Lie 1) ∞ (fun _ : Sphere => t) := contMDiff_const
  have hid : ContMDiff (Model 2) (Model 2) ∞ (id : Sphere → Sphere) := contMDiff_id
  have hpair : ContMDiff (Model 2) (𝓘(ℝ, Lie 1).prod (Model 2)) ∞
      (fun p : Sphere => (t, p)) := hconst.prodMk hid
  exact smooth_act.comp hpair

set_option maxHeartbeats 400000 in
theorem smooth_orbit (ξ : Lie 1) (p : Sphere) :
    ContMDiff 𝓘(ℝ) (Model 2) ∞ (fun t : ℝ => actSphere (t • ξ) p) := by
  have ht : ContDiff ℝ ∞ (fun t : ℝ => t • ξ) := contDiff_id.smul contDiff_const
  have ht' : ContMDiff 𝓘(ℝ) 𝓘(ℝ, Lie 1) ∞ (fun t : ℝ => t • ξ) := ht.contMDiff
  have hp : ContMDiff 𝓘(ℝ) (Model 2) ∞ (fun _ : ℝ => p) := contMDiff_const
  have hpair : ContMDiff 𝓘(ℝ) (𝓘(ℝ, Lie 1).prod (Model 2)) ∞
      (fun t : ℝ => (t • ξ, p)) := ht'.prodMk hp
  exact smooth_act.comp hpair

set_option maxHeartbeats 400000 in
theorem preserves_area (t : Lie 1) (p : Sphere) :
    (sphereForm (actSphere t p)).compContinuousLinearMap
      (mfderiv (Model 2) (Model 2) (actSphere t) p) = sphereForm p := by
  ext v
  have hcomp :
      (tangentInclusion (actSphere t p)).comp (mfderiv (Model 2) (Model 2) (actSphere t) p) =
        (rotation (speed * t 0)).comp (tangentInclusion p) := by
    have ht := (smooth_fixed_act t p).mdifferentiableAt (by simp)
    have hI (q : Sphere) : MDifferentiableAt (Model 2) 𝓘(ℝ, E) inclusion q :=
      (smooth_inclusion q).mdifferentiableAt (by simp)
    have hleft : mvfderiv (Model 2) (inclusion ∘ actSphere t) p =
        (tangentInclusion (actSphere t p)).comp (mfderiv (Model 2) (Model 2) (actSphere t) p) := by
      change mfderiv (Model 2) 𝓘(ℝ, E) (inclusion ∘ actSphere t) p = _
      exact mfderiv_comp p (hI (actSphere t p)) ht
    have hright := mfderiv_comp p (rotation (speed * t 0)).mdifferentiableAt (hI p)
    erw [ContinuousLinearMap.mfderiv_eq] at hright
    exact hleft.symm.trans hright
  have hu : ![v 0, v 1] = v := by
    funext i
    fin_cases i <;> rfl
  rw [← hu, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [show (⇑(mfderiv (Model 2) (Model 2) (actSphere t) p)) ∘ ![v 0, v 1] =
    ![mfderiv (Model 2) (Model 2) (actSphere t) p (v 0),
      mfderiv (Model 2) (Model 2) (actSphere t) p (v 1)] by
        funext i
        fin_cases i <;> rfl]
  rw [sphereForm_apply, sphereForm_apply]
  change speed⁻¹ * determinant (rotation (speed * t 0) (inclusion p))
    ((tangentInclusion (actSphere t p) ∘SL mfderiv (Model 2) (Model 2) (actSphere t) p) (v 0))
    ((tangentInclusion (actSphere t p) ∘SL mfderiv (Model 2) (Model 2) (actSphere t) p) (v 1)) = _
  rw [hcomp]
  exact congrArg (speed⁻¹ * ·) (rotation_det _ _ _ _)

def height (p : Sphere) : ℝ := inclusion p 2

theorem height_derivative (p : Sphere) (v : TangentSpace (Model 2) p) :
    mvfderiv (Model 2) height p v = tangentInclusion p v 2 := by
  change (mfderiv (Model 2) 𝓘(ℝ) ((coordinate 2) ∘ inclusion) p v : ℝ) = _
  rw [mfderiv_comp p (coordinate 2).mdifferentiableAt
    ((smooth_inclusion p).mdifferentiableAt (by simp)), ContinuousLinearMap.mfderiv_eq]
  rfl

set_option maxHeartbeats 400000 in
theorem orbit_derivative (ξ : Lie 1) (p : Sphere) :
    tangentInclusion p (mfderiv 𝓘(ℝ) (Model 2) (fun t : ℝ => actSphere (t • ξ) p) 0 1) =
      vec (-(speed * ξ 0) * inclusion p 1) ((speed * ξ 0) * inclusion p 0) 0 := by
  have h0 : actSphere ((0 : ℝ) • ξ) p = p := by
    apply Subtype.ext
    simpa [actSphere, ambientAction, inclusion, zero_smul] using rotation_zero (inclusion p)
  let orbit : ℝ → Sphere := fun t => actSphere (t • ξ) p
  have ht := (smooth_orbit ξ p 0).mdifferentiableAt (by simp)
  have hI := (smooth_inclusion (orbit 0)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp 0 hI ht
  change mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (inclusion ∘ orbit) 0 =
    (tangentInclusion (orbit 0)).comp (mfderiv 𝓘(ℝ) (Model 2) orbit 0) at hcomp
  rw [show orbit 0 = p from h0, mfderiv_eq_fderiv] at hcomp
  have hn : (inclusion ∘ orbit) = (fun t => rotation ((speed * ξ 0) * t) (inclusion p)) := by
    funext t
    change rotation (speed * (t • ξ) 0) (inclusion p) = _
    exact congrArg (fun a => rotation a (inclusion p)) (by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)
  change (tangentInclusion p ∘SL mfderiv 𝓘(ℝ) (Model 2) orbit 0) 1 = _
  rw [← hcomp, hn]
  let orbitE : ℝ → E := fun t => rotation ((speed * ξ 0) * t) (inclusion p)
  have hE : DifferentiableAt ℝ orbitE 0 := by
    have horbit : ContMDiff 𝓘(ℝ) (Model 2) ∞ orbit := smooth_orbit ξ p
    have hh : ContDiff ℝ ∞ (inclusion ∘ orbit) := (smooth_inclusion.comp horbit).contDiff
    rw [hn] at hh
    exact (hh.differentiable (by simp)).differentiableAt
  have hcoord (i : Fin 3) :
      (fderiv ℝ orbitE 0 1) i = deriv (fun t => orbitE t i) 0 := by
    rw [← fderiv_apply_one_eq_deriv]
    have hc := (coordinate i).hasFDerivAt.comp 0 hE.hasFDerivAt
    rw [show (fun t => orbitE t i) = (coordinate i) ∘ orbitE from rfl, hc.fderiv]
    rfl
  change fderiv ℝ orbitE 0 1 = _
  have hlin : HasDerivAt (fun t : ℝ => (speed * ξ 0) * t) (speed * ξ 0) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (speed * ξ 0)
  have hc := hlin.cos
  have hs := hlin.sin
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, neg_zero, zero_mul, one_mul] at hc hs
  ext i
  rw [hcoord]
  fin_cases i
  · change deriv (fun t => Real.cos (speed * ξ 0 * t) * inclusion p 0 -
        Real.sin (speed * ξ 0 * t) * inclusion p 1) 0 = -(speed * ξ 0) * inclusion p 1
    simpa only [zero_mul, zero_sub, neg_mul, Pi.sub_apply] using
      ((hc.mul_const (inclusion p 0)).fun_sub (hs.mul_const (inclusion p 1))).deriv
  · change deriv (fun t => Real.sin (speed * ξ 0 * t) * inclusion p 0 +
        Real.cos (speed * ξ 0 * t) * inclusion p 1) 0 = (speed * ξ 0) * inclusion p 0
    simpa only [zero_mul, add_zero, Pi.add_apply] using
      ((hs.mul_const (inclusion p 0)).fun_add (hc.mul_const (inclusion p 1))).deriv
  · simp [orbitE, rotation_apply]

def sphereMoment (p : Sphere) : Lie 1 := fun _ => height p

theorem pairing_sphereMoment (ξ : Lie 1) (p : Sphere) :
    pairing (sphereMoment p) ξ = height p * ξ 0 := by
  simp [pairing, sphereMoment, Fin.sum_univ_one]

set_option maxHeartbeats 400000 in
theorem sphere_generates (ξ : Lie 1) (p : Sphere) (v : TangentSpace (Model 2) p) :
    sphereForm p ![mfderiv 𝓘(ℝ) (Model 2) (fun t : ℝ => actSphere (t • ξ) p) 0
      ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1), v] =
      NormedSpace.fromTangentSpace (pairing (sphereMoment p) ξ)
        (mfderiv (Model 2) 𝓘(ℝ) (fun y => pairing (sphereMoment y) ξ) p v) := by
  change sphereForm p ![mfderiv 𝓘(ℝ) (Model 2) (fun t : ℝ => actSphere (t • ξ) p) 0 1, v] =
    mvfderiv (Model 2) (fun y => pairing (sphereMoment y) ξ) p v
  have hm : (fun y => pairing (sphereMoment y) ξ) =
      ((ξ 0) • ContinuousLinearMap.id ℝ ℝ) ∘ height := by
    funext y
    rw [pairing_sphereMoment]
    exact mul_comm _ _
  have hd : MDifferentiableAt (Model 2) 𝓘(ℝ) height p :=
    ((coordinate 2).contMDiff.comp smooth_inclusion p).mdifferentiableAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hform := sphereForm_apply p
    (mfderiv 𝓘(ℝ) (Model 2) (fun t : ℝ => actSphere (t • ξ) p) 0 1) v
  erw [orbit_derivative ξ p] at hform
  erw [hform]
  have hderiv : mvfderiv (Model 2) (fun y => pairing (sphereMoment y) ξ) p =
      ((ξ 0) • ContinuousLinearMap.id ℝ ℝ).comp (mvfderiv (Model 2) height p) := by
    rw [hm]
    have hcomp := mfderiv_comp p ((ξ 0) • ContinuousLinearMap.id ℝ ℝ).mdifferentiableAt hd
    erw [ContinuousLinearMap.mfderiv_eq] at hcomp
    exact hcomp
  rw [hderiv]
  change speed⁻¹ * determinant _ _ _ = ξ 0 * mvfderiv (Model 2) height p v
  rw [height_derivative, ← div_eq_inv_mul, div_eq_iff speed_ne]
  simp only [determinant, vec_zero, vec_one, vec_two, mul_zero, sub_zero, zero_mul]
  have hp := sphere_eq p
  have hv := tangent_eq p v
  linear_combination
    (ξ 0 * speed * tangentInclusion p v 2) * hp - (ξ 0 * speed * inclusion p 2) * hv

set_option maxHeartbeats 400000 in
def sphereAction : HamiltonianAction sphereManifold 1 where
  act := actSphere
  zero_act p := Subtype.ext (by simpa [actSphere, ambientAction, inclusion] using rotation_zero (inclusion p))
  add_act s t p := Subtype.ext (by
    change rotation (speed * (s 0 + t 0)) (inclusion p) = _
    rw [mul_add, rotation_add]
    rfl)
  period z p := Subtype.ext (by
    change rotation (speed * (z 0 : ℝ)) (inclusion p) = _
    rw [show speed * (z 0 : ℝ) = (((2 * z 0 : ℤ) : ℝ) * (2 * Real.pi)) by
      push_cast
      unfold speed
      ring]
    exact rotation_period _ _)
  smoothAct := smooth_act
  preservesForm := preserves_area
  moment := sphereMoment
  smoothMoment := contMDiff_pi_space.mpr fun _ =>
    (coordinate 2).contMDiff.comp smooth_inclusion
  invariantMoment _ _ := funext fun _ => rfl
  generates := sphere_generates

def line : ℝ →ₗ[ℝ] Lie 1 where
  toFun r := fun _ => r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem one_coord (q : Lie 1) : line (q 0) = q := by
  funext i
  rw [Subsingleton.elim i (0 : Fin 1)]
  rfl

def interval (a b : ℝ) : Set (Lie 1) := {p | p 0 ∈ Icc a b}

theorem line_image_interval (a b : ℝ) : line '' Icc a b = interval a b := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro h
    exact ⟨p 0, h, one_coord p⟩

theorem sphere_height_mem (p : Sphere) : height p ∈ Icc (-1 : ℝ) 1 := by
  have hp := sphere_eq p
  have h0 := sq_nonneg (inclusion p 0)
  have h1 := sq_nonneg (inclusion p 1)
  change -1 ≤ inclusion p 2 ∧ inclusion p 2 ≤ 1
  constructor <;> nlinarith

theorem height_surj_interval {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) : ∃ p : Sphere, height p = r := by
  have hleft : 0 ≤ r + 1 := by linarith [hr.1]
  have hright : 0 ≤ 1 - r := by linarith [hr.2]
  have h : 0 ≤ 1 - r ^ 2 := by nlinarith [mul_nonneg hleft hright]
  refine ⟨⟨vec (Real.sqrt (1 - r ^ 2)) 0 r, mem_sphere_of_sq ?_⟩, rfl⟩
  simp only [vec_zero, vec_one, vec_two, Real.sq_sqrt h]
  ring

theorem moment_image : range sphereAction.moment = interval (-1) 1 := by
  change range sphereMoment = _
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact sphere_height_mem x
  · intro hp
    obtain ⟨x, hx⟩ := height_surj_interval hp
    exact ⟨x, show line (height x) = p by rw [hx, one_coord]⟩

theorem moment_polytope :
    ∃ s : Finset (Lie 1), range sphereAction.moment = convexHull ℝ (s : Set (Lie 1)) := by
  classical
  refine ⟨{line (-1), line 1}, ?_⟩
  rw [moment_image, ← line_image_interval, ← segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1),
    ← convexHull_pair, LinearMap.image_convexHull]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]

def latticeOne : Lattice 1 := 1

theorem primitive_one : Primitive latticeOne := by
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congrFun h (0 : Fin 1)
    norm_num [latticeOne] at h0
  · intro m η hm he
    have h0 := congrFun he (0 : Fin 1)
    change (1 : ℤ) = m * η 0 at h0
    have hd : m ∣ 1 := ⟨η 0, h0⟩
    have hu : m = 1 := Int.eq_one_of_dvd_one (by omega) hd
    omega

theorem pairing_one (q : Lie 1) : pairing q (toLie latticeOne) = q 0 := by
  simp [pairing, toLie, latticeOne, Fin.sum_univ_one]

theorem level_eq_height :
    (fun p => pairing (sphereAction.moment p) (toLie latticeOne)) = height := by
  funext p
  exact pairing_one _

theorem regular_interior {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    IsRegular sphereManifold (fun p => pairing (sphereAction.moment p) (toLie latticeOne)) r := by
  rw [level_eq_height]
  intro (p : Sphere) hp
  let a := inclusion p
  let w := vec (-(a 2) * a 0) (-(a 2) * a 1) (1 - a 2 ^ 2)
  have hw : w ∈ (tangentInclusion p).range := by
    apply (mem_tangent_iff p w).mpr
    change a 0 * w 0 + a 1 * w 1 + a 2 * w 2 = 0
    simp only [w, vec_zero, vec_one, vec_two]
    linear_combination -(a 2) * sphere_eq p
  obtain ⟨v, hv⟩ := hw
  change Function.Surjective (mvfderiv (Model 2) height p)
  have hl : mvfderiv (Model 2) height p v = 1 - r ^ 2 := by
    rw [height_derivative]
    exact (congrArg (fun x : E => x 2) hv).trans (by change 1 - height p ^ 2 = _; rw [hp])
  have hleft : 0 < r + 1 := by linarith [hr.1]
  have hright : 0 < 1 - r := by linarith [hr.2]
  have hpos : 0 < 1 - r ^ 2 := by nlinarith [mul_pos hleft hright]
  intro y
  refine ⟨((y : ℝ) / (1 - r ^ 2)) • v, ?_⟩
  change mvfderiv (Model 2) height p (((y : ℝ) / (1 - r ^ 2)) • v) = (y : ℝ)
  rw [map_smul, hl]
  exact div_mul_cancel₀ _ hpos.ne'

theorem not_free_interior {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    ¬ FreeOnLevel sphereAction latticeOne r := by
  intro h
  obtain ⟨p, hp⟩ := height_surj_interval ⟨hr.1.le, hr.2.le⟩
  have hf : actSphere ((1 / 2 : ℝ) • toLie latticeOne) p = p := by
    apply Subtype.ext
    change rotation (speed * (((1 / 2 : ℝ) • toLie latticeOne) 0)) (inclusion p) = _
    rw [show speed * (((1 / 2 : ℝ) • toLie latticeOne) 0) =
      ((1 : ℤ) : ℝ) * (2 * Real.pi) by
        norm_num [speed, Pi.smul_apply, smul_eq_mul, toLie, latticeOne]
        <;> ring]
    exact rotation_period _ _
  obtain ⟨m, hm⟩ := h p ((pairing_one _).trans hp) (1 / 2) hf
  have hh : (2 : ℤ) * m = 1 := by
    exact_mod_cast (show (2 : ℝ) * (m : ℝ) = 1 by linarith)
  omega

def unitBasis : Module.Basis (Fin 1) ℤ (Lattice 1) := Pi.basisFun ℤ (Fin 1)

def negBasis : Module.Basis (Fin 1) ℤ (Lattice 1) :=
  unitBasis.unitsSMul (fun _ => -1)

theorem unitBasis_coord : unitBasis 0 0 = 1 := by
  simp [unitBasis, Pi.basisFun_apply]

theorem negBasis_coord : negBasis 0 0 = -1 := by
  simp [negBasis, Module.Basis.unitsSMul_apply, unitBasis_coord]

set_option maxHeartbeats 400000 in
theorem interval_smooth {a b : ℝ} (hab : a < b) : SmoothPolytope (interval a b) := by
  intro p hp
  change a ≤ p 0 ∧ p 0 ≤ b at hp
  have ha : line a ∈ interval a b := ⟨le_rfl, hab.le⟩
  have hb : line b ∈ interval a b := ⟨hab.le, le_rfl⟩
  let basis := if p 0 = a then negBasis else unitBasis
  refine ⟨basis, ?_⟩
  intro F hF hFne hD hpF
  obtain ⟨l, hl⟩ := hF hFne
  have hlin (q : Lie 1) : l q = q 0 * l (line 1) := by
    have he : q = (q 0) • line 1 := by
      calc
        q = line (q 0) := (one_coord q).symm
        _ = (q 0) • line 1 := by simp [← map_smul]
    conv_lhs => rw [he]
    rw [map_smul, smul_eq_mul]
  have hc : l (line 1) ≠ 0 := by
    intro hc
    have he : F = interval a b := by
      rw [hl]
      have hz (q : Lie 1) : l q = 0 := by rw [hlin q, hc, mul_zero]
      ext q
      simp [hz]
    rw [he] at hD
    omega
  have hm : ∀ r ∈ interval a b, l r ≤ l p := (hl ▸ hpF).2
  refine ⟨0, ?_⟩
  rw [hl]
  ext q
  simp only [mem_setOf_eq, pairing, Fin.sum_univ_one]
  have heq : (∀ r ∈ interval a b, l r ≤ l q) ↔
      (∀ r ∈ interval a b, r 0 * l (line 1) ≤ q 0 * l (line 1)) := by
    constructor <;> intro h r hr
    · rw [← hlin r, ← hlin q]
      exact h r hr
    · rw [hlin r, hlin q]
      exact h r hr
  rw [heq]
  by_cases hpa : p 0 = a
  · have hc' : l (line 1) < 0 := by
      have h := hm (line b) hb
      rw [hlin (line b), hlin p, hpa] at h
      change b * l (line 1) ≤ a * l (line 1) at h
      rcases lt_or_gt_of_ne hc with h' | h'
      · exact h'
      · nlinarith [mul_pos (sub_pos.mpr hab) h']
    simp only [basis, if_pos hpa, toLie, negBasis_coord, Int.cast_neg, Int.cast_one]
    simp [(mul_le_mul_right_of_neg hc'), mul_neg_one]
  · have hc' : 0 < l (line 1) := by
      have h := hm (line a) ha
      rw [hlin (line a), hlin p] at h
      change a * l (line 1) ≤ p 0 * l (line 1) at h
      rcases lt_or_gt_of_ne hc with h' | h'
      · have hlt : a < p 0 := lt_of_le_of_ne hp.1 (Ne.symm hpa)
        nlinarith [mul_pos (sub_pos.mpr hlt) (neg_pos.mpr h')]
      · exact h'
    simp only [basis, if_neg hpa, toLie, unitBasis_coord, Int.cast_one]
    simp [(mul_le_mul_iff_left₀ hc'), mul_one]

theorem smooth_cuts {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    SmoothPolytope (upperCut (range sphereAction.moment) latticeOne r) ∧
      SmoothPolytope (lowerCut (range sphereAction.moment) latticeOne r) := by
  have hu : upperCut (range sphereAction.moment) latticeOne r = interval r 1 := by
    rw [moment_image]
    ext p
    simp only [upperCut, interval, mem_setOf_eq, mem_Icc, pairing_one]
    constructor
    · exact fun h => ⟨h.2, h.1.2⟩
    · exact fun h => ⟨⟨hr.1.le.trans h.1, h.2⟩, h.1⟩
  have hl : lowerCut (range sphereAction.moment) latticeOne r = interval (-1) r := by
    rw [moment_image]
    ext p
    simp only [lowerCut, interval, mem_setOf_eq, mem_Icc, pairing_one]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, h.2.trans hr.2.le⟩, h.2⟩
  rw [hu, hl]
  exact ⟨interval_smooth hr.2, interval_smooth hr.1⟩

end

end OMA.P_mo_172158

open OMA.P_mo_172158 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172158.main) := by
  intro h
  have hcompact : CompactSpace sphereManifold.Point := inferInstanceAs (CompactSpace Sphere)
  obtain ⟨U, _, hd, hU⟩ := h 1 1 sphereManifold hcompact sphereAction latticeOne primitive_one moment_polytope
  obtain ⟨r, hrU, hr⟩ := hd.exists_mem_open isOpen_Ioo
    (Set.nonempty_Ioo.mpr (by norm_num : (-1 : ℝ) < 1))
  exact not_free_interior hr ((hU r hrU (regular_interior hr)).mpr (smooth_cuts hr))
