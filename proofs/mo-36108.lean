import OMAStatements.S_mo_36108

open OMA.S_mo_36108
open scoped InnerProductSpace Topology

namespace OMA.P_mo_36108

noncomputable section

def basis {n : ℕ} (i : Fin (n + 1)) : Euc n :=
  EuclideanSpace.single i 1

lemma norm_basis {n : ℕ} (i : Fin (n + 1)) : ‖basis (n := n) i‖ = 1 := by
  simp [basis]

lemma inner_basis {n : ℕ} (i : Fin (n + 1)) (x : Euc n) :
    ⟪basis i, x⟫_ℝ = x i := by
  simp [basis, EuclideanSpace.inner_single_left]

def plane (a b : ℝ) : Euc 2 :=
  a • basis 0 + b • basis 1

lemma norm_plane_sq (a b : ℝ) : ‖plane a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [plane, basis]

def curve (t : ℝ) : Euc 2 :=
  plane (Real.cos t) (Real.sin t)

lemma norm_curve (t : ℝ) : ‖curve t‖ = 1 := by
  have hs : ‖curve t‖ ^ 2 = 1 := by
    rw [curve, norm_plane_sq, add_comm, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (curve t)]

lemma contDiff_curve : ContDiff ℝ 1 curve := by
  exact (Real.contDiff_cos.smul contDiff_const).add
    (Real.contDiff_sin.smul contDiff_const)

def coord : Euc 3 →L[ℝ] ℝ := EuclideanSpace.proj 0

def angle (x : Euc 3) : ℝ := coord x / 4 + coord x ^ 3 / 12

lemma contDiff_angle : ContDiff ℝ 1 angle := by
  exact (coord.contDiff.div_const 4).add ((coord.contDiff.pow 3).div_const 12)

def extension (x : Euc 3) : Euc 2 := curve (angle x)

lemma contDiff_extension : ContDiff ℝ 1 extension :=
  contDiff_curve.comp contDiff_angle

lemma extension_mem (x : Euc 3) : extension x ∈ (Metric.sphere (0 : Euc 2) 1) := by
  simpa [extension] using norm_curve (angle x)

def arcMap : SphereMap 3 2 :=
  ⟨fun x => ⟨extension x, extension_mem x⟩,
    (contDiff_extension.continuous.comp continuous_subtype_val).subtype_mk
      (fun x : Sphere 3 => extension_mem x)⟩

lemma isExtension : IsDiskExtension arcMap extension :=
  ⟨contDiff_extension.contDiffOn, fun x _ => extension_mem x, fun _ => rfl⟩

lemma angle_deriv (x : Euc 3) :
    HasFDerivAt angle (((1 + coord x ^ 2) / 4) • coord) x := by
  have d : HasFDerivAt (fun z => coord z) coord x := coord.hasFDerivAt
  have h := (d.const_smul (1 / 4 : ℝ)).add ((d.pow 3).const_smul (1 / 12 : ℝ))
  have hf : (fun z => (1 / 4 : ℝ) • coord z) +
      (fun z => (1 / 12 : ℝ) • (coord z ^ 3)) = angle := by
    funext z
    change 1 / 4 * coord z + 1 / 12 * coord z ^ 3 = _
    unfold angle
    ring
  change HasFDerivAt ((fun z => (1 / 4 : ℝ) • coord z) +
    (fun z => (1 / 12 : ℝ) • coord z ^ 3)) _ x at h
  rw [hf] at h
  apply h.congr_fderiv
  ext v
  simp [div_eq_mul_inv]
  ring

def velocity (t : ℝ) : Euc 2 := plane (-Real.sin t) (Real.cos t)

lemma norm_velocity (t : ℝ) : ‖velocity t‖ = 1 := by
  have hs : ‖velocity t‖ ^ 2 = 1 := by
    rw [velocity, norm_plane_sq, neg_sq, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (velocity t)]

lemma curve_deriv (t : ℝ) :
    HasFDerivAt curve ((ContinuousLinearMap.id ℝ ℝ).smulRight (velocity t)) t := by
  have d := (hasFDerivAt_id t).cos.smul_const (basis (n := 2) 0)
  have d' := (hasFDerivAt_id t).sin.smul_const (basis (n := 2) 1)
  have h : HasFDerivAt curve _ t := d.add d'
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro r
  simp [velocity, plane, smul_add, smul_smul, mul_comm]

lemma tangent_bound (x v : Euc 3) (hx : ‖x‖ = 1) (hv : ⟪x, v⟫_ℝ = 0) :
    |((1 + coord x ^ 2) / 4) * coord v| ≤ (3 / 10 : ℝ) * ‖v‖ := by
  let c : Euc 3 := basis 0 - coord x • x
  have hinner : ⟪c, v⟫_ℝ = coord v := by
    simp [c, inner_sub_left, real_inner_smul_left, inner_basis, hv, coord]
  have hc : ‖c‖ ^ 2 = 1 - coord x ^ 2 := by
    simp only [c, norm_sub_sq_real, norm_basis, one_pow, real_inner_smul_right,
      inner_basis, norm_smul, hx, mul_one, Real.norm_eq_abs, sq_abs]
    change 1 - 2 * (coord x * coord x) + coord x ^ 2 = _
    ring
  have hcoord : |coord v| ^ 2 ≤ (1 - coord x ^ 2) * ‖v‖ ^ 2 := by
    calc
      |coord v| ^ 2 ≤ (‖c‖ * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (by simpa [hinner] using abs_real_inner_le_norm c v) 2
      _ = (1 - coord x ^ 2) * ‖v‖ ^ 2 := by rw [mul_pow, hc]
  have hpoly : (1 + coord x ^ 2) ^ 2 * (1 - coord x ^ 2) ≤ 5 / 4 := by
    nlinarith [sq_nonneg (coord x ^ 2 - 1 / 2), pow_nonneg (sq_nonneg (coord x)) 3]
  have hnonneg : 0 ≤ (1 + coord x ^ 2) / 4 := by positivity
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [abs_mul, abs_of_nonneg hnonneg, mul_pow]
  calc
    _ ≤ (((1 + coord x ^ 2) / 4) ^ 2) * ((1 - coord x ^ 2) * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcoord (sq_nonneg _)
    _ = ((1 + coord x ^ 2) ^ 2 * (1 - coord x ^ 2)) / 16 * ‖v‖ ^ 2 := by ring
    _ ≤ (5 / 4 / 16) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpoly (by norm_num)) (sq_nonneg _)
    _ ≤ ((3 / 10 : ℝ) * ‖v‖) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

lemma smallBoundary : SphereBound arcMap (3 / 10) := by
  refine ⟨by norm_num, extension, fun _ => rfl, contDiff_extension.contDiffOn, ?_⟩
  intro x
  refine ⟨_, ((curve_deriv (angle x)).comp (x : Euc 3) (angle_deriv x)).hasFDerivWithinAt, ?_⟩
  intro v hv
  simpa [ContinuousLinearMap.smulRight_apply, norm_smul, norm_velocity, Real.norm_eq_abs, abs_div]
    using tangent_bound x v (norm_eq_of_mem_sphere x) hv

def pole : Sphere 3 :=
  ⟨basis 0, by simp [norm_basis]⟩

def opposite : Sphere 3 :=
  ⟨-basis 0, by simp [norm_basis]⟩

lemma coordinate_le_norm (v : Euc 2) : |v 1| ≤ ‖v‖ := by
  simpa only [inner_basis, norm_basis, one_mul] using
    abs_real_inner_le_norm (basis 1) v

lemma norm_gap (H : Euc 3 → Euc 2) (hH : IsDiskExtension arcMap H) :
    (3 / 5 : ℝ) < ‖H pole - H opposite‖ := by
  have hp : angle (pole : Euc 3) = 1 / 3 := by
    norm_num [angle, pole, coord, basis, PiLp.single_apply]
  have hm : angle (opposite : Euc 3) = -(1 / 3) := by
    norm_num [angle, opposite, coord, basis, PiLp.single_apply]
  have hval : (H pole - H opposite) 1 = 2 * Real.sin (1 / 3) := by
    rw [hH.2.2 pole, hH.2.2 opposite]
    change (extension pole - extension opposite) 1 = _
    simp [extension, hp, hm, curve, plane, basis]
    ring
  have hs := Real.sin_gt_sub_cube (x := (1 / 3 : ℝ)) (by norm_num)
  calc
    (3 / 5 : ℝ) < 2 * Real.sin (1 / 3) := by linarith
    _ ≤ |(H pole - H opposite) 1| := by rw [hval]; exact le_abs_self _
    _ ≤ ‖H pole - H opposite‖ := coordinate_le_norm _

lemma largeFilling (H : Euc 3 → Euc 2) (hH : IsDiskExtension arcMap H) :
    ¬ DiskBound H (3 / 10) := by
  intro h
  have hp : (pole : Euc 3) ∈ disk 3 := Metric.sphere_subset_closedBall pole.property
  have hm : (opposite : Euc 3) ∈ disk 3 := Metric.sphere_subset_closedBall opposite.property
  have hd : ‖(pole : Euc 3) - opposite‖ ≤ 2 := by
    calc
      _ ≤ ‖(pole : Euc 3)‖ + ‖(opposite : Euc 3)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [pole, opposite, norm_basis]
  have hdiff := hH.1.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hconv : Convex ℝ (disk 3) := convex_closedBall _ _
  have hu := hconv.norm_image_sub_le_of_norm_fderivWithin_le hdiff h hm hp
  have : ‖H pole - H opposite‖ ≤ 3 / 5 := by linarith
  exact (not_lt_of_ge this) (norm_gap H hH)

lemma class_bound : classStretch arcMap ≤ 3 / 10 := by
  apply csInf_le
  · exact ⟨0, fun _ ⟨_, _, h⟩ => h.1⟩
  · exact ⟨arcMap, ContinuousMap.Homotopic.refl _, smallBoundary⟩

lemma first_power : IsMultiple 1 arcMap arcMap := by
  refine ⟨pole, rfl, ?_⟩
  intro q hs hfib hq
  exact (pow_one (M := HomotopyGroup.Pi 3 (Sphere 2) (arcMap pole))
    ⟦loopOf arcMap q pole hq⟧).symm

end

end OMA.P_mo_36108

open OMA.P_mo_36108 in
theorem OMA.solution : type_of% @OMA.S_mo_36108.main := by
  refine ⟨3, 2, 1, by norm_num, by norm_num, arcMap, arcMap,
    ⟨3 / 10, smallBoundary⟩, first_power, ⟨extension, isExtension⟩, ?_⟩
  intro H hH h
  apply largeFilling H hH
  intro x hx
  exact (h x hx).trans (by simpa using class_bound)
