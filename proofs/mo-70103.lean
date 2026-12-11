import OMAStatements.S_mo_70103

open OMA.S_mo_70103

namespace OMA.P_mo_70103

def bend (s : ℝ) (p : Space) : Space := (p.1, p.2.1 + s * |p.1|, p.2.2)

noncomputable def rad (p : Space) : ℝ := (Real.sqrt (squaredLength p))⁻¹

noncomputable def point (p : Space) : Space := rad p • p

lemma length_scale (r : ℝ) (p : Space) :
    squaredLength (r • p) = r ^ 2 * squaredLength p := by
  simp only [squaredLength, Prod.smul_def, smul_eq_mul]
  ring

lemma length_pos {p : Space} (hp : p ≠ 0) : 0 < squaredLength p := by
  by_contra! h
  unfold squaredLength at h
  apply hp
  have hx : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
  have hy : p.2.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
  have hz : p.2.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
  exact Prod.ext hx (Prod.ext hy hz)

lemma rad_pos {p : Space} (hp : p ≠ 0) : 0 < rad p :=
  inv_pos.mpr (Real.sqrt_pos.mpr (length_pos hp))

lemma point_mem {p : Space} (hp : p ≠ 0) : point p ∈ sphere := by
  change squaredLength (rad p • p) = 1
  rw [length_scale, rad]
  have hn := (Real.sqrt_pos.mpr (length_pos hp)).ne'
  field_simp <;> nlinarith only [Real.sq_sqrt (length_pos hp).le]

lemma bend_back (s : ℝ) (p : Space) : bend (-s) (bend s p) = p := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  swap
  · rfl
  change p.2.1 + s * |p.1| + -s * |p.1| = p.2.1
  ring

lemma bend_ne (s : ℝ) {p : Space} (hp : p ≠ 0) : bend s p ≠ 0 := by
  intro h
  apply hp
  rw [← bend_back s p, h]
  simp [bend]

lemma bend_scale (s r : ℝ) (p : Space) (hr : 0 ≤ r) :
    bend s (r • p) = r • bend s p := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  swap
  · rfl
  simp only [bend, Prod.smul_def, smul_eq_mul, abs_mul, abs_of_nonneg hr]
  ring

lemma sphere_ne (p : sphere) : (p : Space) ≠ 0 := by
  have hp : squaredLength p = 1 := p.property
  intro h
  rw [h] at hp
  norm_num [squaredLength] at hp

noncomputable def bendSphere (s : ℝ) (p : sphere) : sphere :=
  ⟨point (bend s p), point_mem (bend_ne s (sphere_ne p))⟩

lemma bendSphere_back (s : ℝ) (p : sphere) :
    bendSphere (-s) (bendSphere s p) = p := by
  have hr := rad_pos (bend_ne s (sphere_ne p))
  have hp : squaredLength p = 1 := p.property
  apply Subtype.ext
  change point (bend (-s) (rad (bend s p) • (bend s p))) = (p : Space)
  rw [bend_scale _ _ _ hr.le, bend_back]
  unfold point
  rw [smul_smul]
  change ((Real.sqrt (squaredLength (rad (bend s p) • (p : Space))))⁻¹ *
    rad (bend s p)) • (p : Space) = (p : Space)
  rw [length_scale, hp, mul_one, Real.sqrt_sq hr.le]
  rw [inv_mul_cancel₀ hr.ne', one_smul]

lemma continuous_bendSphere (s : ℝ) : Continuous (bendSphere s) := by
  apply Continuous.subtype_mk
  have hb : Continuous (fun p : sphere ↦ bend s p) := by
    unfold bend
    fun_prop
  have hl : Continuous (fun p : sphere ↦ squaredLength (bend s p)) := by
    unfold squaredLength
    fun_prop
  have hr : Continuous (fun p : sphere ↦ rad (bend s p)) :=
    (Real.continuous_sqrt.comp hl).inv₀ fun p ↦
      (Real.sqrt_pos.mpr (length_pos (bend_ne s (sphere_ne p)))).ne'
  exact hr.smul hb

noncomputable def exampleHomeo : sphere ≃ₜ sphere where
  toFun := bendSphere 1
  invFun := bendSphere (-1)
  left_inv := bendSphere_back 1
  right_inv := by
    intro p
    simpa only [neg_neg] using bendSphere_back (-1) p
  continuous_toFun := continuous_bendSphere 1
  continuous_invFun := continuous_bendSphere (-1)

def line (t : ℝ) : Space := (t, 0, 1)

lemma line_ne (t : ℝ) : line t ≠ 0 := by
  intro h
  have h' := congrArg (fun p : Space ↦ p.2.2) h
  norm_num [line] at h'

noncomputable def curve (t : ℝ) : Space := point (line t)

lemma curve_diff : DifferentiableAt ℝ curve 0 := by
  have hl : DifferentiableAt ℝ (fun t ↦ squaredLength (line t)) 0 := by
    unfold squaredLength line
    fun_prop
  have hp := length_pos (line_ne 0)
  have hr : DifferentiableAt ℝ (fun t ↦ rad (line t)) 0 :=
    (hl.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'
  have hc : DifferentiableAt ℝ line 0 := by unfold line; fun_prop
  exact hr.smul hc

lemma curve_output (t : ℝ) :
    let q := point (bend 1 (curve t))
    q.2.2 ≠ 0 ∧ q.2.1 / q.2.2 = |t| := by
  have ha := rad_pos (line_ne t)
  have hc : curve t ≠ 0 := sphere_ne ⟨curve t, point_mem (line_ne t)⟩
  have hb := rad_pos (bend_ne 1 hc)
  change rad (bend 1 (curve t)) * (rad (line t) * 1) ≠ 0 ∧
    (rad (bend 1 (curve t)) * (rad (line t) * 0 + 1 * |rad (line t) * t|)) /
      (rad (bend 1 (curve t)) * (rad (line t) * 1)) = |t|
  simp only [mul_one, mul_zero, zero_add, one_mul, abs_mul, abs_of_pos ha]
  exact ⟨mul_ne_zero hb.ne' ha.ne', by field_simp⟩

end OMA.P_mo_70103

open OMA.P_mo_70103

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_70103.main) := by
  intro h
  obtain ⟨F, G, hF, _, _, _, _, _, hExt⟩ := h exampleHomeo
  have hBall (t : ℝ) : curve t ∈ ball := (point_mem (line_ne t) : curve t ∈ sphere).le
  have hd : DifferentiableAt ℝ (fun t ↦ F (curve t)) 0 := by
    have hf := (hF.differentiableOn (by simp)) (curve 0) (hBall 0)
    simpa only [differentiableWithinAt_univ, Function.comp_def] using
      hf.comp (s := Set.univ) 0 curve_diff.differentiableWithinAt (fun t _ ↦ hBall t)
  have he (t : ℝ) : F (curve t) = point (bend 1 (curve t)) :=
    hExt ⟨curve t, point_mem (line_ne t)⟩
  have hn : (F (curve 0)).2.2 ≠ 0 := he 0 ▸ (curve_output 0).1
  have hratio := hd.snd.fst.div hd.snd.snd hn
  have habs : (fun t ↦ (F (curve t)).2.1 / (F (curve t)).2.2) = (abs : ℝ → ℝ) := by
    funext t
    rw [he t]
    exact (curve_output t).2
  exact not_differentiableAt_abs_zero (habs ▸ hratio)
