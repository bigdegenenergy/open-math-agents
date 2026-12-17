import OMAStatements.S_mo_72587

open OMA.S_mo_72587
open scoped ContDiff

namespace OMA.P_mo_72587

private noncomputable def mul (p q : Plane) : Plane :=
  (p.1 + q.1, p.2 + Real.exp p.1 * q.2)

private noncomputable def inv (p : Plane) : Plane :=
  (-p.1, -(Real.exp (-p.1) * p.2))

private theorem exp_cancel (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private noncomputable def affine : PlaneLieGroup where
  mul := mul
  inv := inv
  one := (0, 0)
  assoc p q r := by
    apply Prod.ext
    · simp [mul, add_assoc]
    · simp only [mul, Real.exp_add]
      ring
  one_mul p := by simp [mul]
  mul_one p := by simp [mul]
  inv_mul p := by simp [mul, inv]
  mul_inv p := by
    apply Prod.ext
    · simp [mul, inv]
    · change p.2 + Real.exp p.1 * -(Real.exp (-p.1) * p.2) = 0
      rw [mul_neg, ← mul_assoc, exp_cancel, one_mul, add_neg_cancel]
  smooth_mul :=
    (contDiff_fst.fst.add contDiff_snd.fst).prodMk
      (contDiff_fst.snd.add (contDiff_fst.fst.exp.mul contDiff_snd.snd))
  smooth_inv :=
    contDiff_fst.neg.prodMk (contDiff_fst.neg.exp.mul contDiff_snd).neg

private theorem leftDerivative (p q : Plane) :
    fderiv ℝ (affine.mul p) q =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (Real.exp p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := q)
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q)
  exact ((dx.const_add p.1).prodMk ((dy.const_mul (Real.exp p.1)).const_add p.2)).fderiv

private theorem rightDerivative (p q : Plane) :
    fderiv ℝ (fun r => affine.mul r q) p =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ +
          q.2 • (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  exact ((dx.add_const q.1).prodMk (dy.add (dx.exp.mul_const q.2))).fderiv

private noncomputable def bivector : MultiplicativeBivector affine where
  coeff := Prod.snd
  smooth_coeff := contDiff_snd
  multiplicative p q := by
    rw [leftDerivative, rightDerivative]
    simp [affine, mul, determinant, e₁, e₂, add_comm]

private noncomputable def form : OneForm :=
  fun p => Real.exp (-p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem invariantForm : SmoothLeftInvariant affine form := by
  have hs : ContDiff ℝ ∞ (fun p : Plane => Real.exp (-p.1)) := contDiff_fst.neg.exp
  refine ⟨?_, ?_, ?_⟩
  · simpa [form, e₁] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Plane => (0 : ℝ)))
  · simpa [form, e₂] using hs
  · intro p q v
    rw [leftDerivative]
    change Real.exp (-(p.1 + q.1)) * (Real.exp p.1 * v.2) = Real.exp (-q.1) * v.2
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring

private theorem field_eq (p : Plane) :
    sharp (bivector.coeff p) (form p) = (-p.2 * Real.exp (-p.1), 0) := by
  simp [sharp, bivector, form, e₁, e₂]

private theorem no_complete : ¬ Complete (fun p => sharp (bivector.coeff p) (form p)) := by
  intro h
  obtain ⟨c, hc₀, hc⟩ := h (0, 1)
  have velocity (t : ℝ) :
      HasDerivAt c (-(c t).2 * Real.exp (-(c t).1), 0) t := by
    simpa only [field_eq] using hc t
  have dy (t : ℝ) : HasDerivAt (fun s => (c s).2) 0 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (velocity t)
  have y (t : ℝ) : (c t).2 = 1 := by
    calc
      (c t).2 = (c 0).2 :=
        is_const_of_deriv_eq_zero (fun s => (dy s).differentiableAt)
          (fun s => (dy s).deriv) t 0
      _ = 1 := by rw [hc₀]
  have dx (t : ℝ) : HasDerivAt (fun s => (c s).1) (-Real.exp (-(c t).1)) t := by
    have d := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (velocity t)
    change HasDerivAt (fun s => (c s).1) (-(c t).2 * Real.exp (-(c t).1)) t at d
    simpa [y] using d
  have de (t : ℝ) : HasDerivAt (fun s => Real.exp ((c s).1) + s) 0 t := by
    have d := (dx t).exp.add (hasDerivAt_id t)
    change HasDerivAt (fun s => Real.exp ((c s).1) + s)
      (Real.exp ((c t).1) * -Real.exp (-(c t).1) + 1) t at d
    simpa [mul_neg, exp_cancel] using d
  have at_one : Real.exp ((c 1).1) + 1 = 1 := by
    calc
      Real.exp ((c 1).1) + 1 = Real.exp ((c 0).1) + 0 :=
        is_const_of_deriv_eq_zero (fun s => (de s).differentiableAt)
          (fun s => (de s).deriv) 1 0
      _ = 1 := by simp [hc₀]
  linarith [Real.exp_pos ((c 1).1)]

private theorem no_hamiltonian :
    ¬ Hamiltonian bivector (fun p => sharp (bivector.coeff p) (form p)) := by
  rintro ⟨H, hs, hfield⟩
  have hd : Differentiable ℝ H := hs.differentiable (by simp)
  have parts (x y : ℝ) (hy : y ≠ 0) :
      fderiv ℝ H (x, y) e₁ = 0 ∧ fderiv ℝ H (x, y) e₂ = Real.exp (-x) := by
    have h := hfield (x, y)
    simp only [field_eq] at h
    have h₁ := congrArg Prod.snd h
    have h₂ := congrArg Prod.fst h
    change y * fderiv ℝ H (x, y) e₁ = 0 at h₁
    change -y * fderiv ℝ H (x, y) e₂ = -y * Real.exp (-x) at h₂
    exact ⟨(mul_eq_zero.mp h₁).resolve_left hy, mul_left_cancel₀ (neg_ne_zero.mpr hy) h₂⟩
  have dx (x y : ℝ) (hy : y ≠ 0) : HasDerivAt (fun t => H (t, y)) 0 x := by
    have d := (hd (x, y)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
    change HasDerivAt (fun t => H (t, y)) (fderiv ℝ H (x, y) e₁) x at d
    rwa [(parts x y hy).1] at d
  have dy (x : ℝ) : HasDerivAt (fun t => H (x, t)) (Real.exp (-x)) 1 := by
    have d := (hd (x, 1)).hasFDerivAt.comp_hasDerivAt 1
      ((hasDerivAt_const (1 : ℝ) x).prodMk (hasDerivAt_id (1 : ℝ)))
    change HasDerivAt (fun t => H (x, t)) (fderiv ℝ H (x, 1) e₂) 1 at d
    rwa [(parts x 1 one_ne_zero).2] at d
  have heq : (fun t => H (0, t)) =ᶠ[nhds (1 : ℝ)] (fun t => H (1, t)) := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with y hy
    exact is_const_of_deriv_eq_zero (fun x => (dx x y hy).differentiableAt)
      (fun x => (dx x y hy).deriv) 0 1
  have clash : Real.exp (-0) = Real.exp (-1) :=
    ((dy 0).congr_of_eventuallyEq heq.symm).unique (dy 1)
  exact (ne_of_gt (Real.exp_lt_exp.mpr (by norm_num : -(1 : ℝ) < -0))) clash

end OMA.P_mo_72587

open OMA.P_mo_72587 in
theorem OMA.solution : type_of% @OMA.S_mo_72587.main :=
  ⟨affine, bivector, form, invariantForm, no_complete, no_hamiltonian⟩
