import OMAStatements.S_mo_185382

open OMA.S_mo_185382
open MeasureTheory Set Real


private def rho (p : ℝ × ℝ) := p.1 ^ 2 + p.2 ^ 2
private def F (a b : ℝ) (p : ℝ × ℝ) := a * (1 - rho p)^2 + b

private theorem df (a b : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (F a b) (((a * (2 * (1 - rho p))) •
      (-((2*p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2*p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)))) p := by
  have h := (((hasFDerivAt_const (c := (1:ℝ)) p).sub
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2))).pow 2).const_mul a
  have h' := h.add_const b
  refine (h'.congr_fderiv ?_).congr_of_eventuallyEq ?_
  · apply ContinuousLinearMap.ext
    intro q
    simp [rho] <;> ring
  · apply Filter.Eventually.of_forall
    intro q
    rfl


private theorem neuf (a b : ℝ) : NeumannC2 (F a b) := by
  constructor
  · unfold F rho
    fun_prop
  · intro p hp
    rw [(df a b p).fderiv]
    have h : rho p = 1 := hp
    simp [h]

private theorem lapf (a b : ℝ) (p : ℝ × ℝ) :
    laplacian (F a b) p = a * (16 * rho p - 8) := by
  have hd (y x : ℝ) : deriv (fun t => F a b (t,y)) x =
      -4*a*x*(1-x^2-y^2) := by
    unfold F rho
    convert (((((hasDerivAt_id x).pow 2).add_const (y^2)).const_sub 1).pow 2 |>.const_mul a |>.add_const b).deriv using 1 <;> try simp [id] <;> try ring
  have he (x y : ℝ) : deriv (fun t => F a b (x,t)) y =
      -4*a*y*(1-x^2-y^2) := by
    convert hd x y using 1 <;> try ring
    congr 1
    funext t
    unfold F rho
    ring
  unfold laplacian
  simp_rw [hd, he]
  have h1 : HasDerivAt (fun x => -4*a*x*(1-x^2-p.2^2))
      ((-4*a)*(1-p.1^2-p.2^2) + (-4*a*p.1)*(-2*p.1)) p.1 := by
    have h := ((hasDerivAt_id p.1).const_mul (-4*a)).mul
      ((((hasDerivAt_id p.1).pow 2).const_sub 1).sub_const (p.2^2))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp [id, Pi.pow_apply] <;> ring
    · apply Filter.Eventually.of_forall
      intro t
      rfl
  have h2 : HasDerivAt (fun y => -4*a*y*(1-p.1^2-y^2))
      ((-4*a)*(1-p.1^2-p.2^2) + (-4*a*p.2)*(-2*p.2)) p.2 := by
    have h := ((hasDerivAt_id p.2).const_mul (-4*a)).mul
      (((hasDerivAt_id p.2).pow 2).const_sub (1-p.1^2))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp [id, Pi.pow_apply] <;> ring
    · apply Filter.Eventually.of_forall
      intro t
      rfl
  rw [h1.deriv, h2.deriv]
  unfold rho
  ring

private theorem radial (g : ℝ → ℝ) :
    (∫ p in openUnitDisk, g (rho p)) =
      (∫ r in Ioo (0:ℝ) 1, r * g (r^2)) * (∫ t in Ioo (-π) π, (1:ℝ)) := by
  have ho : IsOpen openUnitDisk := isOpen_lt (by unfold rho; fun_prop : Continuous rho) continuous_const
  rw [← integral_indicator ho.measurableSet, ← integral_comp_polarCoord_symm]
  have hr (p : ℝ × ℝ) : rho (polarCoord.symm p) = p.1^2 := by
    change (p.1 * cos p.2)^2 + (p.1 * sin p.2)^2 = _
    linear_combination p.1^2 * (cos_sq_add_sin_sq p.2)
  calc
    _ = ∫ p in polarCoord.target, (Ioo (0:ℝ) 1 ×ˢ Ioo (-π) π).indicator
        (fun p => p.1 * g (p.1^2)) p := by
      apply setIntegral_congr_fun polarCoord.open_target.measurableSet
      intro p hp
      have hp' : 0 < p.1 ∧ p.2 ∈ Ioo (-π) π := hp
      by_cases h : p.1 < 1
      · have hq : polarCoord.symm p ∈ openUnitDisk := by
          change rho (polarCoord.symm p) < 1
          rw [hr]
          nlinarith [hp'.1]
        have hs : p ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (-π) π := ⟨⟨hp'.1,h⟩,hp'.2⟩
        rw [indicator_of_mem hs]
        change p.1 * openUnitDisk.indicator (fun p => g (rho p)) (polarCoord.symm p) = _
        rw [indicator_of_mem hq, hr]
      · have hq : polarCoord.symm p ∉ openUnitDisk := by
          change ¬ rho (polarCoord.symm p) < 1
          rw [hr]
          nlinarith
        have hs : p ∉ Ioo (0:ℝ) 1 ×ˢ Ioo (-π) π := fun hh => h hh.1.2
        rw [indicator_of_notMem hs]
        change p.1 * openUnitDisk.indicator (fun p => g (rho p)) (polarCoord.symm p) = _
        rw [indicator_of_notMem hq, mul_zero]
    _ = ∫ p in Ioo (0:ℝ) 1 ×ˢ Ioo (-π) π, p.1 * g (p.1^2) := by
      rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
      have hs : Ioo (0:ℝ) 1 ×ˢ Ioo (-π) π ⊆ polarCoord.target := by
        intro p hp
        exact ⟨hp.1.1,hp.2⟩
      rw [inter_eq_right.mpr hs]
    _ = _ := by
      change (∫ p in Ioo (0:ℝ) 1 ×ˢ Ioo (-π) π, p.1 * g (p.1^2) ∂(volume.prod volume)) = _
      simpa only [mul_one] using setIntegral_prod_mul (μ := volume) (ν := volume)
        (fun r : ℝ => r * g (r^2)) (fun _ : ℝ => (1:ℝ)) (Ioo 0 1) (Ioo (-π) π)

private theorem zeroRad : (∫ r in Ioo (0:ℝ) 1, r * (16*r^2-8)) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have h : (fun r : ℝ => r * (16*r^2-8)) = fun r => 16*r^3-8*r^1 := by
    funext r; ring
  rw [h, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  · norm_num
  all_goals apply Continuous.intervalIntegrable; fun_prop


set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185382.main) := by
  intro H
  obtain ⟨δ,hδ,Hδ⟩ := H (F 1 1) (neuf 1 1) (by intro p hp; unfold F; positivity)
  let D := fderiv ℝ (F 1 1)
  have hc : Continuous (fun p => ‖D p‖) :=
    ((neuf 1 1).1.continuous_fderiv (by norm_num)).norm
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)).bddAbove_image hc.continuousOn
  let e := min (1/4:ℝ) (δ / (10*(|C|+1)))
  have ep : 0 < e := lt_min (by norm_num) (by positivity)
  have e1 : e ≤ 1/4 := min_le_left ..
  have ed : e ≤ δ/(10*(|C|+1)) := min_le_right ..
  let a := (1-e)^2
  let b := e*(1-e)/2
  have epos : 0 < 1-e := by linarith
  have ap : 0 < a := sq_pos_of_pos epos
  have bp : 0 < b := by dsimp [b]; positivity
  have ae : 0 ≤ 1-a := by dsimp [a]; nlinarith
  have ae' : 1-a ≤ 2*e := by dsimp [a]; nlinarith
  have be : b ≤ e := by dsimp [b]; nlinarith
  have hu : ∀ p ∈ closedUnitDisk, 0 < F a (a+b) p := by
    intro p hp; unfold F; positivity
  have close : ∀ p ∈ closedUnitDisk, |F a (a+b) p - F 1 1 p| +
      ‖fderiv ℝ (F a (a+b)) p - fderiv ℝ (F 1 1) p‖ < δ := by
    intro p hp
    change rho p ≤ 1 at hp
    have hp0 : 0 ≤ rho p := by unfold rho; positivity
    have hpbox : p ∈ Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 := by
      unfold rho at hp
      exact ⟨⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩,
        ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩⟩
    have hbnd : ‖D p‖ ≤ |C| := (hC ⟨p,hpbox,rfl⟩).trans (le_abs_self C)
    have hd : fderiv ℝ (F a (a+b)) p = a • D p := by
      dsimp [D]; rw [(df a (a+b) p).fderiv, (df 1 1 p).fderiv]
      rw [smul_smul, one_mul]
    rw [hd]
    have hD : a • D p - D p = (a-1) • D p := by
      symm; exact (sub_smul a (1:ℝ) (D p)).trans (by rw [one_smul])
    change |F a (a+b) p - F 1 1 p| + ‖a • D p - D p‖ < δ
    rw [hD, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith : a-1 ≤ 0)]
    have hf : F a (a+b) p - F 1 1 p = (a-1)*((1-rho p)^2+1)+b := by unfold F; ring
    rw [hf]
    have hh : (1-rho p)^2+1 ≤ 2 := by nlinarith
    have hv : |(a-1)*((1-rho p)^2+1)+b| ≤ 5*e := by
      calc
        _ ≤ |(a-1)*((1-rho p)^2+1)| + |b| := abs_add_le ..
        _ = (1-a)*((1-rho p)^2+1) + b := by
          rw [abs_mul, abs_of_nonpos (by linarith : a-1 ≤ 0),
            abs_of_nonneg (by positivity : 0 ≤ (1-rho p)^2+1), abs_of_pos bp]
          ring
        _ ≤ 5*e := by nlinarith [mul_le_mul_of_nonneg_left hh ae]
    have hed := (le_div_iff₀ (by positivity : 0 < 10*(|C|+1))).mp ed
    nlinarith [mul_le_mul_of_nonneg_left hbnd ae,
      mul_le_mul_of_nonneg_right ae' (abs_nonneg C)]
  have nonneg := Hδ (F a (a+b)) (neuf a (a+b)) close hu
  let T (s : ℝ) := (1-s)^2+1
  let U (t : ℝ) := a*t+b
  let W (t : ℝ) := U t/t + a*t/U t
  have wt : ∀ t ≥ 1, 0 < U t ∧ U t < (1-e)*t := by
    intro t ht
    have hpos : 0 < 1-e := by linarith
    refine ⟨by unfold U; positivity, ?_⟩
    have ht' : 0 < t-1/2 := by linarith
    have hh : 0 < e*(1-e)*(t-1/2) := by positivity
    dsimp [U,a,b]; nlinarith
  have mono : ∀ x y : ℝ, 1 ≤ x → x < y → W x < W y := by
    intro x y hx hxy
    have hy : 1 ≤ y := by linarith
    obtain ⟨ux,ux'⟩ := wt x hx
    obtain ⟨uy,uy'⟩ := wt y hy
    have xp : 0 < x := by linarith
    have yp : 0 < y := by linarith
    have hprod : U x * U y < a*x*y := by
      have h := mul_lt_mul'' ux' uy' ux.le uy.le
      dsimp [a]; nlinarith
    have hdiff : W y - W x = b*(y-x)*(a*x*y-U x*U y)/(x*y*U x*U y) := by
      dsimp [W,U] at *
      field_simp [xp.ne',yp.ne',ux.ne',uy.ne']
      ring
    have : 0 < W y - W x := by rw [hdiff]; positivity
    linarith
  have eq : (fun p => F a (a+b) p * laplacian (F 1 1) p / F 1 1 p +
      F 1 1 p * laplacian (F a (a+b)) p / F a (a+b) p) =
      fun p => (16*rho p-8)*W (T (rho p)) := by
    funext p
    rw [lapf,lapf]
    have h : 0 < T (rho p) := by dsimp [T]; positivity
    have hu' : 0 < U (T (rho p)) := (wt _ (by dsimp [T]; nlinarith [sq_nonneg (1-rho p)])).1
    have hf : F a (a+b) p = U (T (rho p)) := by unfold F U T; ring
    have hf' : F 1 1 p = T (rho p) := by unfold F T; ring
    rw [hf,hf']; unfold W
    field_simp [h.ne', hu'.ne']
  rw [eq, radial (fun s => (16*s-8)*W (T s))] at nonneg
  let k := W (T (1/2))
  let f (r : ℝ) := r*(16*r^2-8)*W (T (r^2))
  let g (r : ℝ) := r*(16*r^2-8)*k
  have cW : Continuous (fun r : ℝ => W (T (r^2))) := by
    unfold W U T
    have h (r : ℝ) : 0 < (1-r^2)^2+1 := by positivity
    have h' (r : ℝ) : 0 < a*((1-r^2)^2+1)+b := by positivity
    apply Continuous.add
    · exact Continuous.div₀ (by fun_prop) (by fun_prop) (fun r => (h r).ne')
    · exact Continuous.div₀ (by fun_prop) (by fun_prop) (fun r => (h' r).ne')
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have hi : IntegrableOn f (Ioo 0 1) := cf.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hj : IntegrableOn g (Ioo 0 1) := cg.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hn : ∀ r ∈ Ioo (0:ℝ) 1, f r ≤ g r := by
    intro r hr
    obtain ⟨hr0,hr1⟩ := hr
    have hs : r^2 < 1 := by nlinarith
    have hT : ∀ s : ℝ, 1 ≤ T s := by intro s; dsimp [T]; nlinarith [sq_nonneg (1-s)]
    by_cases h : r^2 < 1/2
    · have ht : T (1/2) < T (r^2) := by dsimp [T]; nlinarith
      have hw := mono _ _ (hT _) ht
      unfold f g k
      exact mul_le_mul_of_nonpos_left hw.le (by nlinarith [mul_neg_of_pos_of_neg hr0 (show 16*r^2-8 < 0 by linarith)])
    · have h' : 1/2 ≤ r^2 := by linarith
      by_cases he : r^2 = 1/2
      · simp only [f,g,k,he]; norm_num
      · have hgt : (1/2:ℝ) < r^2 := lt_of_le_of_ne h' (Ne.symm he)
        have hs1 : 0 < (r^2-1/2)*(3/2-r^2) := mul_pos (sub_pos.mpr hgt) (by linarith)
        have ht : T (r^2) < T (1/2) := by dsimp [T]; nlinarith
        have hw := mono _ _ (hT _) ht
        unfold f g k
        exact mul_le_mul_of_nonneg_left hw.le (mul_nonneg hr0.le (by linarith))
  have strict : f (1/2) < g (1/2) := by
    have ht : T (1/2) < T ((1/2)^2) := by norm_num [T]
    have hw := mono _ _ (by norm_num [T]) ht
    unfold f g k
    norm_num at *
    linarith
  have hp : 0 < ∫ r in Ioo (0:ℝ) 1, (g r-f r) := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall (fun r hr => sub_nonneg.mpr (hn r hr)))) (hj.sub hi)).2
    exact IsOpen.measure_pos volume ((cg.sub cf).isOpen_support.inter isOpen_Ioo)
      ⟨1/2, (sub_pos.mpr strict).ne', by norm_num⟩
  rw [integral_sub hj hi] at hp
  have gz : (∫ r in Ioo (0:ℝ) 1, g r) = 0 := by
    unfold g; rw [integral_mul_const, zeroRad, zero_mul]
  rw [gz] at hp
  have fa : (∫ r in Ioo (0:ℝ) 1, f r) < 0 := by linarith
  have ang : 0 < ∫ t in Ioo (-π) π, (1:ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def, Real.volume_Ioo]
    simp [ENNReal.toReal_ofReal, Real.pi_pos.le, Real.pi_pos]
  simp only [← mul_assoc] at nonneg
  exact (not_lt_of_ge nonneg) (mul_neg_of_neg_of_pos fa ang)
