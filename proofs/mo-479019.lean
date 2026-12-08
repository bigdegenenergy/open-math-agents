import OMAStatements.S_mo_479019

open OMA.S_mo_479019

namespace OMA.P_mo_479019

open Complex Real Filter Topology Asymptotics ModularForm
  ModularGroup SlashInvariantForm SlashInvariantFormClass ModularFormClass
  EisensteinSeries MatrixGroups ArithmeticFunction

open UpperHalfPlane hiding I

open scoped UpperHalfPlane Manifold ArithmeticFunction.sigma

private noncomputable def t3 (τ : ℂ) : ℂ := jacobiTheta τ

private noncomputable def t4 (τ : ℂ) : ℂ := jacobiTheta (τ + 1)

private noncomputable def t2 (τ : ℂ) : ℂ :=
  Complex.exp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ

private lemma cexp_pi_I_int_sq_eq (n : ℤ) :
    Complex.exp (π * I * (n : ℂ) ^ 2) = Complex.exp (π * I * (n : ℂ)) := by
  have h : ∃ k : ℤ, (n : ℂ) ^ 2 = (n : ℂ) + 2 * (k : ℂ) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨2 * k ^ 2 - k, ?_⟩
      push_cast
      ring
    · refine ⟨2 * k ^ 2 + k, ?_⟩
      push_cast
      ring
  rcases h with ⟨k, hk⟩
  rw [hk, mul_add, Complex.exp_add]
  have h1 : Complex.exp (π * I * (2 * (k : ℂ))) = 1 := by
    rw [show π * I * (2 * (k : ℂ)) = (k : ℂ) * (2 * π * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [h1, mul_one]

private lemma t4_eq_jacobiTheta₂ (τ : ℂ) : t4 τ = jacobiTheta₂ (1 / 2) τ := by
  unfold t4 jacobiTheta jacobiTheta₂ jacobiTheta₂_term
  refine tsum_congr fun n ↦ ?_
  rw [mul_add, mul_one, Complex.exp_add, Complex.exp_add, cexp_pi_I_int_sq_eq n, mul_comm]
  congr 2
  ring

private lemma t2_eq_tsum (τ : ℂ) :
    t2 τ = ∑' n : ℤ, Complex.exp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) := by
  unfold t2 jacobiTheta₂ jacobiTheta₂_term
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [← Complex.exp_add]
  congr 1
  ring

private lemma t3_add_one (τ : ℂ) : t3 (τ + 1) = t4 τ := rfl

private lemma t4_add_one (τ : ℂ) : t4 (τ + 1) = t3 τ := by
  unfold t4 t3
  rw [show τ + 1 + 1 = 2 + τ by ring, jacobiTheta_two_add]

private lemma t2_add_one (τ : ℂ) : t2 (τ + 1) = Complex.exp (π * I / 4) * t2 τ := by
  rw [t2_eq_tsum, t2_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have h : ∃ k : ℤ, (n : ℂ) ^ 2 + (n : ℂ) = 2 * (k : ℂ) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨2 * k ^ 2 + k, ?_⟩
      push_cast
      ring
    · refine ⟨2 * k ^ 2 + 3 * k + 1, ?_⟩
      push_cast
      ring
  rcases h with ⟨k, hk⟩
  have hsplit : π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ + 1) =
      π * I / 4 + π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + (k : ℂ) * (2 * π * I) := by
    linear_combination π * I * hk
  rw [hsplit, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I k, mul_one]

private lemma t2_add_one_pow_four (τ : ℂ) : t2 (τ + 1) ^ 4 = -t2 τ ^ 4 := by
  rw [t2_add_one, mul_pow, ← Complex.exp_nat_mul]
  have h : (4 : ℕ) * (π * I / 4) = π * I := by push_cast; ring
  rw [h, Complex.exp_pi_mul_I]
  ring

private lemma t2_add_one_pow_eight (τ : ℂ) : t2 (τ + 1) ^ 8 = t2 τ ^ 8 := by
  have h := congrArg (· ^ 2) (t2_add_one_pow_four τ)
  ring_nf at h ⊢
  exact h

private lemma cpow_half_pow_four (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ (4 : ℕ) = z ^ 2 := by
  rw [← Complex.cpow_mul_nat]
  have h : (1 / 2 : ℂ) * (4 : ℕ) = (2 : ℕ) := by norm_num
  rw [h, Complex.cpow_natCast]

private lemma coe_ne_zero (τ : ℍ) : (τ : ℂ) ≠ 0 :=
  ne_of_apply_ne Complex.im (by simp [ne_of_gt τ.im_pos])

private lemma t3_S_pow_four (τ : ℍ) : t3 (-1 / (τ : ℂ)) ^ 4 = -(τ : ℂ) ^ 2 * t3 τ ^ 4 := by
  have h := jacobiTheta_S_smul τ
  have hS : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]
    simp [neg_div, one_div]
  rw [hS] at h
  change t3 (-1 / (τ : ℂ)) = (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * t3 τ at h
  rw [h, mul_pow, cpow_half_pow_four]
  have hI : (-I * (τ : ℂ)) ^ 2 = -(τ : ℂ) ^ 2 := by
    rw [mul_pow, neg_sq, Complex.I_sq]
    ring
  rw [hI]

private lemma t2_S_pow_four (τ : ℍ) : t2 (-1 / (τ : ℂ)) ^ 4 = -(τ : ℂ) ^ 2 * t4 τ ^ 4 := by
  have hfe := jacobiTheta₂_functional_equation (1 / 2) (τ : ℂ)
  rw [← t4_eq_jacobiTheta₂] at hfe
  have hneg : jacobiTheta₂ ((1 / 2 : ℂ) / (τ : ℂ)) (-1 / (τ : ℂ)) =
      jacobiTheta₂ ((-1 / (τ : ℂ)) / 2) (-1 / (τ : ℂ)) := by
    rw [← jacobiTheta₂_neg_left]
    congr 1
    ring
  have hexp : Complex.exp (-π * I * (1 / 2 : ℂ) ^ 2 / (τ : ℂ)) =
      Complex.exp (π * I * (-1 / (τ : ℂ)) / 4) := by
    congr 1
    ring
  rw [hneg, hexp, mul_assoc] at hfe
  change t4 τ = 1 / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * t2 (-1 / (τ : ℂ)) at hfe
  have hne : (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (coe_ne_zero τ))
  have h2 : t2 (-1 / (τ : ℂ)) = (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * t4 τ := by
    rw [hfe, ← mul_assoc, mul_one_div_cancel hne, one_mul]
  rw [h2, mul_pow, cpow_half_pow_four]
  have hI : (-I * (τ : ℂ)) ^ 2 = -(τ : ℂ) ^ 2 := by
    rw [mul_pow, neg_sq, Complex.I_sq]
    ring
  rw [hI]

private lemma t4_S_pow_four (τ : ℍ) : t4 (-1 / (τ : ℂ)) ^ 4 = -(τ : ℂ) ^ 2 * t2 τ ^ 4 := by
  have h := t2_S_pow_four (ModularGroup.S • τ)
  have hS : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]
    simp [neg_div, one_div]
  rw [hS] at h
  have hτ : (τ : ℂ) ≠ 0 := coe_ne_zero τ
  have hinv : -1 / (-1 / (τ : ℂ)) = (τ : ℂ) := by field_simp
  rw [hinv] at h
  have hsq : -(-1 / (τ : ℂ)) ^ 2 = -1 / (τ : ℂ) ^ 2 := by field_simp
  rw [hsq] at h
  calc
    t4 (-1 / (τ : ℂ)) ^ 4 = -(τ : ℂ) ^ 2 * (-1 / (τ : ℂ) ^ 2 * t4 (-1 / (τ : ℂ)) ^ 4) := by
      field_simp
    _ = -(τ : ℂ) ^ 2 * t2 τ ^ 4 := by rw [← h]

private lemma mdiff_t3 : MDiff (fun τ : ℍ ↦ t3 τ) := mdifferentiable_jacobiTheta

private lemma mdiff_t4 : MDiff (fun τ : ℍ ↦ t4 τ) := by
  intro τ
  have hpos : 0 < ((τ : ℂ) + 1).im := by simpa using τ.2
  have hdiff : DifferentiableAt ℂ t4 (τ : ℂ) :=
    (differentiableAt_jacobiTheta hpos).comp (τ : ℂ) (differentiableAt_id.add_const 1)
  exact hdiff.mdifferentiableAt.comp τ τ.mdifferentiable_coe

private lemma mdiff_t2 : MDiff (fun τ : ℍ ↦ t2 τ) := by
  intro τ
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (π * I * w / 4)) (τ : ℂ) :=
    (((differentiableAt_id.const_mul (π * I)).div_const 4)).cexp
  have hpair : DifferentiableAt ℂ (fun w : ℂ ↦ (w / 2, w)) (τ : ℂ) :=
    (differentiableAt_id.div_const 2).prodMk differentiableAt_id
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ jacobiTheta₂ (w / 2) w) (τ : ℂ) :=
    DifferentiableAt.comp (f := fun w : ℂ ↦ (w / 2, w))
      (g := fun p : ℂ × ℂ ↦ jacobiTheta₂ p.1 p.2) (τ : ℂ)
      (hasFDerivAt_jacobiTheta₂ ((τ : ℂ) / 2) τ.2).differentiableAt hpair
  exact (h1.mul h2).mdifferentiableAt.comp τ τ.mdifferentiable_coe

private lemma tendsto_exp_neg_pi_im :
    Tendsto (fun τ : ℍ ↦ Real.exp (-π * τ.im)) atImInfty (𝓝 0) := by
  rw [UpperHalfPlane.atImInfty]
  have hmul : Tendsto (fun y : ℝ ↦ π * y) atTop atTop :=
    tendsto_id.const_mul_atTop pi_pos
  have h1 : Tendsto (fun y : ℝ ↦ Real.exp (-π * y)) atTop (𝓝 0) := by
    have : (fun y : ℝ ↦ Real.exp (-π * y)) = fun y : ℝ ↦ Real.exp (-(π * y)) := by
      ext y; congr 1; ring
    rw [this]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)
  exact h1.comp tendsto_comap

private lemma tendsto_t3_atImInfty : Tendsto (fun τ : ℍ ↦ t3 τ) atImInfty (𝓝 1) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (a := fun τ : ℍ ↦ 2 / (1 - Real.exp (-π * τ.im)) * Real.exp (-π * τ.im))
    (fun τ ↦ norm_jacobiTheta_sub_one_le τ.2) ?_
  have h := ((tendsto_const_nhds (x := (2 : ℝ))).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_exp_neg_pi_im)
    (by norm_num : (1 : ℝ) - 0 ≠ 0)).mul tendsto_exp_neg_pi_im
  simpa using h

private lemma tendsto_t4_atImInfty : Tendsto (fun τ : ℍ ↦ t4 τ) atImInfty (𝓝 1) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (a := fun τ : ℍ ↦ 2 / (1 - Real.exp (-π * τ.im)) * Real.exp (-π * τ.im))
    (fun τ ↦ ?_) ?_
  · have hpos : 0 < ((τ : ℂ) + 1).im := by simpa using τ.2
    simpa [t4] using norm_jacobiTheta_sub_one_le hpos
  · have h := ((tendsto_const_nhds (x := (2 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_exp_neg_pi_im)
      (by norm_num : (1 : ℝ) - 0 ≠ 0)).mul tendsto_exp_neg_pi_im
    simpa using h

private lemma norm_t2_term (τ : ℍ) (n : ℤ) :
    ‖Complex.exp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))‖ =
      Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * τ.im) := by
  rw [Complex.norm_exp]
  congr 1
  have h : π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) =
      ((π * ((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) * ((τ : ℂ) * I) := by
    push_cast
    ring
  rw [h, Complex.re_ofReal_mul, Complex.mul_I_re, UpperHalfPlane.coe_im]
  ring

private lemma norm_t2_le (τ : ℍ) :
    ‖t2 τ‖ ≤ 2 * (Real.exp (-π / 4 * τ.im) / (1 - Real.exp (-π * τ.im))) := by
  let f : ℤ → ℂ := fun n ↦ Complex.exp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))
  have hf_le : ∀ n : ℕ, ‖f n‖ ≤ Real.exp (-π / 4 * τ.im) * Real.exp (-π * τ.im) ^ n := by
    intro n
    rw [norm_t2_term τ n, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : (n : ℝ) + 1 / 4 ≤ ((n : ℝ) + 1 / 2) ^ 2 := by
      nlinarith [sq_nonneg (n : ℝ)]
    have hpt : 0 < π * τ.im := mul_pos pi_pos τ.im_pos
    push_cast
    nlinarith [hpt, hsq]
  have hy_lt : Real.exp (-π * τ.im) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [pi_pos, τ.im_pos])
  have hgeom : HasSum (fun n : ℕ ↦ Real.exp (-π / 4 * τ.im) * Real.exp (-π * τ.im) ^ n)
      (Real.exp (-π / 4 * τ.im) / (1 - Real.exp (-π * τ.im))) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one (Real.exp_pos _).le hy_lt).mul_left _
  have hsum_nat_norm : Summable (fun n : ℕ ↦ ‖f n‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf_le hgeom.summable
  have hsym : ∀ n : ℕ, f (-(n : ℤ) - 1) = f n := by
    intro n
    dsimp [f]
    congr 2
    push_cast
    ring
  have hsum_neg_norm : Summable (fun n : ℕ ↦ ‖f (-(n : ℤ) - 1)‖) := by
    simpa [hsym] using hsum_nat_norm
  have hsum_neg : Summable (fun n : ℕ ↦ f (-(n : ℤ))) := by
    rw [← summable_nat_add_iff 1]
    have h1 : (fun n : ℕ ↦ f (-(↑(n + 1) : ℤ))) = fun n : ℕ ↦ f (-(n : ℤ) - 1) := by
      ext n; congr 1; omega
    rw [h1]
    exact hsum_neg_norm.of_norm
  have hsum_int : Summable f :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨hsum_nat_norm.of_norm, hsum_neg⟩
  have ht2_eq : t2 τ = (∑' n : ℕ, f n) + ∑' n : ℕ, f (-(n : ℤ) - 1) := by
    rw [t2_eq_tsum]
    have hnat_neg := hsum_int.hasSum.nat_add_neg.tsum_eq
    rw [hsum_nat_norm.of_norm.tsum_add hsum_neg] at hnat_neg
    have hshift : ∑' n : ℕ, f (-(n : ℤ)) = f 0 + ∑' n : ℕ, f (-(n : ℤ) - 1) := by
      rw [hsum_neg.tsum_eq_zero_add]
      simp only [Nat.cast_zero, neg_zero]
      congr 1
      refine tsum_congr fun n ↦ ?_
      congr 1
      omega
    rw [hshift] at hnat_neg
    linear_combination -hnat_neg
  have hbound_nat : ‖∑' n : ℕ, f n‖ ≤ Real.exp (-π / 4 * τ.im) / (1 - Real.exp (-π * τ.im)) :=
    (norm_tsum_le_tsum_norm hsum_nat_norm).trans
      ((hsum_nat_norm.tsum_mono hgeom.summable hf_le).trans_eq hgeom.tsum_eq)
  have hbound_neg : ‖∑' n : ℕ, f (-(n : ℤ) - 1)‖ ≤
      Real.exp (-π / 4 * τ.im) / (1 - Real.exp (-π * τ.im)) := by
    simpa [hsym] using hbound_nat
  rw [ht2_eq]
  calc
    ‖(∑' n : ℕ, f n) + ∑' n : ℕ, f (-(n : ℤ) - 1)‖
        ≤ ‖∑' n : ℕ, f n‖ + ‖∑' n : ℕ, f (-(n : ℤ) - 1)‖ := norm_add_le _ _
    _ ≤ _ := by linarith

private lemma tendsto_t2_atImInfty : Tendsto (fun τ : ℍ ↦ t2 τ) atImInfty (𝓝 0) := by
  refine squeeze_zero_norm norm_t2_le ?_
  have hquarter : Tendsto (fun τ : ℍ ↦ Real.exp (-π / 4 * τ.im)) atImInfty (𝓝 0) := by
    rw [UpperHalfPlane.atImInfty]
    have hmul : Tendsto (fun y : ℝ ↦ π / 4 * y) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity : 0 < π / 4)
    have h1 : Tendsto (fun y : ℝ ↦ Real.exp (-π / 4 * y)) atTop (𝓝 0) := by
      have : (fun y : ℝ ↦ Real.exp (-π / 4 * y)) = fun y : ℝ ↦ Real.exp (-(π / 4 * y)) := by
        ext y; congr 1; ring
      rw [this]
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)
    exact h1.comp tendsto_comap
  have h := (tendsto_const_nhds (x := (2 : ℝ))).mul
    (hquarter.div ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_exp_neg_pi_im)
      (by norm_num : (1 : ℝ) - 0 ≠ 0))
  simpa using h

private noncomputable def mkMF4 (f : ℍ → ℂ) (L : ℂ)
    (hS : f ∣[(4 : ℤ)] ModularGroup.S = f) (hT : f ∣[(4 : ℤ)] ModularGroup.T = f)
    (hhol : MDiff f) (hlim : Tendsto f atImInfty (𝓝 L)) : ModularForm 𝒮ℒ 4 where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨γ, rfl⟩
    exact SlashInvariantForm.slash_action_generators_SL2Z hS hT γ
  holo' := hhol
  bdd_at_cusps' {c} hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [SlashInvariantForm.slash_action_generators_SL2Z hS hT γ]
    exact hlim.isBigO_one ℝ

private lemma mkMF4_eq_smul_E4 (f : ℍ → ℂ) (L : ℂ)
    (hS : f ∣[(4 : ℤ)] ModularGroup.S = f) (hT : f ∣[(4 : ℤ)] ModularGroup.T = f)
    (hhol : MDiff f) (hlim : Tendsto f atImInfty (𝓝 L)) (τ : ℍ) :
    f τ = L * E₄ τ := by
  let mf : ModularForm 𝒮ℒ 4 := mkMF4 f L hS hT hhol hlim
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • E₄ = mf :=
    (finrank_eq_one_iff_of_nonzero' E₄ (E_ne_zero _ ⟨2, rfl⟩)).mp
      (Module.rank_eq_one_iff_finrank_eq_one.mp levelOne_weight_four_rank_one) mf
  have hcL : c = L := by
    have hq := congrArg (fun g : ModularForm 𝒮ℒ 4 ↦ (qExpansion 1 g).coeff 0) hc
    have hL : (qExpansion 1 mf).coeff 0 = L := by
      rw [UpperHalfPlane.qExpansion_coeff_zero one_pos
        (ModularFormClass.analyticAt_cuspFunction_zero mf one_pos one_mem_strictPeriods_SL)
        (SlashInvariantFormClass.periodic_comp_ofComplex mf one_mem_strictPeriods_SL)]
      exact hlim.limUnder_eq
    have hE : (qExpansion 1 (c • E₄)).coeff 0 = c := by
      rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c E₄,
        PowerSeries.coeff_smul, E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩,
        smul_eq_mul, mul_one]
    exact hE.symm.trans (hq.trans hL)
  have hval := congrArg (fun g : ModularForm 𝒮ℒ 4 ↦ g τ) hc
  exact hval.symm.trans (by simp [hcL])

private lemma slash_S_apply_4 (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[(4 : ℤ)] ModularGroup.S) τ = f (ModularGroup.S • τ) * (τ : ℂ) ^ (-4 : ℤ) := by
  rw [ModularForm.SL_slash_apply]
  congr 1
  simp [ModularGroup.denom_S]

private lemma slash_T_apply_4 (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[(4 : ℤ)] ModularGroup.T) τ = f (ModularGroup.T • τ) := by
  have hdenom : UpperHalfPlane.denom
      (Matrix.SpecialLinearGroup.toGL
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.T)) τ = 1 := by
    rw [UpperHalfPlane.denom]
    have hmat : ((Matrix.SpecialLinearGroup.toGL
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.T) : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1; 0, 1] := by
      change ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.T :
        SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1; 0, 1]
      rw [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ModularGroup.T]
    rw [hmat]
    simp
  rw [ModularForm.SL_slash_apply, hdenom]
  simp

private lemma coe_S_smul (z : ℍ) :
    ((Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S) • z : ℍ) : ℂ) =
      -1 / (z : ℂ) := by
  change ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ)
  rw [UpperHalfPlane.modular_S_smul]
  simp [neg_div, one_div]

private lemma coe_T_smul (z : ℍ) :
    ((Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.T) • z : ℍ) : ℂ) =
      (z : ℂ) + 1 := by
  change ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
  norm_cast
  ring

private lemma jacobi_abstruse (τ : ℍ) : t4 τ ^ 4 = t3 τ ^ 4 - t2 τ ^ 4 := by
  let g : ℍ → ℂ := fun z ↦ (t3 z ^ 4 - t2 z ^ 4 - t4 z ^ 4) ^ 2
  have hS : g ∣[(4 : ℤ)] ModularGroup.S = g := by
    ext z
    rw [slash_S_apply_4]
    dsimp [g]
    rw [coe_S_smul z, t3_S_pow_four z, t2_S_pow_four z, t4_S_pow_four z]
    have hz : (z : ℂ) ≠ 0 := coe_ne_zero z
    rw [zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hT : g ∣[(4 : ℤ)] ModularGroup.T = g := by
    ext z
    rw [slash_T_apply_4]
    dsimp [g]
    rw [coe_T_smul z, t3_add_one, t4_add_one, t2_add_one_pow_four]
    ring
  have hhol : MDiff g :=
    (((mdiff_t3.pow 4).sub (mdiff_t2.pow 4)).sub (mdiff_t4.pow 4)).pow 2
  have hlim : Tendsto g atImInfty (𝓝 0) := by
    have h := (((tendsto_t3_atImInfty.pow 4).sub (tendsto_t2_atImInfty.pow 4)).sub
      (tendsto_t4_atImInfty.pow 4)).pow 2
    simpa [g] using h
  have hg0 : g τ = 0 := by
    simpa using mkMF4_eq_smul_E4 g 0 hS hT hhol hlim τ
  have h0 : t3 τ ^ 4 - t2 τ ^ 4 - t4 τ ^ 4 = 0 := sq_eq_zero_iff.mp hg0
  linear_combination -h0

private lemma theta_eight_eq_E4 (τ : ℍ) :
    (t2 τ ^ 8 + t3 τ ^ 8 + t4 τ ^ 8) / 2 = E₄ τ := by
  let F : ℍ → ℂ := fun z ↦ (t2 z ^ 8 + t3 z ^ 8 + t4 z ^ 8) / 2
  have hS : F ∣[(4 : ℤ)] ModularGroup.S = F := by
    ext z
    rw [slash_S_apply_4]
    dsimp [F]
    rw [coe_S_smul z]
    have h3 : t3 (-1 / (z : ℂ)) ^ 8 = (z : ℂ) ^ 4 * t3 z ^ 8 := by
      have := congrArg (· ^ 2) (t3_S_pow_four z)
      ring_nf at this ⊢
      exact this
    have h2 : t2 (-1 / (z : ℂ)) ^ 8 = (z : ℂ) ^ 4 * t4 z ^ 8 := by
      have := congrArg (· ^ 2) (t2_S_pow_four z)
      ring_nf at this ⊢
      exact this
    have h4 : t4 (-1 / (z : ℂ)) ^ 8 = (z : ℂ) ^ 4 * t2 z ^ 8 := by
      have := congrArg (· ^ 2) (t4_S_pow_four z)
      ring_nf at this ⊢
      exact this
    rw [h2, h3, h4]
    have hz : (z : ℂ) ≠ 0 := coe_ne_zero z
    rw [zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hT : F ∣[(4 : ℤ)] ModularGroup.T = F := by
    ext z
    rw [slash_T_apply_4]
    dsimp [F]
    rw [coe_T_smul z, t3_add_one, t4_add_one, t2_add_one_pow_eight]
    ring
  have hhol : MDiff F :=
    (((mdiff_t2.pow 8).add (mdiff_t3.pow 8)).add (mdiff_t4.pow 8)).div
      mdifferentiable_const (fun _ ↦ two_ne_zero)
  have hlim : Tendsto F atImInfty (𝓝 1) := by
    have h := (((tendsto_t2_atImInfty.pow 8).add (tendsto_t3_atImInfty.pow 8)).add
      (tendsto_t4_atImInfty.pow 8)).div_const 2
    simpa [F] using h
  simpa [F] using mkMF4_eq_smul_E4 F 1 hS hT hhol hlim τ

private lemma theta_poly_eq_E4 (τ : ℍ) :
    t3 τ ^ 8 - t3 τ ^ 4 * t2 τ ^ 4 + t2 τ ^ 8 = E₄ τ := by
  have h1 := theta_eight_eq_E4 τ
  have h2 := jacobi_abstruse τ
  have h4 : t4 τ ^ 8 = (t3 τ ^ 4 - t2 τ ^ 4) ^ 2 := by
    calc
      t4 τ ^ 8 = (t4 τ ^ 4) ^ 2 := by ring
      _ = (t3 τ ^ 4 - t2 τ ^ 4) ^ 2 := by rw [h2]
  rw [h4] at h1
  linear_combination h1

private lemma theta3_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < theta3 q := by
  have hsum : Summable (fun n : ℤ ↦ q ^ (n ^ 2)) := by
    have hnat : Summable (fun n : ℕ ↦ q ^ ((n : ℤ) ^ 2)) := by
      refine .of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
        (summable_geometric_of_lt_one hq0.le hq1)
      rw [show (n : ℤ) ^ 2 = ((n ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      exact pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_self_pow two_ne_zero n)
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hnat, ?_⟩
    simpa using hnat
  have hle : (1 : ℝ) ≤ theta3 q := by
    have h0 : q ^ ((0 : ℤ) ^ 2) = 1 := by simp
    rw [← h0]
    exact hsum.le_tsum 0 (fun n _ ↦ by positivity)
  linarith

private lemma E4_q_expansion_real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (τ : ℍ)
    (hcexp : Complex.exp (2 * π * Complex.I * (τ : ℂ)) = ((q ^ 2 : ℝ) : ℂ)) :
    E₄ τ = ((1 + 240 * ∑' n : ℕ, ((n : ℝ) + 1) ^ 3 * q ^ (2 * (n + 1)) /
      (1 - q ^ (2 * (n + 1))) : ℝ) : ℂ) := by
  have hqexp := EisensteinSeries.q_expansion_bernoulli (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ τ
  have hB4 : bernoulli 4 = -1 / 30 := by decide +kernel
  have hcoeff : -(2 * (4 : ℕ) / (bernoulli 4 : ℂ)) = 240 := by
    rw [hB4]
    push_cast
    norm_num
  have hE : E₄ τ = 1 + 240 * ∑' n : ℕ+, (σ 3 n : ℂ) * ((q ^ 2 : ℝ) : ℂ) ^ (n : ℕ) := by
    change E (by norm_num : 3 ≤ 4) τ = _
    rw [hqexp, hcexp]
    simp_rw [zpow_natCast]
    have hsub : (1 : ℂ) - 2 * ↑(4 : ℕ) / ↑(bernoulli 4) *
        ∑' n : ℕ+, ↑(σ (4 - 1) n) * ((q ^ 2 : ℝ) : ℂ) ^ (n : ℕ) =
      1 + -(2 * ↑(4 : ℕ) / ↑(bernoulli 4)) *
        ∑' n : ℕ+, ↑(σ 3 n) * ((q ^ 2 : ℝ) : ℂ) ^ (n : ℕ) := by
      change (1 : ℂ) - 2 * ↑(4 : ℕ) / ↑(bernoulli 4) *
        ∑' n : ℕ+, ↑(σ 3 n) * ((q ^ 2 : ℝ) : ℂ) ^ (n : ℕ) = _
      ring
    rw [hsub, hcoeff]
  have hr : ‖((q ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg q)]
    nlinarith
  have hlam := (tsum_pow_div_one_sub_eq_tsum_sigma hr 3).symm
  rw [hE, hlam, tsum_pnat_eq_tsum_succ
    (f := fun n : ℕ ↦ (n : ℂ) ^ 3 * ((q ^ 2 : ℝ) : ℂ) ^ n / (1 - ((q ^ 2 : ℝ) : ℂ) ^ n))]
  push_cast [Complex.ofReal_tsum]
  congr 2
  refine tsum_congr fun n ↦ ?_
  have hpow : (q : ℂ) ^ (2 * (n + 1)) = ((q : ℂ) ^ 2) ^ (n + 1) := by rw [pow_mul]
  rw [hpow]

end OMA.P_mo_479019

theorem OMA.solution : type_of% @OMA.S_mo_479019.main := by
  intro q hq0 hq1
  have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
  have him : 0 < -Real.log q / Real.pi := div_pos (neg_pos.mpr hlog) Real.pi_pos
  let τ : UpperHalfPlane := ⟨Complex.I * ((-Real.log q / Real.pi : ℝ) : ℂ), by
    simpa [Complex.mul_im] using him⟩
  have hpiI : (Real.pi : ℂ) * Complex.I * (τ : ℂ) = (Real.log q : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    change (Real.pi : ℂ) * Complex.I * (Complex.I * ((-Real.log q / Real.pi : ℝ) : ℂ)) = _
    push_cast
    calc
      (Real.pi : ℂ) * Complex.I * (Complex.I * (-(Real.log q : ℂ) / (Real.pi : ℂ)))
          = (Real.pi : ℂ) * (Complex.I * Complex.I) * (-(Real.log q : ℂ) / (Real.pi : ℂ)) := by ring
      _ = (Real.pi : ℂ) * (-1) * (-(Real.log q : ℂ) / (Real.pi : ℂ)) := by rw [Complex.I_mul_I]
      _ = (Real.log q : ℂ) := by field_simp
  have hcexp2 : Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) = ((q ^ 2 : ℝ) : ℂ) := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) = 2 * ((Real.pi : ℂ) * Complex.I * (τ : ℂ)) by ring,
      hpiI, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      mul_comm, Real.exp_mul, Real.exp_log hq0, Real.rpow_two]
  have ht3 : OMA.P_mo_479019.t3 τ = (theta3 q : ℂ) := by
    unfold OMA.P_mo_479019.t3 jacobiTheta theta3
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [show (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) =
        ((n ^ 2 : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I * (τ : ℂ)) by push_cast; ring,
      hpiI, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      mul_comm, Real.exp_mul, Real.exp_log hq0, Real.rpow_intCast]
  have ht2 : OMA.P_mo_479019.t2 τ = (theta2 q : ℂ) := by
    rw [OMA.P_mo_479019.t2_eq_tsum]
    unfold theta2
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [show (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) =
        ((((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) * ((Real.pi : ℂ) * Complex.I * (τ : ℂ)) by push_cast; ring,
      hpiI, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      mul_comm, Real.exp_mul, Real.exp_log hq0]
  have hmain := OMA.P_mo_479019.theta_poly_eq_E4 τ
  rw [ht3, ht2, OMA.P_mo_479019.E4_q_expansion_real hq0 hq1 τ hcexp2] at hmain
  have hreal : theta3 q ^ 8 - theta3 q ^ 4 * theta2 q ^ 4 + theta2 q ^ 8 =
      1 + 240 * ∑' n : ℕ, ((n : ℝ) + 1) ^ 3 * q ^ (2 * (n + 1)) / (1 - q ^ (2 * (n + 1))) := by
    exact_mod_cast hmain
  have hne : theta3 q ≠ 0 := (OMA.P_mo_479019.theta3_pos hq0 hq1).ne'
  rw [← hreal]
  unfold kSq
  field_simp
