import OMAStatements.S_mo_186183

open OMA.S_mo_186183

namespace OMA.P_mo_186183

open Function Complex Real Filter Topology ModularForm SlashInvariantForm
  SlashInvariantFormClass ModularFormClass CuspFormClass MatrixGroups EisensteinSeries
  Asymptotics Polynomial

open UpperHalfPlane hiding I

open scoped Real Topology UpperHalfPlane MatrixGroups Manifold

/-! ### Section 1: Algebraic numbers utilities -/

lemma isAlgebraic_ratCast_complex (r : ℚ) : IsAlgebraic ℚ (r : ℂ) :=
  isAlgebraic_ratCast ℚ r

lemma isAlgebraic_mem_integralClosure (x : ℂ) :
    IsAlgebraic ℚ x ↔ x ∈ integralClosure ℚ ℂ := by
  rw [isAlgebraic_iff_isIntegral, mem_integralClosure_iff]

lemma isAlgebraic_add {x y : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (x + y) := by
  rw [isAlgebraic_mem_integralClosure] at hx hy ⊢
  exact add_mem hx hy

lemma isAlgebraic_sub {x y : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (x - y) := by
  rw [isAlgebraic_mem_integralClosure] at hx hy ⊢
  exact sub_mem hx hy

lemma isAlgebraic_neg {x : ℂ} (hx : IsAlgebraic ℚ x) :
    IsAlgebraic ℚ (-x) := by
  rw [isAlgebraic_mem_integralClosure] at hx ⊢
  exact neg_mem hx

lemma isAlgebraic_mul {x y : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (x * y) := by
  rw [isAlgebraic_mem_integralClosure] at hx hy ⊢
  exact mul_mem hx hy

lemma isAlgebraic_pow {x : ℂ} (hx : IsAlgebraic ℚ x) (k : ℕ) :
    IsAlgebraic ℚ (x ^ k) := by
  rw [isAlgebraic_mem_integralClosure] at hx ⊢
  exact pow_mem hx k

lemma isAlgebraic_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, IsAlgebraic ℚ (f i)) : IsAlgebraic ℚ (∑ i ∈ s, f i) := by
  rw [isAlgebraic_mem_integralClosure]
  exact sum_mem fun i hi ↦ (isAlgebraic_mem_integralClosure _).mp (hf i hi)

lemma isAlgebraic_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, IsAlgebraic ℚ (f i)) : IsAlgebraic ℚ (∏ i ∈ s, f i) := by
  rw [isAlgebraic_mem_integralClosure]
  exact prod_mem fun i hi ↦ (isAlgebraic_mem_integralClosure _).mp (hf i hi)

lemma isAlgebraic_of_poly_root (P : Polynomial ℂ) (hP : P ≠ 0)
    (hcoeff : ∀ k, IsAlgebraic ℚ (P.coeff k)) {x : ℂ} (hroot : P.eval x = 0) :
    IsAlgebraic ℚ x := by
  let S := integralClosure ℚ ℂ
  let Q : Polynomial S :=
    ∑ k ∈ P.support, Polynomial.monomial k ⟨P.coeff k, (isAlgebraic_mem_integralClosure _).mp (hcoeff k)⟩
  have hQ_map : Q.map (algebraMap S ℂ) = P := by
    ext k
    simp only [Q, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finset_sum_coeff,
      Polynomial.coeff_monomial]
    by_cases hk : k ∈ P.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd hk h
    · rw [Finset.sum_eq_zero]
      · exact (Polynomial.notMem_support_iff.mp hk).symm
      · intro b hb
        have hbk : b ≠ k := fun h ↦ hk (h ▸ hb)
        simp [hbk]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    apply hP
    rw [← hQ_map, h0, Polynomial.map_zero]
  have hQ_eval : Polynomial.aeval x Q = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hQ_map, hroot]
  have hxS : IsAlgebraic S x := ⟨Q, hQ_ne, hQ_eval⟩
  exact hxS.restrictScalars_of_isIntegral ℚ

lemma isAlgebraic_of_pow_pos {x : ℂ} {k : ℕ} (hk : 0 < k) (h : IsAlgebraic ℚ (x ^ k)) :
    IsAlgebraic ℚ x := by
  apply isAlgebraic_of_poly_root (Polynomial.X ^ k - Polynomial.C (x ^ k))
  · intro h0
    have := congr_arg (fun p : Polynomial ℂ ↦ p.coeff k) h0
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, if_pos rfl,
      if_neg hk.ne', sub_zero, Polynomial.coeff_zero] at this
    exact one_ne_zero this
  · intro m
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    apply isAlgebraic_sub
    · split_ifs
      · exact isAlgebraic_one
      · exact isAlgebraic_zero
    · split_ifs
      · exact h
      · exact isAlgebraic_zero
  · simp

lemma isAlgebraic_rootOfUnity (b : ℤ) {d : ℕ} (hd : 0 < d) :
    IsAlgebraic ℚ (cexp (2 * π * I * b / d)) := by
  apply isAlgebraic_of_pow_pos hd
  rw [← Complex.exp_nat_mul]
  have h : (d : ℂ) * (2 * π * I * b / d) = (b : ℂ) * (2 * π * I) := by
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    field_simp [hd0]
  rw [h, Complex.exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

/-! ### Section 2: Modular form constructors and power series algebraicity -/

noncomputable def mkModularFormSL (k : ℤ) (f : ℍ → ℂ)
    (hS : (f ∣[k] ModularGroup.S) = f)
    (hT : (f ∣[k] ModularGroup.T) = f)
    (hholo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hbdd : IsBoundedAtImInfty f) : ModularForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact slash_action_generators_SL2Z hS hT A
  holo' := hholo
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z hS hT]
    exact hbdd

noncomputable def mkCuspFormSL (k : ℤ) (f : ℍ → ℂ)
    (hS : (f ∣[k] ModularGroup.S) = f)
    (hT : (f ∣[k] ModularGroup.T) = f)
    (hholo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hzero : IsZeroAtImInfty f) : CuspForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact slash_action_generators_SL2Z hS hT A
  holo' := hholo
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z hS hT]
    exact hzero

lemma denom_T_eq (z : ℍ) : denom ModularGroup.T z = 1 := by
  have h1 : ∀ (γ : SL(2, ℤ)), denom γ z = (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) := fun γ ↦ by
    simp [denom, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
      Int.coe_castRingHom, Matrix.map_apply]
  rw [h1 ModularGroup.T]
  simp [ModularGroup.T]

lemma cuspForm_eq_zero_of_weight_lt_twelve {k : ℤ} (hk : k < 12) (f : CuspForm 𝒮ℒ k) :
    ∀ z : ℍ, f z = 0 := by
  intro z
  have h1 : (CuspForm.discriminantEquiv f : ℍ → ℂ) = 0 :=
    levelOne_neg_weight_eq_zero (by omega) (CuspForm.discriminantEquiv f)
  have h2 := ModularForm.discriminant_mul_discriminantEquiv_apply f z
  rw [← h2, show (CuspForm.discriminantEquiv f) z = 0 from congr_fun h1 z, mul_zero]

/-! ### Section 3: Jacobi theta functions and identities -/

noncomputable def th3 (τ : ℂ) : ℂ := jacobiTheta₂ 0 τ

noncomputable def th4 (τ : ℂ) : ℂ := jacobiTheta₂ (1 / 2 : ℂ) τ

noncomputable def th2 (τ : ℂ) : ℂ := cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ

noncomputable def uFn (z : ℍ) : ℂ := th2 z ^ 4
noncomputable def vFn (z : ℍ) : ℂ := th3 z ^ 4
noncomputable def wFn (z : ℍ) : ℂ := th4 z ^ 4

lemma cexp_pi_I_int_sq_add_self (n : ℤ) : cexp (π * I * ((n : ℂ) ^ 2 + n)) = 1 := by
  have heven : Even (n ^ 2 + n) := by
    obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Int.even_or_odd n
    · refine ⟨2 * k ^ 2 + k, ?_⟩; rw [hk]; ring
    · refine ⟨2 * k ^ 2 + 3 * k + 1, ?_⟩; rw [hk]; ring
  obtain ⟨m, hm⟩ := heven
  have hcast : ((n : ℂ) ^ 2 + n) = 2 * (m : ℂ) := by
    have : (n ^ 2 + n : ℤ) = 2 * m := by linarith
    exact_mod_cast this
  rw [hcast, show π * I * (2 * (m : ℂ)) = (m : ℂ) * (2 * π * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

lemma th3_add_one (τ : ℂ) : th3 (τ + 1) = th4 τ := by
  unfold th3 th4 jacobiTheta₂
  refine tsum_congr fun n ↦ ?_
  simp only [jacobiTheta₂_term, mul_zero, zero_add]
  have h1 : π * I * (n : ℂ) ^ 2 * (τ + 1) =
      π * I * ((n : ℂ) ^ 2 + n) + (2 * π * I * n * (1 / 2) + π * I * n ^ 2 * τ) -
      2 * π * I * n := by ring
  have h2 : π * I * (n : ℂ) ^ 2 * (τ + 1) =
      (π * I * ((n : ℂ) ^ 2 + n) - (n : ℂ) * (2 * π * I)) +
      (2 * π * I * n * (1 / 2) + π * I * n ^ 2 * τ) := by ring
  rw [h2, Complex.exp_add, Complex.exp_sub, cexp_pi_I_int_sq_add_self,
    Complex.exp_int_mul_two_pi_mul_I, div_one, one_mul]

lemma th4_add_one (τ : ℂ) : th4 (τ + 1) = th3 τ := by
  unfold th3 th4 jacobiTheta₂
  refine tsum_congr fun n ↦ ?_
  simp only [jacobiTheta₂_term, mul_zero, zero_add]
  have h1 : 2 * π * I * (n : ℂ) * (1 / 2) + π * I * n ^ 2 * (τ + 1) =
      π * I * ((n : ℂ) ^ 2 + n) + π * I * n ^ 2 * τ := by ring
  rw [h1, Complex.exp_add, cexp_pi_I_int_sq_add_self, one_mul]

lemma jacobiTheta₂_half_add_one (τ : ℂ) :
    jacobiTheta₂ ((τ + 1) / 2) (τ + 1) = jacobiTheta₂ (τ / 2) τ := by
  unfold jacobiTheta₂
  refine tsum_congr fun n ↦ ?_
  simp only [jacobiTheta₂_term]
  have h1 : 2 * π * I * (n : ℂ) * ((τ + 1) / 2) + π * I * n ^ 2 * (τ + 1) =
      π * I * ((n : ℂ) ^ 2 + n) + (2 * π * I * n * (τ / 2) + π * I * n ^ 2 * τ) := by ring
  rw [h1, Complex.exp_add, cexp_pi_I_int_sq_add_self, one_mul]

lemma uFn_T (z : ℍ) : uFn (ModularGroup.T • z) = -uFn z := by
  simp only [uFn, th2, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd,
    show ((1 : ℝ) : ℂ) + (z : ℂ) = (z : ℂ) + 1 by push_cast; ring]
  rw [jacobiTheta₂_half_add_one, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have h1 : (4 : ℕ) * (π * I * ((z : ℂ) + 1) / 4) = π * I + (4 : ℕ) * (π * I * z / 4) := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

lemma vFn_T (z : ℍ) : vFn (ModularGroup.T • z) = wFn z := by
  simp only [vFn, wFn, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd,
    show ((1 : ℝ) : ℂ) + (z : ℂ) = (z : ℂ) + 1 by push_cast; ring, th3_add_one]

lemma wFn_T (z : ℍ) : wFn (ModularGroup.T • z) = vFn z := by
  simp only [vFn, wFn, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd,
    show ((1 : ℝ) : ℂ) + (z : ℂ) = (z : ℂ) + 1 by push_cast; ring, th4_add_one]

lemma jacobiTheta₂_neg_left (z τ : ℂ) : jacobiTheta₂ (-z) τ = jacobiTheta₂ z τ := by
  unfold jacobiTheta₂
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, jacobiTheta₂_term, Int.cast_neg]
  congr 1; ring

lemma neg_I_mul_cpow_half_pow_four (z : ℍ) :
    ((-I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ 4 = -(z : ℂ) ^ 2 := by
  have hne : -I * (z : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) z.ne_zero
  rw [cpow_def_of_ne_zero hne, ← Complex.exp_nat_mul]
  have h1 : (4 : ℕ) * (Complex.log (-I * z) * (1 / 2 : ℂ)) = (2 : ℕ) * Complex.log (-I * z) := by
    push_cast; ring
  rw [h1, Complex.exp_nat_mul, Complex.exp_log hne]
  ring_nf
  rw [I_sq]
  ring

lemma vFn_S (z : ℍ) : vFn (ModularGroup.S • z) = -(z : ℂ) ^ 2 * vFn z := by
  simp only [vFn, th3, ← jacobiTheta_eq_jacobiTheta₂, jacobiTheta_S_smul, mul_pow,
    neg_I_mul_cpow_half_pow_four]

lemma wFn_S (z : ℍ) : wFn (ModularGroup.S • z) = -(z : ℂ) ^ 2 * uFn z := by
  have hfe := jacobiTheta₂_functional_equation ((z : ℂ) / 2) z
  have hne : (-I * (z : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff, not_and_or]
    exact Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) z.ne_zero)
  have hdiv : ((z : ℂ) / 2) / z = 1 / 2 := by
    field_simp [z.ne_zero]
  have hexp : cexp (π * I * z / 4) * cexp (-π * I * ((z : ℂ) / 2) ^ 2 / z) = 1 := by
    rw [← Complex.exp_add]
    have h0 : π * I * z / 4 + -π * I * ((z : ℂ) / 2) ^ 2 / z = 0 := by
      field_simp [z.ne_zero]; ring
    rw [h0, Complex.exp_zero]
  have hS_coe : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]; simp [neg_div, one_div]
  have hth : th2 z = (1 / (-I * (z : ℂ)) ^ (1 / 2 : ℂ)) * th4 ((ModularGroup.S • z : ℍ) : ℂ) := by
    unfold th2 th4
    rw [hfe, hdiv, hS_coe]
    calc cexp (π * I * z / 4) *
          (1 / (-I * z) ^ (1 / 2 : ℂ) * cexp (-π * I * (z / 2) ^ 2 / z) *
            jacobiTheta₂ (1 / 2) (-1 / z))
        = (1 / (-I * z) ^ (1 / 2 : ℂ)) *
          (cexp (π * I * z / 4) * cexp (-π * I * (z / 2) ^ 2 / z)) *
          jacobiTheta₂ (1 / 2) (-1 / z) := by ring
      _ = (1 / (-I * z) ^ (1 / 2 : ℂ)) * jacobiTheta₂ (1 / 2) (-1 / z) := by rw [hexp, mul_one]
  have hpow : th2 z ^ 4 = (-(z : ℂ) ^ 2)⁻¹ * th4 ((ModularGroup.S • z : ℍ) : ℂ) ^ 4 := by
    rw [hth, mul_pow, one_div, inv_pow, neg_I_mul_cpow_half_pow_four]
  have hnegz : -(z : ℂ) ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 z.ne_zero)
  unfold wFn uFn
  rw [hpow, ← mul_assoc, mul_inv_cancel₀ hnegz, one_mul]

lemma uFn_S (z : ℍ) : uFn (ModularGroup.S • z) = -(z : ℂ) ^ 2 * wFn z := by
  have hfe := jacobiTheta₂_functional_equation (1 / 2 : ℂ) z
  have hS_coe : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]; simp [neg_div, one_div]
  have harg : (1 / 2 : ℂ) / (z : ℂ) = -((-1 / (z : ℂ)) / 2) := by
    field_simp [z.ne_zero]
  have hexp : -π * I * (1 / 2 : ℂ) ^ 2 / (z : ℂ) = π * I * (-1 / (z : ℂ)) / 4 := by
    field_simp [z.ne_zero]; ring
  have hth : th4 z = (1 / (-I * (z : ℂ)) ^ (1 / 2 : ℂ)) * th2 ((ModularGroup.S • z : ℍ) : ℂ) := by
    unfold th4 th2
    rw [hfe, harg, jacobiTheta₂_neg_left, hexp, hS_coe]
    ring
  have hpow : th4 z ^ 4 = (-(z : ℂ) ^ 2)⁻¹ * th2 ((ModularGroup.S • z : ℍ) : ℂ) ^ 4 := by
    rw [hth, mul_pow, one_div, inv_pow, neg_I_mul_cpow_half_pow_four]
  have hnegz : -(z : ℂ) ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 z.ne_zero)
  unfold uFn wFn
  rw [hpow, ← mul_assoc, mul_inv_cancel₀ hnegz, one_mul]

lemma mdifferentiable_th3 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ ↦ th3 z) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine fun z hz ↦ (differentiableAt_jacobiTheta₂_snd 0 hz).differentiableWithinAt.congr
    (fun w hw ↦ by simp [th3, ofComplex_apply_of_im_pos hw])
    (by simp [th3, ofComplex_apply_of_im_pos hz])

lemma mdifferentiable_th4 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ ↦ th4 z) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine fun z hz ↦ (differentiableAt_jacobiTheta₂_snd (1 / 2) hz).differentiableWithinAt.congr
    (fun w hw ↦ by simp [th4, ofComplex_apply_of_im_pos hw])
    (by simp [th4, ofComplex_apply_of_im_pos hz])

lemma mdifferentiable_th2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ ↦ th2 z) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ jacobiTheta₂ (w / 2) w) z := by
    have hpair : DifferentiableAt ℂ (fun w : ℂ ↦ (w / 2, w)) z :=
      (differentiableAt_id.div_const 2).prodMk differentiableAt_id
    exact DifferentiableAt.comp (g := fun p : ℂ × ℂ ↦ jacobiTheta₂ p.1 p.2)
      (f := fun w : ℂ ↦ (w / 2, w)) z (hasFDerivAt_jacobiTheta₂ (z / 2) hz).differentiableAt hpair
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (π * I * w / 4) * jacobiTheta₂ (w / 2) w) z :=
    (((differentiableAt_id.const_mul (π * I)).div_const 4).cexp).mul h1
  exact h2.differentiableWithinAt.congr
    (fun w hw ↦ by simp [th2, ofComplex_apply_of_im_pos hw])
    (by simp [th2, ofComplex_apply_of_im_pos hz])

lemma mdifferentiable_uFn : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) uFn := mdifferentiable_th2.pow 4
lemma mdifferentiable_vFn : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) vFn := mdifferentiable_th3.pow 4
lemma mdifferentiable_wFn : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) wFn := mdifferentiable_th4.pow 4

lemma tendsto_th3_atImInfty : Tendsto (fun z : ℍ ↦ th3 z) atImInfty (𝓝 1) := by
  have h1 := isBigO_at_im_infty_jacobiTheta_sub_one
  have h2 : Tendsto (fun τ : ℂ ↦ rexp (-π * τ.im)) (comap im atTop) (𝓝 0) := by
    have : Tendsto (fun y : ℝ ↦ rexp (-π * y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr pi_pos) tendsto_id)
    exact this.comp tendsto_comap
  have h3 : Tendsto (fun τ : ℂ ↦ jacobiTheta τ - 1) (comap im atTop) (𝓝 0) :=
    h1.trans_tendsto h2
  have h4 : Tendsto (fun z : ℍ ↦ jacobiTheta (z : ℂ) - 1) atImInfty (𝓝 0) := by
    have hcoe : Tendsto (fun z : ℍ ↦ (z : ℂ)) atImInfty (comap im atTop) := by
      rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
      exact tendsto_comap
    exact h3.comp hcoe
  have h5 : Tendsto (fun z : ℍ ↦ (jacobiTheta (z : ℂ) - 1) + 1) atImInfty (𝓝 (0 + 1)) :=
    h4.add tendsto_const_nhds
  simpa [th3, jacobiTheta_eq_jacobiTheta₂] using h5

lemma tendsto_th4_atImInfty : Tendsto (fun z : ℍ ↦ th4 z) atImInfty (𝓝 1) := by
  have hshift : Tendsto (fun z : ℍ ↦ ModularGroup.T • z) atImInfty atImInfty := by
    rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
    exact tendsto_comap.congr fun z ↦ by
      change z.im = (ModularGroup.T • z).im
      rw [UpperHalfPlane.modular_T_smul]
      simp
  have hcomp := tendsto_th3_atImInfty.comp hshift
  refine hcomp.congr fun z ↦ ?_
  simp only [Function.comp_apply, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd,
    show ((1 : ℝ) : ℂ) + (z : ℂ) = (z : ℂ) + 1 by push_cast; ring, th3_add_one]

lemma jacobiTheta₂_half_eq_two_mul_tsum_nat {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ (τ / 2) τ = 2 * ∑' k : ℕ, cexp (π * I * ((k : ℂ) * (k + 1)) * τ) := by
  have hsum : Summable (fun n : ℤ ↦ jacobiTheta₂_term n (τ / 2) τ) :=
    (summable_jacobiTheta₂_term_iff (τ / 2) τ).mpr hτ
  have hterm : ∀ n : ℤ, jacobiTheta₂_term n (τ / 2) τ =
      cexp (π * I * ((n : ℂ) * (n + 1)) * τ) := fun n ↦ by
    simp only [jacobiTheta₂_term]; congr 1; ring
  have hsum' : Summable (fun n : ℤ ↦ cexp (π * I * ((n : ℂ) * (n + 1)) * τ)) :=
    hsum.congr hterm
  have hsplit := hsum'.hasSum.nat_add_neg_add_one
  have hsym : ∀ k : ℕ,
      cexp (π * I * ((-(k : ℤ) - 1 : ℂ) * ((-(k : ℤ) - 1 : ℂ) + 1)) * τ) =
      cexp (π * I * ((k : ℂ) * (k + 1)) * τ) := fun k ↦ by
    congr 1; push_cast; ring
  have hnat : Summable (fun k : ℕ ↦ cexp (π * I * ((k : ℂ) * (k + 1)) * τ)) :=
    hsum'.comp_injective Int.ofNat_injective
  have hsplit' : HasSum (fun k : ℕ ↦ 2 * cexp (π * I * ((k : ℂ) * (k + 1)) * τ))
      (∑' n : ℤ, cexp (π * I * ((n : ℂ) * (n + 1)) * τ)) := by
    convert hsplit using 1
    ext k
    simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
    have : cexp (π * I * ((-(k : ℂ) - 1) * (-(k : ℂ) - 1 + 1)) * τ) =
        cexp (π * I * ((k : ℂ) * (k + 1)) * τ) := by congr 1; ring
    rw [show -((k : ℂ) + 1) = -(k : ℂ) - 1 by ring, this, two_mul]
  rw [jacobiTheta₂, tsum_congr hterm, ← hsplit'.tsum_eq, tsum_mul_left]

lemma tendsto_jacobiTheta₂_half_atImInfty :
    Tendsto (fun z : ℍ ↦ jacobiTheta₂ ((z : ℂ) / 2) z) atImInfty (𝓝 2) := by
  suffices h : Tendsto (fun z : ℍ ↦ ∑' k : ℕ, cexp (π * I * ((k : ℂ) * (k + 1)) * z))
      atImInfty (𝓝 1) by
    simpa using (h.const_mul 2).congr fun z ↦ (jacobiTheta₂_half_eq_two_mul_tsum_nat z.im_pos).symm
  suffices htail : Tendsto
      (fun z : ℍ ↦ ∑' k : ℕ, cexp (π * I * (((k + 1 : ℕ) : ℂ) * ((k + 1 : ℕ) + 1)) * z))
      atImInfty (𝓝 0) by
    have hadd := htail.const_add (1 : ℂ)
    rw [add_zero] at hadd
    refine hadd.congr fun z ↦ ?_
    have hs : Summable (fun k : ℕ ↦ cexp (π * I * ((k : ℂ) * (k + 1)) * z)) := by
      have h0 := (summable_jacobiTheta₂_term_iff ((z : ℂ) / 2) z).mpr z.im_pos
      have h1 : Summable (fun n : ℤ ↦ cexp (π * I * ((n : ℂ) * (n + 1)) * z)) :=
        h0.congr fun n ↦ by simp only [jacobiTheta₂_term]; congr 1; ring
      simpa [Function.comp_def] using h1.comp_injective Int.ofNat_injective
    rw [hs.tsum_eq_zero_add]
    simp
  have hnorm : ∀ (z : ℍ) (k : ℕ),
      ‖cexp (π * I * (((k + 1 : ℕ) : ℂ) * ((k + 1 : ℕ) + 1)) * z)‖ ≤
      rexp (-π * z.im) ^ (k + 1) := fun z k ↦ by
    rw [Complex.norm_exp]
    have hre : (π * I * (((k + 1 : ℕ) : ℂ) * ((k + 1 : ℕ) + 1)) * (z : ℂ)).re =
        -π * z.im * (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) + 1)) := by
      have : π * I * (((k + 1 : ℕ) : ℂ) * ((k + 1 : ℕ) + 1)) * (z : ℂ) =
          ((π * (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) + 1)) : ℝ) : ℂ) * (I * z) := by
        push_cast; ring
      rw [this, Complex.re_ofReal_mul, Complex.I_mul_re]
      change (π * (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) + 1))) * -z.im = _
      ring
    rw [hre, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hge : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) + 1) := by
      nlinarith
    have hneg : -π * z.im < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) z.im_pos
    nlinarith
  have hbound : ∀ z : ℍ,
      ‖∑' k : ℕ, cexp (π * I * (((k + 1 : ℕ) : ℂ) * ((k + 1 : ℕ) + 1)) * z)‖ ≤
      rexp (-π * z.im) / (1 - rexp (-π * z.im)) := fun z ↦ by
    have hlt : rexp (-π * z.im) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) z.im_pos)
    have hs : HasSum (fun k : ℕ ↦ rexp (-π * z.im) ^ (k + 1))
        (rexp (-π * z.im) / (1 - rexp (-π * z.im))) := by
      simp_rw [pow_succ', div_eq_mul_inv, hasSum_mul_left_iff (Real.exp_ne_zero _)]
      exact hasSum_geometric_of_lt_one (Real.exp_pos _).le hlt
    have hsum : Summable (fun k : ℕ ↦ ‖cexp (π * I * (((k + 1 : ℕ) : ℂ) * ((k + 1 : ℕ) + 1)) * z)‖) :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hnorm z) hs.summable
    exact (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_mono hs.summable (hnorm z)).trans_eq hs.tsum_eq)
  have hexp0 : Tendsto (fun z : ℍ ↦ rexp (-π * z.im)) atImInfty (𝓝 0) := by
    rw [UpperHalfPlane.atImInfty]
    exact (Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr pi_pos) tendsto_id)).comp tendsto_comap
  have hrhs : Tendsto (fun z : ℍ ↦ rexp (-π * z.im) / (1 - rexp (-π * z.im))) atImInfty (𝓝 0) := by
    have h := hexp0.div (tendsto_const_nhds.sub hexp0) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    simpa [Pi.div_def] using h
  exact squeeze_zero_norm hbound hrhs

lemma tendsto_uFn_atImInfty : Tendsto uFn atImInfty (𝓝 0) := by
  have hexp0 : Tendsto (fun z : ℍ ↦ cexp (π * I * z)) atImInfty (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ z : ℍ, ‖cexp (π * I * z)‖ = rexp (-π * z.im) := fun z ↦ by
      rw [Complex.norm_exp]
      have : (π * I * (z : ℂ)).re = -π * z.im := by
        rw [show (π * I * (z : ℂ)) = (π : ℂ) * (I * z) by ring,
          Complex.re_ofReal_mul, Complex.I_mul_re]
        change π * -z.im = -π * z.im
        ring
      rw [this]
    simp_rw [hnorm]
    rw [UpperHalfPlane.atImInfty]
    exact (Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr pi_pos) tendsto_id)).comp tendsto_comap
  have h1 := hexp0.mul (tendsto_jacobiTheta₂_half_atImInfty.pow 4)
  rw [zero_mul] at h1
  refine h1.congr fun z ↦ ?_
  simp only [uFn, th2, mul_pow, ← Complex.exp_nat_mul]
  congr 2; push_cast; ring

lemma tendsto_vFn_atImInfty : Tendsto vFn atImInfty (𝓝 1) := by
  have h := tendsto_th3_atImInfty.pow 4
  rw [one_pow] at h
  exact h

lemma tendsto_wFn_atImInfty : Tendsto wFn atImInfty (𝓝 1) := by
  have h := tendsto_th4_atImInfty.pow 4
  rw [one_pow] at h
  exact h

lemma uFn_sq_div_qParam_tendsto :
    Tendsto (fun z : ℍ ↦ uFn z ^ 2 / Periodic.qParam 1 z) atImInfty (𝓝 256) := by
  have h1 := (tendsto_jacobiTheta₂_half_atImInfty.pow 8)
  norm_num at h1
  refine h1.congr fun z ↦ ?_
  simp only [uFn, th2, mul_pow, Periodic.qParam, ofReal_one, div_one]
  have hne : cexp (2 * π * I * z) ≠ 0 := Complex.exp_ne_zero _
  have h2 : (cexp (π * I * z / 4) ^ 4) ^ 2 = cexp (2 * π * I * z) := by
    rw [← pow_mul, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [h2, ← pow_mul, mul_div_cancel_left₀ _ hne]

lemma jacobi_identity (z : ℍ) : wFn z = vFn z - uFn z := by
  let F : CuspForm 𝒮ℒ 4 := mkCuspFormSL 4 (fun τ ↦ (uFn τ - vFn τ + wFn τ) ^ 2)
    (by
      ext τ
      rw [SlashInvariantForm.slash_S_apply]
      have hS : UpperHalfPlane.mk _ τ.im_inv_neg_coe_pos = ModularGroup.S • τ := by
        rw [UpperHalfPlane.modular_S_smul]
      rw [hS, uFn_S, vFn_S, wFn_S]
      have hne : (τ : ℂ) ≠ 0 := τ.ne_zero
      field_simp [hne]; ring)
    (by
      ext τ
      rw [SL_slash_apply, UpperHalfPlane.modular_T_smul]
      have hT : (1 : ℝ) +ᵥ τ = ModularGroup.T • τ := by
        rw [UpperHalfPlane.modular_T_smul]
      rw [hT, uFn_T, vFn_T, wFn_T, denom_T_eq, one_zpow, mul_one]; ring)
    (((mdifferentiable_uFn.sub mdifferentiable_vFn).add mdifferentiable_wFn).pow 2)
    (by
      have h := ((tendsto_uFn_atImInfty.sub tendsto_vFn_atImInfty).add tendsto_wFn_atImInfty).pow 2
      norm_num at h
      exact h)
  have h0 : F z = 0 := cuspForm_eq_zero_of_weight_lt_twelve (by norm_num) F z
  have hsq : (uFn z - vFn z + wFn z) ^ 2 = 0 := h0
  have hlin : uFn z - vFn z + wFn z = 0 := sq_eq_zero_iff.mp hsq
  linear_combination hlin

lemma theta_E4_identity (z : ℍ) : uFn z ^ 2 + vFn z ^ 2 + wFn z ^ 2 = 2 * E₄ z := by
  let F : ModularForm 𝒮ℒ 4 := mkModularFormSL 4 (fun τ ↦ uFn τ ^ 2 + vFn τ ^ 2 + wFn τ ^ 2)
    (by
      ext τ
      rw [SlashInvariantForm.slash_S_apply]
      have hS : UpperHalfPlane.mk _ τ.im_inv_neg_coe_pos = ModularGroup.S • τ := by
        rw [UpperHalfPlane.modular_S_smul]
      rw [hS, uFn_S, vFn_S, wFn_S]
      have hne : (τ : ℂ) ≠ 0 := τ.ne_zero
      field_simp [hne]; ring)
    (by
      ext τ
      rw [SL_slash_apply, UpperHalfPlane.modular_T_smul]
      have hT : (1 : ℝ) +ᵥ τ = ModularGroup.T • τ := by
        rw [UpperHalfPlane.modular_T_smul]
      rw [hT, uFn_T, vFn_T, wFn_T, denom_T_eq, one_zpow, mul_one]; ring)
    (((mdifferentiable_uFn.pow 2).add (mdifferentiable_vFn.pow 2)).add (mdifferentiable_wFn.pow 2))
    (by
      have h := ((tendsto_uFn_atImInfty.pow 2).add (tendsto_vFn_atImInfty.pow 2)).add
        (tendsto_wFn_atImInfty.pow 2)
      norm_num at h
      refine Asymptotics.IsBigO.of_bound 3 ?_
      filter_upwards [h.eventually (Metric.ball_mem_nhds 2 one_pos)] with τ hτ
      rw [Pi.one_apply, Real.norm_of_nonneg zero_le_one, mul_one]
      have h1 : ‖(uFn τ ^ 2 + vFn τ ^ 2 + wFn τ ^ 2) - 2‖ < 1 := by rwa [Complex.dist_eq] at hτ
      have h2 := norm_sub_le ((uFn τ ^ 2 + vFn τ ^ 2 + wFn τ ^ 2) - 2) (-2)
      simp only [sub_neg_eq_add, sub_add_cancel, norm_neg, Complex.norm_ofNat] at h2
      linarith)
  have hF0 : (qExpansion 1 F).coeff 0 = 2 := by
    rw [qExpansion_coeff_zero one_pos
      (ModularFormClass.analyticAt_cuspFunction_zero (f := F) one_pos one_mem_strictPeriods_SL)
      (SlashInvariantFormClass.periodic_comp_ofComplex (f := F) one_mem_strictPeriods_SL)]
    have h := ((tendsto_uFn_atImInfty.pow 2).add (tendsto_vFn_atImInfty.pow 2)).add
      (tendsto_wFn_atImInfty.pow 2)
    norm_num at h
    exact h.limUnder_eq
  let G : ModularForm 𝒮ℒ 4 := F - (2 : ℂ) • E₄
  have hqG : qExpansion 1 G = qExpansion 1 F - (2 : ℂ) • qExpansion 1 E₄ := by
    have h1 := ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL F ((2 : ℂ) • E₄)
    have h2 := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (2 : ℂ) E₄
    simpa [G, FunLike.coe_sub, FunLike.coe_smul] using h1.trans (by rw [FunLike.coe_smul, h2])
  have hG0 : (qExpansion 1 G).coeff 0 = 0 := by
    rw [hqG, map_sub, map_smul, smul_eq_mul, hF0,
      E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩]
    norm_num
  have hGzero : (toCuspForm G hG0) z = 0 :=
    cuspForm_eq_zero_of_weight_lt_twelve (by norm_num) (toCuspForm G hG0) z
  have hsub : F z - 2 * E₄ z = 0 := hGzero
  exact sub_eq_zero.mp hsub

lemma theta_discriminant_identity (z : ℍ) :
    (uFn z * vFn z * wFn z) ^ 2 = 256 * ModularForm.discriminant z := by
  let F : CuspForm 𝒮ℒ 12 := mkCuspFormSL 12 (fun τ ↦ (uFn τ * vFn τ * wFn τ) ^ 2)
    (by
      ext τ
      rw [SlashInvariantForm.slash_S_apply]
      have hS : UpperHalfPlane.mk _ τ.im_inv_neg_coe_pos = ModularGroup.S • τ := by
        rw [UpperHalfPlane.modular_S_smul]
      rw [hS, uFn_S, vFn_S, wFn_S]
      have hne : (τ : ℂ) ≠ 0 := τ.ne_zero
      field_simp [hne])
    (by
      ext τ
      rw [SL_slash_apply, UpperHalfPlane.modular_T_smul]
      have hT : (1 : ℝ) +ᵥ τ = ModularGroup.T • τ := by
        rw [UpperHalfPlane.modular_T_smul]
      rw [hT, uFn_T, vFn_T, wFn_T, denom_T_eq, one_zpow, mul_one]; ring)
    (((mdifferentiable_uFn.mul mdifferentiable_vFn).mul mdifferentiable_wFn).pow 2)
    (by
      have h := ((tendsto_uFn_atImInfty.mul tendsto_vFn_atImInfty).mul tendsto_wFn_atImInfty).pow 2
      norm_num at h
      exact h)
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve F
  have hc_apply : ∀ τ : ℍ, (uFn τ * vFn τ * wFn τ) ^ 2 = c * ModularForm.discriminant τ := fun τ ↦
    (congr_fun (congr_arg DFunLike.coe hc) τ).symm
  have hlhs : Tendsto (fun τ : ℍ ↦ (uFn τ * vFn τ * wFn τ) ^ 2 / Periodic.qParam 1 τ)
      atImInfty (𝓝 256) := by
    have h1 := (uFn_sq_div_qParam_tendsto.mul (tendsto_vFn_atImInfty.pow 2)).mul
      (tendsto_wFn_atImInfty.pow 2)
    norm_num at h1
    refine h1.congr fun τ ↦ ?_
    ring
  have hrhs : Tendsto (fun τ : ℍ ↦ c * ModularForm.discriminant τ / Periodic.qParam 1 τ)
      atImInfty (𝓝 c) := by
    have h1 := tendsto_atImInfty_tprod_one_sub_eta_q_pow.const_mul c
    rw [mul_one] at h1
    refine h1.congr fun τ ↦ ?_
    have hq_ne : Periodic.qParam 1 τ ≠ 0 := Complex.exp_ne_zero _
    rw [discriminant_eq_q_prod, mul_div_assoc, mul_div_cancel_left₀ _ hq_ne]
  have hc_eq : c = 256 := tendsto_nhds_unique (hrhs.congr fun τ ↦ by rw [← hc_apply τ]) hlhs
  rw [hc_apply z, hc_eq]

noncomputable def jFn (z : ℍ) : ℂ := E₄ z ^ 3 / ModularForm.discriminant z

lemma jFn_SL_invariant (γ : SL(2, ℤ)) (z : ℍ) : jFn (γ • z) = jFn z := by
  unfold jFn
  have hE4 : ((E₄ : ℍ → ℂ) ∣[(4 : ℤ)] γ) z = E₄ z := congr_fun (slash_action_eqn E₄ _ ⟨γ, rfl⟩) z
  have hΔ : (ModularForm.discriminant ∣[(12 : ℤ)] γ) z = ModularForm.discriminant z :=
    congr_fun (slash_action_eqn CuspForm.discriminant _ ⟨γ, rfl⟩) z
  rw [SL_slash_apply] at hE4 hΔ
  have hd : denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero γ z
  have hE4' : E₄ (γ • z) = E₄ z * (denom γ z) ^ 4 := by
    have := congr_arg (· * (denom γ z) ^ 4) hE4
    simp only [zpow_neg, zpow_ofNat, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 4 hd), mul_one] at this
    exact this
  have hΔ' : ModularForm.discriminant (γ • z) = ModularForm.discriminant z * (denom γ z) ^ 12 := by
    have := congr_arg (· * (denom γ z) ^ 12) hΔ
    simp only [zpow_neg, zpow_ofNat, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 12 hd), mul_one] at this
    exact this
  rw [hE4', hΔ', mul_pow, ← pow_mul]
  exact mul_div_mul_right _ _ (pow_ne_zero 12 hd)

lemma isAlgebraic_f_of_isAlgebraic_j (n : ℕ) (hn : 1 ≤ n)
    (hj : IsAlgebraic ℚ (jFn ⟨1 + I * Real.sqrt n, by
      simp [Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < n))]⟩)) :
    IsAlgebraic ℚ (f n) := by
  let z : ℍ := ⟨1 + I * Real.sqrt n, by
    simp [Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < n))]⟩
  have hv_ne : vFn z ≠ 0 := by
    intro hv0
    have h := theta_discriminant_identity z
    rw [hv0, mul_zero, zero_mul, zero_pow two_ne_zero] at h
    exact mul_ne_zero (by norm_num) (discriminant_ne_zero z) h.symm
  have hth3_ne : th3 z ≠ 0 := fun h ↦ hv_ne (by simp [vFn, h])
  have hq_eq : nome n = cexp (π * I * z) := by
    simp only [nome, z, UpperHalfPlane.coe_mk, mul_add, mul_one, Complex.exp_add,
      Complex.exp_pi_mul_I, neg_one_mul]
    rw [show π * I * (I * (Real.sqrt n : ℂ)) = ((-Real.pi * Real.sqrt n : ℝ) : ℂ) by
      push_cast; ring_nf; rw [I_sq]; ring]
    simp [Complex.ofReal_exp]
  have hth3_eq : theta3 (nome n) = th3 z := by
    rw [th3, ← jacobiTheta_eq_jacobiTheta₂, jacobiTheta_eq_tsum_nat z.im_pos, theta3, hq_eq]
    congr 1; congr 1; refine tsum_congr fun k ↦ ?_
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hth2_pow : theta2 (nome n) ^ 4 = uFn z := by
    have hq_ne : nome n ≠ 0 := by
      rw [hq_eq]; exact Complex.exp_ne_zero _
    have hcpow : (nome n ^ ((1 : ℂ) / 4)) ^ 4 = nome n := by
      rw [cpow_def_of_ne_zero hq_ne, ← Complex.exp_nat_mul]
      have : (4 : ℕ) * (Complex.log (nome n) * ((1 : ℂ) / 4)) = Complex.log (nome n) := by
        push_cast; ring
      rw [this, Complex.exp_log hq_ne]
    simp only [theta2, uFn, th2, mul_pow, hcpow,
      jacobiTheta₂_half_eq_two_mul_tsum_nat z.im_pos]
    rw [hq_eq, ← Complex.exp_nat_mul]
    have hexp : (4 : ℕ) * (π * I * (z : ℂ) / 4) = π * I * z := by push_cast; ring
    rw [hexp]
    have hsum : (∑' k : ℕ, cexp (π * I * z) ^ (k * (k + 1))) =
        ∑' k : ℕ, cexp (π * I * ((k : ℂ) * (k + 1)) * z) := by
      refine tsum_congr fun k ↦ ?_
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hsum]; ring
  have hf_pow : f n ^ 4 = uFn z / vFn z := by
    rw [f, div_pow, hth2_pow, hth3_eq, vFn]
  apply isAlgebraic_of_pow_pos (by norm_num : 0 < 4)
  rw [hf_pow]
  set lam : ℂ := uFn z / vFn z
  have hlam_eq : 256 * (1 - lam + lam ^ 2) ^ 3 - jFn z * lam ^ 2 * (1 - lam) ^ 2 = 0 := by
    have h1 := jacobi_identity z
    have h2 := theta_E4_identity z
    have h3 := theta_discriminant_identity z
    have hΔ := discriminant_ne_zero z
    have hw_div : wFn z / vFn z = 1 - lam := by
      rw [h1, sub_div, div_self hv_ne]
    have hnum : (uFn z ^ 2 + vFn z ^ 2 + wFn z ^ 2) ^ 3 = 8 * E₄ z ^ 3 := by
      rw [h2]; ring
    have hpoly : 2 * (1 - lam + lam ^ 2) = (uFn z ^ 2 + vFn z ^ 2 + wFn z ^ 2) / vFn z ^ 2 := by
      rw [h1]
      simp only [lam]
      field_simp [hv_ne]; ring
    have hprod : lam ^ 2 * (1 - lam) ^ 2 = (uFn z * vFn z * wFn z) ^ 2 / vFn z ^ 6 := by
      rw [h1]
      simp only [lam]
      field_simp [hv_ne]
    have hkey : (2 * (1 - lam + lam ^ 2)) ^ 3 / (lam ^ 2 * (1 - lam) ^ 2) = jFn z / 32 := by
      rw [hpoly, hprod, div_pow, ← pow_mul, hnum, h3, jFn]
      field_simp [hv_ne, hΔ]; ring
    have hden_ne : lam ^ 2 * (1 - lam) ^ 2 ≠ 0 := by
      rw [hprod]
      exact div_ne_zero (by rw [h3]; exact mul_ne_zero (by norm_num) hΔ) (pow_ne_zero 6 hv_ne)
    have := (div_eq_iff hden_ne).mp hkey
    linear_combination 32 * this
  let P : Polynomial ℂ :=
    Polynomial.C 256 * (1 - Polynomial.X + Polynomial.X ^ 2) ^ 3 -
    Polynomial.C (jFn z) * Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2
  apply isAlgebraic_of_poly_root P
  · intro hP0
    have h6 := congr_arg (fun p : Polynomial ℂ ↦ p.coeff 6) hP0
    have hdeg1 : ((1 - Polynomial.X + Polynomial.X ^ 2 : Polynomial ℂ) ^ 3).coeff 6 = 1 := by
      have h : (1 - Polynomial.X + Polynomial.X ^ 2 : Polynomial ℂ) ^ 3 =
          1 - 3 * Polynomial.X + 6 * Polynomial.X ^ 2 - 7 * Polynomial.X ^ 3 +
          6 * Polynomial.X ^ 4 - 3 * Polynomial.X ^ 5 + Polynomial.X ^ 6 := by ring
      rw [h]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
    have hdeg2 : (Polynomial.X ^ 2 * (1 - Polynomial.X : Polynomial ℂ) ^ 2).coeff 6 = 0 := by
      have h : Polynomial.X ^ 2 * (1 - Polynomial.X : Polynomial ℂ) ^ 2 =
          Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by ring
      rw [h]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc, hdeg1, hdeg2,
      mul_one, mul_zero, sub_zero, Polynomial.coeff_zero] at h6
    norm_num at h6
  · intro k
    have hP_exp : P =
        Polynomial.C 256 * (1 - 3 * Polynomial.X + 6 * Polynomial.X ^ 2 -
          7 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 4 - 3 * Polynomial.X ^ 5 + Polynomial.X ^ 6) -
        Polynomial.C (jFn z) * (Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4) := by
      simp only [P]; ring
    rw [hP_exp]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_mul_X, Polynomial.coeff_X_pow, Polynomial.coeff_one,
      Polynomial.coeff_X, Polynomial.coeff_ofNat_mul]
    repeat first
      | exact hj
      | exact isAlgebraic_natCast _
      | exact isAlgebraic_one
      | exact isAlgebraic_zero
      | apply isAlgebraic_sub
      | apply isAlgebraic_add
      | apply isAlgebraic_mul
      | (split_ifs <;> first | exact isAlgebraic_one | exact isAlgebraic_zero)
  · simp [P, hlam_eq]

/-! ### Section 4: Algebraic Taylor series and q-expansions of E4, Delta, j -/

lemma isAlgebraic_div {x y : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (x / y) := by
  by_cases hy0 : y = 0
  · simp [hy0, isAlgebraic_zero]
  · have hyinv : IsAlgebraic ℚ y⁻¹ := by
      apply isAlgebraic_of_poly_root (Polynomial.C y * Polynomial.X - 1)
      · intro h0
        have := congr_arg (fun p : Polynomial ℂ ↦ p.coeff 1) h0
        simp [Polynomial.coeff_one, hy0] at this
      · intro k
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_one]
        apply isAlgebraic_sub
        · apply isAlgebraic_mul hy
          split_ifs
          · exact isAlgebraic_one
          · exact isAlgebraic_zero
        · split_ifs
          · exact isAlgebraic_one
          · exact isAlgebraic_zero
      · simp [mul_inv_cancel₀ hy0]
    rw [div_eq_mul_inv]
    exact isAlgebraic_mul hx hyinv

def HasAlgTaylor (g : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ g 0 ∧ ∀ m : ℕ, IsAlgebraic ℚ (iteratedDeriv m g 0)

lemma hasAlgTaylor_congr {f g : ℂ → ℂ} (hfg : f =ᶠ[𝓝 0] g) (hf : HasAlgTaylor f) :
    HasAlgTaylor g := by
  refine ⟨hf.1.congr hfg, fun m ↦ ?_⟩
  rw [← hfg.iteratedDeriv_eq m]
  exact hf.2 m

lemma hasAlgTaylor_const {c : ℂ} (hc : IsAlgebraic ℚ c) : HasAlgTaylor (fun _ ↦ c) := by
  refine ⟨analyticAt_const, fun m ↦ ?_⟩
  cases m with
  | zero => simpa using hc
  | succ m =>
    rw [iteratedDeriv_succ', deriv_const']
    simp [isAlgebraic_zero]

lemma hasAlgTaylor_id : HasAlgTaylor id := by
  refine ⟨analyticAt_id, fun m ↦ ?_⟩
  cases m with
  | zero => simp [isAlgebraic_zero]
  | succ m =>
    cases m with
    | zero => simp [isAlgebraic_one]
    | succ m =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have h1 : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := by ext; simp
      rw [h1, deriv_const']
      simp [isAlgebraic_zero]

lemma hasAlgTaylor_add {f g : ℂ → ℂ} (hf : HasAlgTaylor f) (hg : HasAlgTaylor g) :
    HasAlgTaylor (fun z ↦ f z + g z) := by
  refine ⟨hf.1.add hg.1, fun m ↦ ?_⟩
  rw [show (fun z ↦ f z + g z) = f + g from rfl,
    iteratedDeriv_add hf.1.contDiffAt hg.1.contDiffAt]
  exact isAlgebraic_add (hf.2 m) (hg.2 m)

lemma hasAlgTaylor_sub {f g : ℂ → ℂ} (hf : HasAlgTaylor f) (hg : HasAlgTaylor g) :
    HasAlgTaylor (fun z ↦ f z - g z) := by
  refine ⟨hf.1.sub hg.1, fun m ↦ ?_⟩
  rw [show (fun z ↦ f z - g z) = f - g from rfl,
    iteratedDeriv_sub hf.1.contDiffAt hg.1.contDiffAt]
  exact isAlgebraic_sub (hf.2 m) (hg.2 m)

lemma hasAlgTaylor_mul {f g : ℂ → ℂ} (hf : HasAlgTaylor f) (hg : HasAlgTaylor g) :
    HasAlgTaylor (fun z ↦ f z * g z) := by
  refine ⟨hf.1.mul hg.1, fun m ↦ ?_⟩
  rw [show (fun z ↦ f z * g z) = f * g from rfl,
    iteratedDeriv_mul hf.1.contDiffAt hg.1.contDiffAt]
  refine isAlgebraic_finset_sum _ _ fun i _ ↦ ?_
  exact isAlgebraic_mul (isAlgebraic_mul (isAlgebraic_natCast _) (hf.2 i)) (hg.2 (m - i))

lemma hasAlgTaylor_pow {f : ℂ → ℂ} (hf : HasAlgTaylor f) (r : ℕ) :
    HasAlgTaylor (fun z ↦ f z ^ r) := by
  induction r with
  | zero => simpa using hasAlgTaylor_const isAlgebraic_one
  | succ r ih =>
    simpa [pow_succ] using hasAlgTaylor_mul ih hf

lemma hasAlgTaylor_div {f g : ℂ → ℂ} (hf : HasAlgTaylor f) (hg : HasAlgTaylor g) (hg0 : g 0 ≠ 0) :
    HasAlgTaylor (fun z ↦ f z / g z) := by
  have han : AnalyticAt ℂ (fun z ↦ f z / g z) 0 := hf.1.div hg.1 hg0
  refine ⟨han, fun m ↦ ?_⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hmul_eq : (fun z ↦ f z / g z) * g =ᶠ[𝓝 0] f := by
      filter_upwards [hg.1.continuousAt.eventually_ne hg0] with z hz
      exact div_mul_cancel₀ (f z) hz
    have hderiv : iteratedDeriv m ((fun z ↦ f z / g z) * g) 0 = iteratedDeriv m f 0 :=
      hmul_eq.iteratedDeriv_eq m
    rw [iteratedDeriv_mul han.contDiffAt hg.1.contDiffAt, Finset.sum_range_succ] at hderiv
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero] at hderiv
    have hsum_alg : IsAlgebraic ℚ
        (∑ i ∈ Finset.range m,
          (m.choose i : ℂ) * iteratedDeriv i (fun z ↦ f z / g z) 0 * iteratedDeriv (m - i) g 0) :=
      isAlgebraic_finset_sum _ _ fun i hi ↦
        isAlgebraic_mul (isAlgebraic_mul (isAlgebraic_natCast _)
          (ih i (Finset.mem_range.mp hi))) (hg.2 (m - i))
    have hterm : iteratedDeriv m (fun z ↦ f z / g z) 0 =
        (iteratedDeriv m f 0 -
          ∑ i ∈ Finset.range m,
            (m.choose i : ℂ) * iteratedDeriv i (fun z ↦ f z / g z) 0 *
              iteratedDeriv (m - i) g 0) / g 0 := by
      rw [eq_div_iff hg0]
      linear_combination hderiv
    rw [hterm]
    exact isAlgebraic_div (isAlgebraic_sub (hf.2 m) hsum_alg) (hg.2 0)

lemma hasFPowerSeriesAt_of_analyticAt_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    HasFPowerSeriesAt f
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0) 0 := by
  obtain ⟨r, hr_pos, hdiff⟩ : ∃ r : ℝ, 0 < r ∧ DifferentiableOn ℂ f (Metric.ball 0 r) := by
    obtain ⟨s, hs, han⟩ := hf.eventually_analyticAt.exists_mem
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
    exact ⟨r, hr, fun z hz ↦ (han z (hsub hz)).differentiableAt.differentiableWithinAt⟩
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr_pos] with z hz
  simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
  have hsum := hasSum_taylorSeries_on_ball hdiff hz
  simp only [sub_zero] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  ring

lemma iteratedDeriv_eq_of_hasFPowerSeriesAt_ofScalars {f : ℂ → ℂ} {s : ℕ → ℂ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ s) 0) (m : ℕ) :
    iteratedDeriv m f 0 = (m.factorial : ℂ) * s m := by
  have h1 := hasFPowerSeriesAt_of_analyticAt_zero hf.analyticAt
  have heq : FormalMultilinearSeries.ofScalars ℂ s =
      FormalMultilinearSeries.ofScalars ℂ (fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0) :=
    hf.eq_formalMultilinearSeries h1
  have hcoeff : s m = (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0 := by
    simpa [FormalMultilinearSeries.coeff_ofScalars] using congr_arg (fun p ↦ p.coeff m) heq
  have hne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [hcoeff, mul_inv_cancel_left₀ hne]

lemma hasAlgTaylor_comp_mul_pow {f : ℂ → ℂ} (hf : HasAlgTaylor f) {c : ℂ} (hc : IsAlgebraic ℚ c)
    {d : ℕ} (hd : 0 < d) :
    HasAlgTaylor (fun t ↦ f (c * t ^ d)) := by
  let sf : ℕ → ℂ := fun m ↦ (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0
  have hpf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ sf) 0 :=
    hasFPowerSeriesAt_of_analyticAt_zero hf.1
  let sg : ℕ → ℂ := fun k ↦ if d ∣ k then sf (k / d) * c ^ (k / d) else 0
  have hpg : HasFPowerSeriesAt (fun t ↦ f (c * t ^ d)) (FormalMultilinearSeries.ofScalars ℂ sg) 0 := by
    rw [hasFPowerSeriesAt_iff] at hpf ⊢
    have hcont : Tendsto (fun t : ℂ ↦ c * t ^ d) (𝓝 0) (𝓝 0) := by
      have : Tendsto (fun t : ℂ ↦ c * t ^ d) (𝓝 0) (𝓝 (c * (0 : ℂ) ^ d)) :=
        tendsto_const_nhds.mul (tendsto_id.pow d)
      simpa [zero_pow hd.ne'] using this
    filter_upwards [hcont.eventually hpf] with t ht
    simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul] at ht ⊢
    have hinj : Function.Injective (fun m : ℕ ↦ m * d) :=
      fun a b hab ↦ Nat.eq_of_mul_eq_mul_right hd hab
    have hrew : (fun m : ℕ ↦ t ^ (m * d) * sg (m * d)) =
        fun m : ℕ ↦ (c * t ^ d) ^ m * sf m := by
      ext m
      simp only [sg, dvd_mul_left, ↓reduceIte, Nat.mul_div_cancel m hd, mul_pow, ← pow_mul,
        mul_comm d m]
      ring
    have hzero : ∀ k ∉ Set.range (fun m : ℕ ↦ m * d), t ^ k * sg k = 0 := by
      intro k hk
      simp only [sg]
      have hndvd : ¬ d ∣ k := by
        rintro ⟨m, rfl⟩
        exact hk ⟨m, mul_comm m d⟩
      simp [hndvd]
    exact (hinj.hasSum_iff hzero).mp (ht.congr_fun fun m ↦ congr_fun hrew m)
  refine ⟨hpg.analyticAt, fun k ↦ ?_⟩
  rw [iteratedDeriv_eq_of_hasFPowerSeriesAt_ofScalars hpg k]
  apply isAlgebraic_mul (isAlgebraic_natCast _)
  simp only [sg, sf]
  split_ifs
  · rw [← one_div]
    exact isAlgebraic_mul
      (isAlgebraic_mul (isAlgebraic_div isAlgebraic_one (isAlgebraic_natCast _)) (hf.2 _))
      (isAlgebraic_pow hc _)
  · exact isAlgebraic_zero

lemma hasAlgTaylor_of_pow_mul_comp_pow {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) {L n : ℕ} (hn : 0 < n)
    (h : HasAlgTaylor (fun t ↦ t ^ L * g (t ^ n))) :
    HasAlgTaylor g := by
  let sg : ℕ → ℂ := fun m ↦ (m.factorial : ℂ)⁻¹ * iteratedDeriv m g 0
  have hpg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ sg) 0 :=
    hasFPowerSeriesAt_of_analyticAt_zero hg
  let sh : ℕ → ℂ := fun k ↦ if L ≤ k ∧ n ∣ (k - L) then sg ((k - L) / n) else 0
  have hph : HasFPowerSeriesAt (fun t ↦ t ^ L * g (t ^ n))
      (FormalMultilinearSeries.ofScalars ℂ sh) 0 := by
    rw [hasFPowerSeriesAt_iff] at hpg ⊢
    have hcont : Tendsto (fun t : ℂ ↦ t ^ n) (𝓝 0) (𝓝 0) := by
      simpa [zero_pow hn.ne'] using (tendsto_id : Tendsto (fun t : ℂ ↦ t) (𝓝 0) (𝓝 0)).pow n
    filter_upwards [hcont.eventually hpg] with t ht
    simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul] at ht ⊢
    have ht' := ht.mul_left (t ^ L)
    have hinj : Function.Injective (fun m : ℕ ↦ L + m * n) :=
      fun a b hab ↦ Nat.eq_of_mul_eq_mul_right hn (Nat.add_left_cancel hab)
    have hrew : (fun m : ℕ ↦ t ^ (L + m * n) * sh (L + m * n)) =
        fun m : ℕ ↦ t ^ L * ((t ^ n) ^ m * sg m) := by
      ext m
      simp only [sh, Nat.le_add_right, Nat.add_sub_cancel_left, dvd_mul_left, and_self,
        ↓reduceIte, Nat.mul_div_cancel m hn, pow_add, pow_mul, mul_comm n m]
      ring
    have hzero : ∀ k ∉ Set.range (fun m : ℕ ↦ L + m * n), t ^ k * sh k = 0 := by
      intro k hk
      simp only [sh]
      have hnot : ¬ (L ≤ k ∧ n ∣ (k - L)) := by
        rintro ⟨hle, ⟨m, hm⟩⟩
        exact hk ⟨m, by dsimp only; rw [mul_comm m n, ← hm]; omega⟩
      simp [hnot]
    exact (hinj.hasSum_iff hzero).mp (ht'.congr_fun fun m ↦ congr_fun hrew m)
  refine ⟨hg, fun m ↦ ?_⟩
  have hEq := iteratedDeriv_eq_of_hasFPowerSeriesAt_ofScalars hph (L + m * n)
  simp only [sh, Nat.le_add_right, Nat.add_sub_cancel_left, dvd_mul_left, and_self, ↓reduceIte,
    Nat.mul_div_cancel m hn, sg] at hEq
  have hfac1 : ((L + m * n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsol : iteratedDeriv m g 0 =
      (m.factorial : ℂ) * ((L + m * n).factorial : ℂ)⁻¹ *
      iteratedDeriv (L + m * n) (fun t ↦ t ^ L * g (t ^ n)) 0 := by
    rw [hEq]
    field_simp [hfac1, hfac2]
  rw [hsol, ← one_div]
  exact isAlgebraic_mul
    (isAlgebraic_mul (isAlgebraic_natCast _) (isAlgebraic_div isAlgebraic_one (isAlgebraic_natCast _)))
    (h.2 (L + m * n))

lemma hasAlgTaylor_cuspFunction_E {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    HasAlgTaylor (cuspFunction 1 (E hk)) := by
  refine ⟨ModularFormClass.analyticAt_cuspFunction_zero (f := E hk) one_pos one_mem_strictPeriods_SL,
    fun m ↦ ?_⟩
  have hq := E_qExpansion_coeff hk hk2 m
  rw [qExpansion_coeff] at hq
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hsol : iteratedDeriv m (cuspFunction 1 (E hk)) 0 =
      (m.factorial : ℂ) * (if m = 0 then (1 : ℂ) else
        -(2 * k / _root_.bernoulli k : ℂ) * (ArithmeticFunction.sigma (k - 1) m)) := by
    rw [← hq, mul_inv_cancel_left₀ hfac]
  rw [hsol]
  apply isAlgebraic_mul (isAlgebraic_natCast _)
  split_ifs
  · exact isAlgebraic_one
  · apply isAlgebraic_mul
    · apply isAlgebraic_neg
      exact isAlgebraic_div (isAlgebraic_mul (isAlgebraic_natCast 2) (isAlgebraic_natCast k))
        (isAlgebraic_ratCast_complex (_root_.bernoulli k))
    · exact isAlgebraic_natCast _

lemma hasAlgTaylor_cuspFunction_E4 : HasAlgTaylor (cuspFunction 1 E₄) :=
  hasAlgTaylor_cuspFunction_E (by norm_num) ⟨2, rfl⟩

lemma hasAlgTaylor_cuspFunction_E6 : HasAlgTaylor (cuspFunction 1 E₆) :=
  hasAlgTaylor_cuspFunction_E (by norm_num) ⟨3, rfl⟩

lemma hasAlgTaylor_cuspFunction_discriminant :
    HasAlgTaylor (cuspFunction 1 ModularForm.discriminant) := by
  have hEq : cuspFunction 1 ModularForm.discriminant =ᶠ[𝓝 0]
      fun q ↦ (cuspFunction 1 E₄ q ^ 3 - cuspFunction 1 E₆ q ^ 2) / 1728 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
    by_cases hq0 : q = 0
    · subst hq0
      have hΔ0 : cuspFunction 1 ModularForm.discriminant 0 = 0 :=
        CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
      have h40 : cuspFunction 1 E₄ 0 = 1 := by
        simpa [qExpansion_coeff] using E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
      have h60 : cuspFunction 1 E₆ 0 = 1 := by
        simpa [qExpansion_coeff] using E_qExpansion_coeff_zero (by norm_num : 3 ≤ 6) ⟨3, rfl⟩
      rw [hΔ0, h40, h60]; norm_num
    · have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos
        (by simpa [dist_zero_right] using hq) hq0
      let τ : ℍ := ⟨_, him⟩
      have h1 : cuspFunction 1 ModularForm.discriminant q = ModularForm.discriminant τ := by
        simp [cuspFunction, Periodic.cuspFunction_eq_of_nonzero 1 _ hq0,
          ofComplex_apply_of_im_pos him, τ]
      have h2 : cuspFunction 1 E₄ q = E₄ τ := by
        simp [cuspFunction, Periodic.cuspFunction_eq_of_nonzero 1 _ hq0,
          ofComplex_apply_of_im_pos him, τ]
      have h3 : cuspFunction 1 E₆ q = E₆ τ := by
        simp [cuspFunction, Periodic.cuspFunction_eq_of_nonzero 1 _ hq0,
          ofComplex_apply_of_im_pos him, τ]
      rw [h1, h2, h3, discriminant_eq_E₄_cube_sub_E₆_sq]
  exact hasAlgTaylor_congr hEq.symm
    (hasAlgTaylor_div
      (hasAlgTaylor_sub (hasAlgTaylor_pow hasAlgTaylor_cuspFunction_E4 3)
        (hasAlgTaylor_pow hasAlgTaylor_cuspFunction_E6 2))
      (hasAlgTaylor_const (isAlgebraic_natCast 1728))
      (by norm_num))

noncomputable def deltaDivQ (q : ℂ) : ℂ :=
  if q = 0 then 1 else cuspFunction 1 ModularForm.discriminant q / q

lemma deltaDivQ_eq_tprod {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) :
    deltaDivQ q = ∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24 := by
  by_cases hq0 : q = 0
  · subst hq0; simp [deltaDivQ]
  · simp only [deltaDivQ, hq0, ↓reduceIte, discriminant_cuspFunction_eqOn hq,
      mul_div_cancel_left₀ _ hq0]

lemma deltaDivQ_ne_zero {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) : deltaDivQ q ≠ 0 := by
  by_cases hq0 : q = 0
  · simp [deltaDivQ, hq0]
  · simp only [deltaDivQ, hq0, ↓reduceIte]
    have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (by simpa [dist_zero_right] using hq) hq0
    have hval : cuspFunction 1 ModularForm.discriminant q = ModularForm.discriminant ⟨_, him⟩ := by
      simp [cuspFunction, Periodic.cuspFunction_eq_of_nonzero 1 _ hq0,
        ofComplex_apply_of_im_pos him]
    rw [hval]
    exact div_ne_zero (discriminant_ne_zero ⟨_, him⟩) hq0

lemma analyticAt_deltaDivQ_zero : AnalyticAt ℂ deltaDivQ 0 := by
  have hdiff : DifferentiableOn ℂ (fun q : ℂ ↦ ∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24)
      (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_tprod_one_sub_pow_pow 24
  have han : AnalyticAt ℂ (fun q : ℂ ↦ ∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24) 0 :=
    hdiff.analyticAt (Metric.ball_mem_nhds (0 : ℂ) one_pos)
  refine han.congr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
  exact (deltaDivQ_eq_tprod hq).symm

lemma hasAlgTaylor_deltaDivQ : HasAlgTaylor deltaDivQ := by
  apply hasAlgTaylor_of_pow_mul_comp_pow analyticAt_deltaDivQ_zero (L := 1) (n := 1) one_pos
  have hEq : (fun t : ℂ ↦ t ^ 1 * deltaDivQ (t ^ 1)) =ᶠ[𝓝 0] cuspFunction 1 ModularForm.discriminant := by
    filter_upwards with t
    simp only [pow_one]
    by_cases ht : t = 0
    · subst ht
      simpa using (CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos
        one_mem_strictPeriods_SL).symm
    · simp [deltaDivQ, ht, mul_div_cancel₀ _ ht]
  exact hasAlgTaylor_congr hEq.symm hasAlgTaylor_cuspFunction_discriminant

noncomputable def jCusp (q : ℂ) : ℂ :=
  cuspFunction 1 E₄ q ^ 3 / deltaDivQ q

lemma hasAlgTaylor_jCusp : HasAlgTaylor jCusp :=
  hasAlgTaylor_div (hasAlgTaylor_pow hasAlgTaylor_cuspFunction_E4 3)
    hasAlgTaylor_deltaDivQ (by simp [deltaDivQ])

lemma jCusp_zero : jCusp 0 = 1 := by
  have h40 : cuspFunction 1 E₄ 0 = 1 := by
    simpa [qExpansion_coeff] using E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
  simp [jCusp, deltaDivQ, h40]

lemma jCusp_qParam (z : ℍ) : jCusp (Periodic.qParam 1 z) = Periodic.qParam 1 z * jFn z := by
  have hq_ne : Periodic.qParam 1 z ≠ 0 := Complex.exp_ne_zero _
  have hE4 : cuspFunction 1 E₄ (Periodic.qParam 1 z) = E₄ z :=
    eq_cuspFunction z one_ne_zero
      (SlashInvariantFormClass.periodic_comp_ofComplex (f := E₄) one_mem_strictPeriods_SL)
  have hΔ : cuspFunction 1 ModularForm.discriminant (Periodic.qParam 1 z) =
      ModularForm.discriminant z :=
    eq_cuspFunction z one_ne_zero
      (SlashInvariantFormClass.periodic_comp_ofComplex (f := CuspForm.discriminant)
        one_mem_strictPeriods_SL)
  simp only [jCusp, deltaDivQ, hq_ne, ↓reduceIte, hE4, hΔ, jFn]
  field_simp [hq_ne, discriminant_ne_zero z]

/-! ### Section 5: Hermite normal form for primitive determinant-n matrices -/

structure UpperTri (n : ℕ) where
  a : ℕ
  d : ℕ
  b : ℕ
  ha : 0 < a
  hd : 0 < d
  had : a * d = n
  hb : b < d
  hprim : Nat.gcd a (Nat.gcd b d) = 1
  deriving DecidableEq

noncomputable def upperTriFinset (n : ℕ) : Finset (UpperTri n) :=
  (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n) ×ˢ Finset.range n).filter
    fun x ↦ x.1.1 * x.1.2 = n ∧ x.2 < x.1.2 ∧ Nat.gcd x.1.1 (Nat.gcd x.2 x.1.2) = 1).attach.image
    fun ⟨⟨⟨a, d⟩, b⟩, hx⟩ ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hx
      exact ⟨a, d, b, by omega, by omega, hx.2.1, hx.2.2.1, hx.2.2.2⟩

lemma mem_upperTriFinset {n : ℕ} (α : UpperTri n) : α ∈ upperTriFinset n := by
  unfold upperTriFinset
  rw [Finset.mem_image]
  have hmem : ((α.a, α.d), α.b) ∈
      (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n) ×ˢ Finset.range n).filter
        fun x ↦ x.1.1 * x.1.2 = n ∧ x.2 < x.1.2 ∧ Nat.gcd x.1.1 (Nat.gcd x.2 x.1.2) = 1) := by
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    have ha_le : α.a ≤ n := (Nat.le_mul_of_pos_right α.a α.hd).trans_eq α.had
    have hd_le : α.d ≤ n := (Nat.le_mul_of_pos_left α.d α.ha).trans_eq α.had
    exact ⟨⟨⟨⟨α.ha, ha_le⟩, ⟨α.hd, hd_le⟩⟩, lt_of_lt_of_le α.hb hd_le⟩, α.had, α.hb, α.hprim⟩
  exact ⟨⟨((α.a, α.d), α.b), hmem⟩, Finset.mem_attach _ _, rfl⟩

def UpperTri.mat {n : ℕ} (α : UpperTri n) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(α.a : ℤ), (α.b : ℤ); 0, (α.d : ℤ)]

noncomputable def UpperTri.act {n : ℕ} (α : UpperTri n) (z : ℍ) : ℍ :=
  ⟨((α.a : ℂ) * z + (α.b : ℂ)) / (α.d : ℂ), by
    have hd : (0 : ℝ) < (α.d : ℝ) := Nat.cast_pos.mpr α.hd
    have ha : (0 : ℝ) < (α.a : ℝ) := Nat.cast_pos.mpr α.ha
    rw [show ((α.a : ℂ) * z + (α.b : ℂ)) / (α.d : ℂ) =
        (((α.d : ℝ)⁻¹ : ℝ) : ℂ) * ((α.a : ℂ) * z + (α.b : ℂ)) by
      rw [Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]]
    rw [Complex.im_ofReal_mul]
    simp only [Complex.add_im, Complex.natCast_im, add_zero]
    rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.mpr hd) (mul_pos ha z.im_pos)⟩

lemma UpperTri.act_coe {n : ℕ} (α : UpperTri n) (z : ℍ) :
    (α.act z : ℂ) = ((α.a : ℂ) * z + (α.b : ℂ)) / (α.d : ℂ) := rfl

lemma UpperTri.act_im {n : ℕ} (α : UpperTri n) (z : ℍ) :
    (α.act z).im = ((α.a : ℝ) / (α.d : ℝ)) * z.im := by
  change ((α.act z : ℂ)).im = _
  rw [UpperTri.act_coe, show ((α.a : ℂ) * z + (α.b : ℂ)) / (α.d : ℂ) =
      (((α.d : ℝ)⁻¹ : ℝ) : ℂ) * ((α.a : ℂ) * z + (α.b : ℂ)) by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul], Complex.im_ofReal_mul]
  simp [div_eq_inv_mul, mul_assoc]

lemma UpperTri.norm_qParam_act {n : ℕ} (α : UpperTri n) (z : ℍ) :
    ‖Periodic.qParam 1 (α.act z)‖ = Real.exp (-2 * π * ((α.a : ℝ) / (α.d : ℝ)) * z.im) := by
  simp only [Periodic.qParam, ofReal_one, div_one, Complex.norm_exp]
  have hre : (2 * π * I * (α.act z : ℂ)).re = -2 * π * (α.act z).im := by
    rw [show 2 * π * I * (α.act z : ℂ) = ((2 * π : ℝ) : ℂ) * (I * (α.act z : ℂ)) by
      push_cast; ring, Complex.re_ofReal_mul, Complex.I_mul_re]
    change 2 * π * -(α.act z).im = -2 * π * (α.act z).im
    ring
  rw [hre, α.act_im]; ring_nf

def IsPrimitiveDet (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  M.det = (n : ℤ) ∧
    Nat.gcd (M 0 0).natAbs (Nat.gcd (M 0 1).natAbs (Nat.gcd (M 1 0).natAbs (M 1 1).natAbs)) = 1

lemma isPrimitiveDet_iff_dvd {n : ℕ} (M : Matrix (Fin 2) (Fin 2) ℤ) :
    IsPrimitiveDet n M ↔
      M.det = (n : ℤ) ∧ ∀ k : ℕ, k ∣ (M 0 0).natAbs → k ∣ (M 0 1).natAbs →
        k ∣ (M 1 0).natAbs → k ∣ (M 1 1).natAbs → k = 1 := by
  unfold IsPrimitiveDet
  constructor
  · rintro ⟨hdet, hgcd⟩
    refine ⟨hdet, fun k h00 h01 h10 h11 ↦ ?_⟩
    have hd : k ∣ Nat.gcd (M 0 0).natAbs
        (Nat.gcd (M 0 1).natAbs (Nat.gcd (M 1 0).natAbs (M 1 1).natAbs)) :=
      Nat.dvd_gcd h00 (Nat.dvd_gcd h01 (Nat.dvd_gcd h10 h11))
    rw [hgcd] at hd
    exact Nat.eq_one_of_dvd_one hd
  · rintro ⟨hdet, hk⟩
    refine ⟨hdet, hk _ (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
      (((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_left _ _))
      (((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_right _ _))⟩

lemma isPrimitiveDet_mul_SL_left {n : ℕ} (γ : SL(2, ℤ)) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsPrimitiveDet n M) : IsPrimitiveDet n ((γ : Matrix (Fin 2) (Fin 2) ℤ) * M) := by
  rw [isPrimitiveDet_iff_dvd] at hM ⊢
  refine ⟨by rw [Matrix.det_mul, γ.prop, one_mul, hM.1], fun k h00 h01 h10 h11 ↦ ?_⟩
  have hdvd : ∀ i j, (k : ℤ) ∣ (((γ : Matrix (Fin 2) (Fin 2) ℤ) * M) i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> exact Int.natCast_dvd.mpr (by assumption)
  have hM_eq : M = ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) * M) := by
    rw [← Matrix.mul_assoc]
    have hinv : ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
      congr_arg Subtype.val (inv_mul_cancel γ)
    rw [hinv, Matrix.one_mul]
  have hdvdM : ∀ i j, k ∣ (M i j).natAbs := by
    intro i j
    rw [← Int.natCast_dvd, hM_eq, Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_right (hdvd 0 j) _) (dvd_mul_of_dvd_right (hdvd 1 j) _)
  exact hM.2 k (hdvdM 0 0) (hdvdM 0 1) (hdvdM 1 0) (hdvdM 1 1)

lemma isPrimitiveDet_mul_SL_right {n : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ} (γ : SL(2, ℤ))
    (hM : IsPrimitiveDet n M) : IsPrimitiveDet n (M * (γ : Matrix (Fin 2) (Fin 2) ℤ)) := by
  rw [isPrimitiveDet_iff_dvd] at hM ⊢
  refine ⟨by rw [Matrix.det_mul, γ.prop, mul_one, hM.1], fun k h00 h01 h10 h11 ↦ ?_⟩
  have hdvd : ∀ i j, (k : ℤ) ∣ ((M * (γ : Matrix (Fin 2) (Fin 2) ℤ)) i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> exact Int.natCast_dvd.mpr (by assumption)
  have hM_eq : M = (M * (γ : Matrix (Fin 2) (Fin 2) ℤ)) *
      ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [Matrix.mul_assoc]
    have hinv : (γ : Matrix (Fin 2) (Fin 2) ℤ) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
      congr_arg Subtype.val (mul_inv_cancel γ)
    rw [hinv, Matrix.mul_one]
  have hdvdM : ∀ i j, k ∣ (M i j).natAbs := by
    intro i j
    rw [← Int.natCast_dvd, hM_eq, Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left (hdvd i 0) _) (dvd_mul_of_dvd_left (hdvd i 1) _)
  exact hM.2 k (hdvdM 0 0) (hdvdM 0 1) (hdvdM 1 0) (hdvdM 1 1)

lemma UpperTri.isPrimitiveDet {n : ℕ} (α : UpperTri n) : IsPrimitiveDet n α.mat := by
  refine ⟨?_, ?_⟩
  · simp [UpperTri.mat, Matrix.det_fin_two, ← Nat.cast_mul, α.had]
  · simp only [UpperTri.mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.natAbs_natCast, Int.natAbs_zero,
      Nat.gcd_zero_left]
    exact α.hprim

lemma hermite_exists {n : ℕ} (hn : 0 < n) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsPrimitiveDet n M) :
    ∃ (γ : SL(2, ℤ)) (α : UpperTri n), (γ : Matrix (Fin 2) (Fin 2) ℤ) * α.mat = M := by
  set p : ℤ := M 0 0
  set q : ℤ := M 0 1
  set r : ℤ := M 1 0
  set s : ℤ := M 1 1
  set g : ℕ := Int.gcd p r
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    have hp0 : p = 0 := (Int.gcd_eq_zero_iff.mp hg0).1
    have hr0 : r = 0 := (Int.gcd_eq_zero_iff.mp hg0).2
    have hdet : M.det = 0 := by simp [Matrix.det_fin_two, p, r, hp0, hr0]
    rw [hM.1] at hdet
    omega
  have hgp : (g : ℤ) ∣ p := Int.gcd_dvd_left p r
  have hgr : (g : ℤ) ∣ r := Int.gcd_dvd_right p r
  obtain ⟨p', hp'⟩ := hgp
  obtain ⟨r', hr'⟩ := hgr
  have hbez : (g : ℤ) = p * Int.gcdA p r + r * Int.gcdB p r := Int.gcd_eq_gcd_ab p r
  have hbez' : p' * Int.gcdA p r + r' * Int.gcdB p r = 1 := by
    have h1 : (g : ℤ) * (p' * Int.gcdA p r + r' * Int.gcdB p r) = (g : ℤ) * 1 := by
      calc (g : ℤ) * (p' * Int.gcdA p r + r' * Int.gcdB p r)
          = ((g : ℤ) * p') * Int.gcdA p r + ((g : ℤ) * r') * Int.gcdB p r := by ring
        _ = p * Int.gcdA p r + r * Int.gcdB p r := by rw [← hp', ← hr']
        _ = (g : ℤ) * 1 := by rw [← hbez, mul_one]
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg_pos.ne') h1
  let γ1 : SL(2, ℤ) := ⟨!![Int.gcdA p r, Int.gcdB p r; -r', p'], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith⟩
  let M1 : Matrix (Fin 2) (Fin 2) ℤ := (γ1 : Matrix (Fin 2) (Fin 2) ℤ) * M
  have hM1_00 : M1 0 0 = (g : ℤ) := by
    simp only [M1, γ1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith [hbez]
  have hM1_10 : M1 1 0 = 0 := by
    simp only [M1, γ1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change -r' * p + p' * r = 0
    rw [hp', hr']; ring
  have hM1_prim : IsPrimitiveDet n M1 := isPrimitiveDet_mul_SL_left γ1 hM
  have hM1_det : (g : ℤ) * M1 1 1 = (n : ℤ) := by
    have := hM1_prim.1
    rw [Matrix.det_fin_two, hM1_00, hM1_10, mul_zero, sub_zero] at this
    exact this
  have h11_pos : 0 < M1 1 1 := by nlinarith
  set d : ℕ := (M1 1 1).toNat
  have hd_eq : (d : ℤ) = M1 1 1 := Int.toNat_of_nonneg h11_pos.le
  have hd_pos : 0 < d := by omega
  have hgd : g * d = n := by
    have : ((g * d : ℕ) : ℤ) = (n : ℤ) := by push_cast; rw [hd_eq]; exact hM1_det
    exact Int.ofNat.inj this
  set k : ℤ := -(M1 0 1 / (d : ℤ))
  let γ2 : SL(2, ℤ) := ⟨!![1, k; 0, 1], by simp [Matrix.det_fin_two]⟩
  let M2 : Matrix (Fin 2) (Fin 2) ℤ := (γ2 : Matrix (Fin 2) (Fin 2) ℤ) * M1
  have hM2_00 : M2 0 0 = (g : ℤ) := by
    simp [M2, γ2, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hM1_00, hM1_10]
  have hM2_10 : M2 1 0 = 0 := by
    simp [M2, γ2, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hM1_10]
  have hM2_11 : M2 1 1 = (d : ℤ) := by
    simp [M2, γ2, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hd_eq]
  have hM2_01 : M2 0 1 = M1 0 1 % (d : ℤ) := by
    simp only [M2, γ2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, k, ← hd_eq]
    have := Int.mul_ediv_add_emod (M1 0 1) (d : ℤ)
    linarith
  have h01_nonneg : 0 ≤ M2 0 1 := by
    rw [hM2_01]; exact Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hd_pos.ne')
  have h01_lt : M2 0 1 < (d : ℤ) := by
    rw [hM2_01]; exact Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hd_pos)
  set b : ℕ := (M2 0 1).toNat
  have hb_eq : (b : ℤ) = M2 0 1 := Int.toNat_of_nonneg h01_nonneg
  have hb_lt : b < d := by omega
  have hM2_prim : IsPrimitiveDet n M2 := isPrimitiveDet_mul_SL_left γ2 hM1_prim
  have hprim : Nat.gcd g (Nat.gcd b d) = 1 := by
    have := hM2_prim.2
    rw [hM2_00, ← hb_eq, hM2_10, hM2_11] at this
    simpa only [Int.natAbs_natCast, Int.natAbs_zero, Nat.gcd_zero_left] using this
  let α : UpperTri n := ⟨g, d, b, hg_pos, hd_pos, hgd, hb_lt, hprim⟩
  have hM2_eq : M2 = α.mat := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [UpperTri.mat, α, hM2_00, hM2_10, hM2_11, ← hb_eq]
  refine ⟨(γ2 * γ1)⁻¹, α, ?_⟩
  rw [← hM2_eq]
  have hM2_def : M2 = ((γ2 * γ1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M := by
    simp [M2, M1, Matrix.mul_assoc]
  rw [hM2_def, ← Matrix.mul_assoc]
  have hinv : (((γ2 * γ1)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
      ((γ2 * γ1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
    congr_arg Subtype.val (inv_mul_cancel (γ2 * γ1))
  rw [hinv, Matrix.one_mul]

lemma hermite_unique {n : ℕ} {γ : SL(2, ℤ)} {α β : UpperTri n}
    (h : (γ : Matrix (Fin 2) (Fin 2) ℤ) * α.mat = β.mat) : α = β := by
  have hγ10 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
    have := congr_fun (congr_fun h 1) 0
    simp [UpperTri.mat, Matrix.mul_apply, Fin.sum_univ_two] at this
    exact this.resolve_right α.ha.ne'
  have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
    have := γ.prop
    rw [Matrix.det_fin_two, hγ10, mul_zero, sub_zero] at this
    exact this
  have h00 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (α.a : ℤ) = (β.a : ℤ) := by
    have := congr_fun (congr_fun h 0) 0
    simp [UpperTri.mat, Matrix.mul_apply, Fin.sum_univ_two] at this
    exact this
  have hγ00_pos : 0 < (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by
    have hα : (0 : ℤ) < (α.a : ℤ) := Int.natCast_pos.mpr α.ha
    have hβ : (0 : ℤ) < (β.a : ℤ) := Int.natCast_pos.mpr β.ha
    nlinarith
  have hγ00 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by
    have h11_pos : 0 < (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by nlinarith
    nlinarith
  have hγ11 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
    rw [hγ00, one_mul] at hdet; exact hdet
  have ha_eq : α.a = β.a := by
    rw [hγ00, one_mul] at h00; exact Int.ofNat.inj h00
  have hd_eq : α.d = β.d := by
    have := congr_fun (congr_fun h 1) 1
    simp [UpperTri.mat, Matrix.mul_apply, Fin.sum_univ_two, hγ10, hγ11] at this
    exact this
  have hb_eq : α.b = β.b := by
    have h01 := congr_fun (congr_fun h 0) 1
    simp [UpperTri.mat, Matrix.mul_apply, Fin.sum_univ_two, hγ00] at h01
    have hmod : (α.b : ℤ) % (α.d : ℤ) = (β.b : ℤ) % (α.d : ℤ) := by
      rw [← h01, Int.add_mul_emod_self_right]
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr α.hb),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (hd_eq ▸ β.hb))] at hmod
    exact Int.ofNat.inj hmod
  cases α; cases β; simp_all

lemma upperTri_act_mul_SL {n : ℕ} (α β : UpperTri n) (γ δ : SL(2, ℤ))
    (h : α.mat * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * β.mat)
    (z : ℍ) : α.act (γ • z) = δ • (β.act z) := by
  ext
  have hγd : denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero γ z
  have hδd : denom δ (β.act z) ≠ 0 := UpperHalfPlane.denom_ne_zero δ (β.act z)
  have hdα : (α.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr α.hd.ne'
  have hdβ : (β.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr β.hd.ne'
  have h00 : (α.a : ℂ) * (γ 0 0 : ℂ) + (α.b : ℂ) * (γ 1 0 : ℂ) = (δ 0 0 : ℂ) * (β.a : ℂ) := by
    have := congr_arg (Int.cast (R := ℂ)) (congr_fun (congr_fun h 0) 0)
    simpa [UpperTri.mat, Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : (α.a : ℂ) * (γ 0 1 : ℂ) + (α.b : ℂ) * (γ 1 1 : ℂ) =
      (δ 0 0 : ℂ) * (β.b : ℂ) + (δ 0 1 : ℂ) * (β.d : ℂ) := by
    have := congr_arg (Int.cast (R := ℂ)) (congr_fun (congr_fun h 0) 1)
    simpa [UpperTri.mat, Matrix.mul_apply, Fin.sum_univ_two] using this
  have h10 : (α.d : ℂ) * (γ 1 0 : ℂ) = (δ 1 0 : ℂ) * (β.a : ℂ) := by
    have := congr_arg (Int.cast (R := ℂ)) (congr_fun (congr_fun h 1) 0)
    simpa [UpperTri.mat, Matrix.mul_apply, Fin.sum_univ_two] using this
  have h11 : (α.d : ℂ) * (γ 1 1 : ℂ) = (δ 1 0 : ℂ) * (β.b : ℂ) + (δ 1 1 : ℂ) * (β.d : ℂ) := by
    have := congr_arg (Int.cast (R := ℂ)) (congr_fun (congr_fun h 1) 1)
    simpa [UpperTri.mat, Matrix.mul_apply, Fin.sum_univ_two] using this
  have hγd' : (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
    simpa [denom, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
      Int.coe_castRingHom, Matrix.map_apply] using hγd
  have hδd' : (δ 1 0 : ℂ) * (((β.a : ℂ) * z + (β.b : ℂ)) / (β.d : ℂ)) + (δ 1 1 : ℂ) ≠ 0 := by
    simpa [denom, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
      Int.coe_castRingHom, Matrix.map_apply, UpperTri.act_coe] using hδd
  have hγd'' : (z : ℂ) * (γ 1 0 : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by rwa [mul_comm]
  rw [UpperTri.act_coe, UpperHalfPlane.coe_specialLinearGroup_apply,
    UpperHalfPlane.coe_specialLinearGroup_apply, UpperTri.act_coe]
  simp only [eq_intCast, Complex.ofReal_intCast]
  rw [div_eq_div_iff hdα hδd']
  field_simp [hγd', hγd'', hdβ]
  linear_combination (z : ℂ) ^ 2 * (h00 * ((δ 1 0 : ℂ) * (β.a : ℂ)) - h10 * ((δ 0 0 : ℂ) * (β.a : ℂ)))
    + (z : ℂ) * (h00 * ((δ 1 0 : ℂ) * (β.b : ℂ) + (δ 1 1 : ℂ) * (β.d : ℂ))
      + h01 * ((δ 1 0 : ℂ) * (β.a : ℂ))
      - h10 * ((δ 0 0 : ℂ) * (β.b : ℂ) + (δ 0 1 : ℂ) * (β.d : ℂ))
      - h11 * ((δ 0 0 : ℂ) * (β.a : ℂ)))
    + (h01 * ((δ 1 0 : ℂ) * (β.b : ℂ) + (δ 1 1 : ℂ) * (β.d : ℂ))
      - h11 * ((δ 0 0 : ℂ) * (β.b : ℂ) + (δ 0 1 : ℂ) * (β.d : ℂ)))

/-! ### Section 6: Basis of ModularForm 𝒮ℒ (12 * M) and algebraicity of j(i√n) -/

lemma modularForm_basis_alg {M : ℕ} (g : ModularForm 𝒮ℒ (12 * M))
    (halg : ∀ m, IsAlgebraic ℚ ((qExpansion 1 g).coeff m)) :
    ∃ a : ℕ → ℂ, (∀ r, IsAlgebraic ℚ (a r)) ∧
      ∀ z : ℍ, g z = ∑ r ∈ Finset.range (M + 1), a r * (E₄ z ^ 3) ^ r *
        ModularForm.discriminant z ^ (M - r) := by
  induction M with
  | zero =>
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const g
    have hc_eq : c = (qExpansion 1 g).coeff 0 := by
      rw [qExpansion_coeff_zero one_pos
        (ModularFormClass.analyticAt_cuspFunction_zero (f := g) one_pos one_mem_strictPeriods_SL)
        (SlashInvariantFormClass.periodic_comp_ofComplex (f := g) one_mem_strictPeriods_SL)]
      rw [valueAtInfty, hc]
      exact tendsto_const_nhds.limUnder_eq.symm
    refine ⟨fun _ ↦ c, fun _ ↦ hc_eq ▸ halg 0, fun z ↦ ?_⟩
    simp [congr_fun hc z]
  | succ M ih =>
    set c : ℂ := (qExpansion 1 g).coeff 0
    have hc_alg : IsAlgebraic ℚ c := halg 0
    let E4pow : ModularForm 𝒮ℒ (12 * (M + 1 : ℕ)) :=
      ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * (M + 1)))
    have hE4pow_apply : ∀ z : ℍ, E4pow z = (E₄ z ^ 3) ^ (M + 1) := fun z ↦ by
      simp only [E4pow, ModularForm.coe_mcast, ModularForm.coe_pow, Pi.pow_apply, pow_mul]
    have hE4pow_q : qExpansion 1 E4pow = (qExpansion 1 E₄) ^ (3 * (M + 1)) := by
      simp [E4pow, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
    let g' : ModularForm 𝒮ℒ (12 * (M + 1 : ℕ)) := g - c • E4pow
    have hqg' : qExpansion 1 g' = qExpansion 1 g - c • qExpansion 1 E4pow := by
      have h1 := ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL g (c • E4pow)
      have h2 := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c E4pow
      simpa [g', FunLike.coe_sub, FunLike.coe_smul] using h1.trans (by rw [FunLike.coe_smul, h2])
    have hg'_coeff0 : (qExpansion 1 g').coeff 0 = 0 := by
      rw [hqg', hE4pow_q]
      simp only [map_sub, map_smul, smul_eq_mul, c]
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
        E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩, one_pow, mul_one, sub_self]
    have hg'_alg : ∀ m, IsAlgebraic ℚ ((qExpansion 1 g').coeff m) := by
      intro m
      have hE4_alg : ∀ k, IsAlgebraic ℚ ((qExpansion 1 E₄).coeff k) := fun k ↦ by
        rw [qExpansion_coeff, ← one_div]
        exact isAlgebraic_mul (isAlgebraic_div isAlgebraic_one (isAlgebraic_natCast _))
          (hasAlgTaylor_cuspFunction_E4.2 k)
      have hpow_alg : ∀ (r : ℕ) (k : ℕ), IsAlgebraic ℚ (((qExpansion 1 E₄) ^ r).coeff k) := by
        intro r
        induction r with
        | zero =>
          intro k
          simp only [pow_zero, PowerSeries.coeff_one]
          split_ifs
          · exact isAlgebraic_one
          · exact isAlgebraic_zero
        | succ r ihr =>
          intro k
          rw [pow_succ, PowerSeries.coeff_mul]
          exact isAlgebraic_finset_sum _ _ fun p _ ↦ isAlgebraic_mul (ihr p.1) (hE4_alg p.2)
      rw [hqg', hE4pow_q]
      simp only [map_sub, map_smul, smul_eq_mul]
      exact isAlgebraic_sub (halg m) (isAlgebraic_mul hc_alg (hpow_alg _ m))
    let h0 : ModularForm 𝒮ℒ (12 * (M + 1 : ℕ) - 12) :=
      CuspForm.discriminantEquiv (toCuspForm g' hg'_coeff0)
    let h : ModularForm 𝒮ℒ (12 * M) := ModularForm.mcast (by push_cast; ring) h0
    have hh_mul : ∀ z : ℍ, ModularForm.discriminant z * h z = g' z := fun z ↦
      ModularForm.discriminant_mul_discriminantEquiv_apply (toCuspForm g' hg'_coeff0) z
    have hq_mul : qExpansion 1 g' = qExpansion 1 ModularForm.discriminant * qExpansion 1 h := by
      simpa [h, h0] using qExpansion_eq_qExpansion_discriminant_mul g' hg'_coeff0
    have hΔ_alg : ∀ k, IsAlgebraic ℚ ((qExpansion 1 ModularForm.discriminant).coeff k) := fun k ↦ by
      rw [qExpansion_coeff, ← one_div]
      exact isAlgebraic_mul (isAlgebraic_div isAlgebraic_one (isAlgebraic_natCast _))
        (hasAlgTaylor_cuspFunction_discriminant.2 k)
    have hh_alg : ∀ m, IsAlgebraic ℚ ((qExpansion 1 h).coeff m) := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ihm =>
        have hcoeff := congr_arg (fun p : PowerSeries ℂ ↦ p.coeff (m + 1)) hq_mul
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
        have hΔ0 : (qExpansion 1 ModularForm.discriminant).coeff 0 = 0 :=
          CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
        have hΔ1 : (qExpansion 1 ModularForm.discriminant).coeff 1 = 1 :=
          discriminant_qExpansion_coeff_one
        have hsplit :
            ∑ k ∈ Finset.range (m + 2),
              (qExpansion 1 ModularForm.discriminant).coeff k *
                (qExpansion 1 h).coeff (m + 1 - k) =
            (qExpansion 1 h).coeff m +
            ∑ k ∈ Finset.range m,
              (qExpansion 1 ModularForm.discriminant).coeff (k + 2) *
                (qExpansion 1 h).coeff (m - 1 - k) := by
          rw [Finset.sum_range_succ', hΔ0, zero_mul, add_zero, Finset.sum_range_succ', hΔ1,
            one_mul, Nat.add_sub_cancel, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show m + 1 - (k + 1 + 1) = m - 1 - k by omega]
        rw [hsplit] at hcoeff
        have hsol : (qExpansion 1 h).coeff m =
            (qExpansion 1 g').coeff (m + 1) -
            ∑ k ∈ Finset.range m,
              (qExpansion 1 ModularForm.discriminant).coeff (k + 2) *
                (qExpansion 1 h).coeff (m - 1 - k) := by
          linear_combination -hcoeff
        rw [hsol]
        apply isAlgebraic_sub (hg'_alg (m + 1))
        refine isAlgebraic_finset_sum _ _ fun k hk ↦ ?_
        have hlt : m - 1 - k < m := by
          have := Finset.mem_range.mp hk
          omega
        exact isAlgebraic_mul (hΔ_alg (k + 2)) (ihm _ hlt)
    obtain ⟨a, ha_alg, ha_eq⟩ := ih h hh_alg
    refine ⟨fun r ↦ if r = M + 1 then c else a r,
      fun r ↦ by dsimp only; split_ifs; exacts [hc_alg, ha_alg r], fun z ↦ ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte, Nat.sub_self, pow_zero, mul_one]
    have hsum : ∑ r ∈ Finset.range (M + 1),
        (if r = M + 1 then c else a r) * (E₄ z ^ 3) ^ r *
          ModularForm.discriminant z ^ (M + 1 - r) =
        ModularForm.discriminant z *
          ∑ r ∈ Finset.range (M + 1), a r * (E₄ z ^ 3) ^ r *
            ModularForm.discriminant z ^ (M - r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrlt : r < M + 1 := Finset.mem_range.mp hr
      rw [if_neg hrlt.ne, show M + 1 - r = (M - r) + 1 by omega, pow_succ]
      ring
    rw [hsum, ← ha_eq z, hh_mul z]
    simp only [g', FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, hE4pow_apply]
    ring

lemma isAlgebraic_jFn_I : IsAlgebraic ℚ (jFn ⟨I, by simp⟩) := by
  let zI : ℍ := ⟨I, by simp⟩
  have hSI : ModularGroup.S • zI = zI := by
    rw [UpperHalfPlane.modular_S_smul]
    ext
    simp [zI]
  have hE6S : ((E₆ : ℍ → ℂ) ∣[(6 : ℤ)] ModularGroup.S) zI = E₆ zI :=
    congr_fun (slash_action_eqn E₆ _ ⟨ModularGroup.S, rfl⟩) zI
  rw [SlashInvariantForm.slash_S_apply] at hE6S
  have hmk : UpperHalfPlane.mk _ zI.im_inv_neg_coe_pos = ModularGroup.S • zI := by
    rw [UpperHalfPlane.modular_S_smul]
  rw [hmk, hSI] at hE6S
  have hI6 : ((zI : ℂ) ^ (-6 : ℤ)) = -1 := by
    simp only [zI, zpow_neg, show (6 : ℤ) = (6 : ℕ) by rfl, zpow_natCast]
    have : I ^ 6 = -1 := by
      calc I ^ 6 = (I ^ 2) ^ 3 := by ring
        _ = (-1) ^ 3 := by rw [I_sq]
        _ = -1 := by norm_num
    rw [this, inv_neg, inv_one]
  rw [hI6, mul_neg_one] at hE6S
  have hE60 : E₆ zI = 0 := by
    have : (2 : ℂ) * E₆ zI = 0 := by linear_combination -hE6S
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hΔ : ModularForm.discriminant zI = E₄ zI ^ 3 / 1728 := by
    rw [discriminant_eq_E₄_cube_sub_E₆_sq, hE60]; ring
  have hE4_ne : E₄ zI ^ 3 ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hΔ
    exact discriminant_ne_zero zI hΔ
  have hj : jFn zI = 1728 := by
    rw [jFn, hΔ, div_div_eq_mul_div, mul_div_cancel_left₀ _ hE4_ne]
  rw [hj]
  exact isAlgebraic_natCast 1728

lemma qParam_upperTri_act {n : ℕ} (hn : 0 < n) (α : UpperTri n) (z : ℍ) :
    Periodic.qParam 1 (α.act z) =
      cexp (2 * π * I * (α.b : ℂ) / (α.d : ℂ)) *
        (Periodic.qParam (n : ℝ) z) ^ (α.a ^ 2) := by
  simp only [Periodic.qParam, ofReal_one, div_one, UpperTri.act_coe, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1
  have hd : (α.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr α.hd.ne'
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have had : (α.a : ℂ) * (α.d : ℂ) = (n : ℂ) := by exact_mod_cast α.had
  push_cast
  field_simp [hd, hn0]
  rw [← had]
  ring

set_option maxHeartbeats 800000 in
lemma isAlgebraic_jFn_sqrt (n : ℕ) (hn : 2 ≤ n) :
    IsAlgebraic ℚ (jFn ⟨I * Real.sqrt n, by
      simp [Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < n))]⟩) := by
  have hn_pos : 0 < n := by omega
  let S : Finset (UpperTri n) := upperTriFinset n
  obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, N = S.card := ⟨S.card, rfl⟩
  obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, M = N * n := ⟨N * n, rfl⟩
  let Fpoly (z : ℍ) : Polynomial ℂ := ∏ α ∈ S, (Polynomial.X - Polynomial.C (jFn (α.act z)))
  let cFn (k : ℕ) (z : ℍ) : ℂ := (Fpoly z).coeff k
  have hFpoly_SL : ∀ (γ : SL(2, ℤ)) (z : ℍ), Fpoly (γ • z) = Fpoly z := by
    intro γ z
    simp only [Fpoly]
    have hbij : ∀ α ∈ S, ∃ β, β ∈ S ∧
        (∃ δ : SL(2, ℤ), (δ : Matrix (Fin 2) (Fin 2) ℤ) * β.mat = α.mat * (γ : Matrix (Fin 2) (Fin 2) ℤ)) ∧
        ∀ β', β' ∈ S ∧ (∃ δ' : SL(2, ℤ), (δ' : Matrix (Fin 2) (Fin 2) ℤ) * β'.mat =
          α.mat * (γ : Matrix (Fin 2) (Fin 2) ℤ)) → β' = β := by
      intro α _
      obtain ⟨δ, β, hδβ⟩ := hermite_exists hn_pos (isPrimitiveDet_mul_SL_right γ α.isPrimitiveDet)
      refine ⟨β, mem_upperTriFinset β, ⟨δ, hδβ⟩, ?_⟩
      rintro β' ⟨_, δ', hδ'β'⟩
      have heq : (((δ⁻¹ * δ' : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * β'.mat) = β.mat := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, hδ'β', ← hδβ, ← Matrix.mul_assoc]
        have hinv : ((δ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (δ : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
          congr_arg Subtype.val (inv_mul_cancel δ)
        rw [hinv, Matrix.one_mul]
      exact hermite_unique heq
    choose pi hpi_mem hpi_eq hpi_uniq using hbij
    refine Finset.prod_bij (fun α hα ↦ pi α hα) (fun α hα ↦ hpi_mem α hα) ?_ ?_ ?_
    · intro α1 h1 α2 h2 hpi12
      obtain ⟨δ1, hδ1⟩ := hpi_eq α1 h1
      obtain ⟨δ2, hδ2⟩ := hpi_eq α2 h2
      rw [hpi12] at hδ1
      have hM : (((δ1 * δ2⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) *
          (α2.mat * (γ : Matrix (Fin 2) (Fin 2) ℤ)) =
          α1.mat * (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
        have hinv2 : ((δ2⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
            (δ2 : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
          congr_arg Subtype.val (inv_mul_cancel δ2)
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, ← hδ2,
          ← Matrix.mul_assoc ((δ2⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ),
          hinv2, Matrix.one_mul, hδ1]
      have hcancel : (((δ1 * δ2⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) * α2.mat = α1.mat := by
        have h1 := congr_arg (· * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) hM
        have hinvγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) *
            ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
          congr_arg Subtype.val (mul_inv_cancel γ)
        simp only [Matrix.mul_assoc, hinvγ, Matrix.mul_one] at h1
        exact h1
      exact (hermite_unique hcancel).symm
    · intro β hβ
      obtain ⟨δ, α, hδα⟩ := hermite_exists hn_pos
        (isPrimitiveDet_mul_SL_right γ⁻¹ β.isPrimitiveDet)
      refine ⟨α, mem_upperTriFinset α, ?_⟩
      have hmul : ((δ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * β.mat =
          α.mat * (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
        have h1 := congr_arg (· * (γ : Matrix (Fin 2) (Fin 2) ℤ)) hδα
        simp only [Matrix.mul_assoc] at h1
        have hinv1 : ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
            (γ : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
          congr_arg Subtype.val (inv_mul_cancel γ)
        rw [hinv1, Matrix.mul_one] at h1
        have h2 := congr_arg (((δ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * ·) h1
        simp only [← Matrix.mul_assoc] at h2
        have hinv2 : ((δ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
            (δ : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
          congr_arg Subtype.val (inv_mul_cancel δ)
        rw [hinv2, Matrix.one_mul] at h2
        exact h2.symm
      exact (hpi_uniq α (mem_upperTriFinset α) β ⟨hβ, δ⁻¹, hmul⟩).symm
    · intro α hα
      obtain ⟨δ, hδ⟩ := hpi_eq α hα
      rw [upperTri_act_mul_SL α (pi α hα) γ δ hδ.symm z, jFn_SL_invariant]
  have hcFn_SL : ∀ (k : ℕ) (γ : SL(2, ℤ)) (z : ℍ), cFn k (γ • z) = cFn k z := fun k γ z ↦ by
    simp only [cFn, hFpoly_SL]
  have hmdiff_j_act : ∀ α : UpperTri n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ ↦ jFn (α.act z)) := by
    intro α
    have hj_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jFn :=
      (E₄.holo'.pow 3).div CuspForm.discriminant.holo' discriminant_ne_zero
    have hj_diff : DifferentiableOn ℂ (jFn ∘ ofComplex) upperHalfPlaneSet :=
      UpperHalfPlane.mdifferentiable_iff.mp hj_mdiff
    rw [UpperHalfPlane.mdifferentiable_iff]
    intro z hz
    have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ ((α.a : ℂ) * w + (α.b : ℂ)) / (α.d : ℂ)) z :=
      ((differentiableAt_id.const_mul _).add (differentiableAt_const _)).div_const _
    have hmaps : ∀ w ∈ upperHalfPlaneSet, (((α.a : ℂ) * w + (α.b : ℂ)) / (α.d : ℂ)) ∈ upperHalfPlaneSet := by
      intro w hw
      exact (α.act ⟨w, hw⟩).im_pos
    have hj_at : DifferentiableAt ℂ (jFn ∘ ofComplex) (((α.a : ℂ) * z + (α.b : ℂ)) / (α.d : ℂ)) :=
      (hj_diff _ (hmaps z hz)).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds (hmaps z hz))
    have hcomp : DifferentiableAt ℂ ((jFn ∘ ofComplex) ∘ (fun w : ℂ ↦ ((α.a : ℂ) * w + (α.b : ℂ)) / (α.d : ℂ))) z :=
      hj_at.comp z hlin
    exact hcomp.differentiableWithinAt.congr
      (fun w hw ↦ by
        simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw,
          ofComplex_apply_of_im_pos (hmaps w hw)]
        rfl)
      (by
        simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz,
          ofComplex_apply_of_im_pos (hmaps z hz)]
        rfl)
  have hmdiff_cFn : ∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (cFn k) := by
    have hgen : ∀ (T : Finset (UpperTri n)) (k : ℕ),
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
          (fun z : ℍ ↦ (∏ α ∈ T, (Polynomial.X - Polynomial.C (jFn (α.act z)))).coeff k) := by
      classical
      intro T
      induction T using Finset.induction with
      | empty =>
        intro k
        simp only [Finset.prod_empty, Polynomial.coeff_one]
        exact mdifferentiable_const
      | @insert α T hα ih =>
        intro k
        have hstep : ∀ z : ℍ,
            (∏ β ∈ insert α T, (Polynomial.X - Polynomial.C (jFn (β.act z)))).coeff k =
            (if k = 0 then 0 else
              (∏ β ∈ T, (Polynomial.X - Polynomial.C (jFn (β.act z)))).coeff (k - 1)) -
            jFn (α.act z) *
              (∏ β ∈ T, (Polynomial.X - Polynomial.C (jFn (β.act z)))).coeff k := by
          intro z
          rw [Finset.prod_insert hα, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          cases k <;> simp [Polynomial.coeff_X_mul]
        simp_rw [hstep]
        apply MDifferentiable.sub
        · split_ifs
          · exact mdifferentiable_const
          · exact ih (k - 1)
        · exact (hmdiff_j_act α).mul (ih k)
    exact hgen S
  have hq_exp_bound : ∀ α : UpperTri n,
      (fun z : ℍ ↦ jFn (α.act z)) =O[atImInfty] (fun z : ℍ ↦ Real.exp (2 * π * n * z.im)) := by
    intro α
    have hq_tendsto : Tendsto (fun z : ℍ ↦ Periodic.qParam 1 (α.act z)) atImInfty (𝓝 0) := by
      have him : Tendsto (fun z : ℍ ↦ α.act z) atImInfty atImInfty := by
        rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
        change Tendsto (fun z : ℍ ↦ (α.act z).im) atImInfty atTop
        simp_rw [α.act_im]
        exact Filter.Tendsto.const_mul_atTop (div_pos (Nat.cast_pos.mpr α.ha) (Nat.cast_pos.mpr α.hd))
          tendsto_comap
      exact (UpperHalfPlane.qParam_tendsto_atImInfty one_pos).comp him
    have hjCusp_tendsto : Tendsto (fun z : ℍ ↦ jCusp (Periodic.qParam 1 (α.act z)))
        atImInfty (𝓝 1) := by
      rw [← jCusp_zero]
      exact hasAlgTaylor_jCusp.1.continuousAt.tendsto.comp hq_tendsto
    have hbigO : (fun z : ℍ ↦ jCusp (Periodic.qParam 1 (α.act z))) =O[atImInfty] (fun _ : ℍ ↦ (1 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 2 ?_
      filter_upwards [hjCusp_tendsto.eventually (Metric.ball_mem_nhds 1 one_pos)] with z hz
      rw [Real.norm_of_nonneg zero_le_one, mul_one]
      have h1 : ‖jCusp (Periodic.qParam 1 (α.act z)) - 1‖ < 1 := by rwa [Complex.dist_eq] at hz
      have h2 := norm_sub_le (jCusp (Periodic.qParam 1 (α.act z)) - 1) (-1)
      simp only [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at h2
      linarith
    have hinv : (fun z : ℍ ↦ (Periodic.qParam 1 (α.act z))⁻¹) =O[atImInfty]
        (fun z : ℍ ↦ Real.exp (2 * π * n * z.im)) := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ ?_)
      rw [norm_inv, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, α.norm_qParam_act,
        ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      have hle : (α.a : ℝ) / (α.d : ℝ) ≤ (n : ℝ) := by
        have h1 : (α.a : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (α.had ▸ Nat.le_mul_of_pos_right α.a α.hd)
        have h2 : (1 : ℝ) ≤ (α.d : ℝ) := by exact_mod_cast α.hd
        calc (α.a : ℝ) / (α.d : ℝ) ≤ (α.a : ℝ) / 1 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) one_pos h2
          _ = (α.a : ℝ) := div_one _
          _ ≤ (n : ℝ) := h1
      have hpi : 0 ≤ 2 * π * z.im := by positivity
      nlinarith
    have hprod := hinv.mul hbigO
    simp only [mul_one] at hprod
    refine hprod.congr' (Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
    dsimp only
    have hq_ne : Periodic.qParam 1 (α.act z) ≠ 0 := Complex.exp_ne_zero _
    rw [jCusp_qParam, ← mul_assoc, inv_mul_cancel₀ hq_ne, one_mul]
  have hcFn_bound : ∀ k, (cFn k) =O[atImInfty] (fun z : ℍ ↦ Real.exp (2 * π * (M : ℝ) * z.im)) := by
    have hgen : ∀ (T : Finset (UpperTri n)) (k : ℕ),
        (fun z : ℍ ↦ (∏ α ∈ T, (Polynomial.X - Polynomial.C (jFn (α.act z)))).coeff k) =O[atImInfty]
          (fun z : ℍ ↦ Real.exp (2 * π * ((T.card * n : ℕ) : ℝ) * z.im)) := by
      classical
      intro T
      induction T using Finset.induction with
      | empty =>
        intro k
        simp only [Finset.prod_empty, Finset.card_empty, zero_mul, Nat.cast_zero, mul_zero,
          zero_mul, Real.exp_zero]
        exact Asymptotics.isBigO_const_one ℝ ((1 : Polynomial ℂ).coeff k) atImInfty
      | @insert α T hα ih =>
        intro k
        have hstep : ∀ z : ℍ,
            (∏ β ∈ insert α T, (Polynomial.X - Polynomial.C (jFn (β.act z)))).coeff k =
            (if k = 0 then 0 else
              (∏ β ∈ T, (Polynomial.X - Polynomial.C (jFn (β.act z)))).coeff (k - 1)) -
            jFn (α.act z) *
              (∏ β ∈ T, (Polynomial.X - Polynomial.C (jFn (β.act z)))).coeff k := by
          intro z
          rw [Finset.prod_insert hα, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          cases k <;> simp [Polynomial.coeff_X_mul]
        simp_rw [hstep]
        have hcard : (((insert α T).card * n : ℕ) : ℝ) = (n : ℝ) + ((T.card * n : ℕ) : ℝ) := by
          rw [Finset.card_insert_of_notMem hα, add_mul, one_mul]; push_cast; ring
        have hexp_mul : ∀ z : ℍ,
            Real.exp (2 * π * (n : ℝ) * z.im) * Real.exp (2 * π * ((T.card * n : ℕ) : ℝ) * z.im) =
            Real.exp (2 * π * (((insert α T).card * n : ℕ) : ℝ) * z.im) := fun z ↦ by
          rw [← Real.exp_add, hcard]; ring_nf
        have hterm2 := ((hq_exp_bound α).mul (ih k)).congr' EventuallyEq.rfl
          (Eventually.of_forall hexp_mul)
        have hterm1 : (fun z : ℍ ↦ if k = 0 then (0 : ℂ) else
              (∏ β ∈ T, (Polynomial.X - Polynomial.C (jFn (β.act z)))).coeff (k - 1)) =O[atImInfty]
            (fun z : ℍ ↦ Real.exp (2 * π * (((insert α T).card * n : ℕ) : ℝ) * z.im)) := by
          split_ifs
          · exact Asymptotics.isBigO_zero _ _
          · refine (ih (k - 1)).trans (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ ?_))
            rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
              Real.norm_of_nonneg (Real.exp_pos _).le]
            apply Real.exp_le_exp.mpr
            rw [hcard]
            have hpi : 0 ≤ 2 * π * (n : ℝ) * z.im := by positivity
            linarith
        exact hterm1.sub hterm2
    simpa [hM_eq, hN_eq] using hgen S
  obtain ⟨gMod, hgMod_apply⟩ : ∃ gMod : ℕ → ModularForm 𝒮ℒ (12 * M),
      ∀ k z, gMod k z = ModularForm.discriminant z ^ M * cFn k z :=
    ⟨fun k ↦ mkModularFormSL (12 * M) (fun z ↦ ModularForm.discriminant z ^ M * cFn k z)
      (by
        ext z
        rw [SlashInvariantForm.slash_S_apply]
        have hS : UpperHalfPlane.mk _ z.im_inv_neg_coe_pos = ModularGroup.S • z := by
          rw [UpperHalfPlane.modular_S_smul]
        rw [hS, hcFn_SL k ModularGroup.S z]
        have hΔS : ModularForm.discriminant (ModularGroup.S • z) =
            (z : ℂ) ^ 12 * ModularForm.discriminant z := by
          have := congr_fun discriminant_S_invariant z
          rw [SlashInvariantForm.slash_S_apply, hS] at this
          have hne : (z : ℂ) ≠ 0 := z.ne_zero
          have h2 := congr_arg (· * (z : ℂ) ^ 12) this
          simp only [zpow_neg, show (12 : ℤ) = (12 : ℕ) by rfl, zpow_natCast, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 12 hne), mul_one] at h2
          rw [h2]; ring
        rw [hΔS, mul_pow, ← pow_mul]
        have hne : (z : ℂ) ≠ 0 := z.ne_zero
        have hpow : (z : ℂ) ^ (-(12 * (M : ℤ))) = ((z : ℂ) ^ (12 * M))⁻¹ := by
          rw [zpow_neg, show (12 * (M : ℤ)) = ((12 * M : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
        rw [hpow]
        field_simp [hne])
      (by
        ext z
        rw [SL_slash_apply, UpperHalfPlane.modular_T_smul]
        have hT : (1 : ℝ) +ᵥ z = ModularGroup.T • z := by
          rw [UpperHalfPlane.modular_T_smul]
        rw [hT, hcFn_SL k ModularGroup.T z]
        have hΔT : ModularForm.discriminant (ModularGroup.T • z) = ModularForm.discriminant z := by
          have := congr_fun discriminant_T_invariant z
          rw [SL_slash_apply, UpperHalfPlane.modular_T_smul, hT, denom_T_eq, one_zpow, mul_one] at this
          exact this
        rw [hΔT, denom_T_eq, one_zpow, mul_one])
      ((CuspForm.discriminant.holo'.pow M).mul (hmdiff_cFn k))
      (by
        have hΔ_decay : (fun z : ℍ ↦ ModularForm.discriminant z ^ M) =O[atImInfty]
            (fun z : ℍ ↦ Real.exp (-2 * π * (M : ℝ) * z.im)) := by
          have h1 : ModularForm.discriminant =O[atImInfty] (fun z : ℍ ↦ Real.exp (-2 * π * z.im)) := by
            have := CuspFormClass.exp_decay_atImInfty (h := 1) CuspForm.discriminant one_pos
              one_mem_strictPeriods_SL
            simpa [Periodic.qParam] using this
          have hpow := h1.pow M
          refine hpow.congr' EventuallyEq.rfl (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [← Real.exp_nat_mul]; ring_nf
        have hprod := hΔ_decay.mul (hcFn_bound k)
        refine hprod.congr' EventuallyEq.rfl (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [← Real.exp_add]
        simp), fun _ _ ↦ rfl⟩
  have hgMod_alg : ∀ k m, IsAlgebraic ℚ ((qExpansion 1 (gMod k)).coeff m) := by
    intro k
    let J_alpha (α : UpperTri n) (t : ℂ) : ℂ :=
      t ^ (n ^ 2 - α.a ^ 2) * cexp (-2 * π * I * (α.b : ℂ) / (α.d : ℂ)) *
        jCusp (cexp (2 * π * I * (α.b : ℂ) / (α.d : ℂ)) * t ^ (α.a ^ 2))
    have hJ_alpha_alg : ∀ α : UpperTri n, HasAlgTaylor (J_alpha α) := by
      intro α
      have hroot1 : IsAlgebraic ℚ (cexp (-2 * π * I * (α.b : ℂ) / (α.d : ℂ))) := by
        simpa [neg_mul] using isAlgebraic_rootOfUnity (-(α.b : ℤ)) α.hd
      have hroot2 : IsAlgebraic ℚ (cexp (2 * π * I * (α.b : ℂ) / (α.d : ℂ))) :=
        isAlgebraic_rootOfUnity (α.b : ℤ) α.hd
      exact hasAlgTaylor_mul
        (hasAlgTaylor_mul (hasAlgTaylor_pow hasAlgTaylor_id _) (hasAlgTaylor_const hroot1))
        (hasAlgTaylor_comp_mul_pow hasAlgTaylor_jCusp hroot2 (pow_pos α.ha 2))
    have hJ_alpha_val : ∀ (α : UpperTri n) (z : ℍ),
        J_alpha α (Periodic.qParam (n : ℝ) z) =
          (Periodic.qParam (n : ℝ) z) ^ (n ^ 2) * jFn (α.act z) := by
      intro α z
      have ha_le : α.a ≤ n := (Nat.le_mul_of_pos_right α.a α.hd).trans_eq α.had
      have ha2_le : α.a ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left ha_le 2
      simp only [J_alpha]
      rw [← qParam_upperTri_act hn_pos α z, jCusp_qParam, qParam_upperTri_act hn_pos α z]
      have hcancel : cexp (-2 * π * I * (α.b : ℂ) / (α.d : ℂ)) *
          cexp (2 * π * I * (α.b : ℂ) / (α.d : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        have : -2 * π * I * (α.b : ℂ) / (α.d : ℂ) + 2 * π * I * (α.b : ℂ) / (α.d : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero]
      have hpow : (Periodic.qParam (n : ℝ) z) ^ (n ^ 2 - α.a ^ 2) *
          (Periodic.qParam (n : ℝ) z) ^ (α.a ^ 2) = (Periodic.qParam (n : ℝ) z) ^ (n ^ 2) := by
        rw [← pow_add, Nat.sub_add_cancel ha2_le]
      calc (Periodic.qParam (n : ℝ) z) ^ (n ^ 2 - α.a ^ 2) *
            cexp (-2 * π * I * (α.b : ℂ) / (α.d : ℂ)) *
            (cexp (2 * π * I * (α.b : ℂ) / (α.d : ℂ)) *
              (Periodic.qParam (n : ℝ) z) ^ (α.a ^ 2) * jFn (α.act z))
          = ((Periodic.qParam (n : ℝ) z) ^ (n ^ 2 - α.a ^ 2) *
              (Periodic.qParam (n : ℝ) z) ^ (α.a ^ 2)) *
            (cexp (-2 * π * I * (α.b : ℂ) / (α.d : ℂ)) *
              cexp (2 * π * I * (α.b : ℂ) / (α.d : ℂ))) * jFn (α.act z) := by ring
        _ = (Periodic.qParam (n : ℝ) z) ^ (n ^ 2) * jFn (α.act z) := by rw [hpow, hcancel, mul_one]
    let Cpoly (t : ℂ) : Polynomial ℂ :=
      ∏ α ∈ S, (Polynomial.C (t ^ (n ^ 2)) * Polynomial.X - Polynomial.C (J_alpha α t))
    have hCpoly_alg : ∀ j, HasAlgTaylor (fun t ↦ (Cpoly t).coeff j) := by
      have hgen : ∀ (T : Finset (UpperTri n)) (j : ℕ),
          HasAlgTaylor (fun t ↦
            (∏ α ∈ T, (Polynomial.C (t ^ (n ^ 2)) * Polynomial.X - Polynomial.C (J_alpha α t))).coeff j) := by
        classical
        intro T
        induction T using Finset.induction with
        | empty =>
          intro j
          simp only [Finset.prod_empty, Polynomial.coeff_one]
          split_ifs
          · exact hasAlgTaylor_const isAlgebraic_one
          · exact hasAlgTaylor_const isAlgebraic_zero
        | @insert α T hα ih =>
          intro j
          have hstep : ∀ t : ℂ,
              (∏ β ∈ insert α T,
                (Polynomial.C (t ^ (n ^ 2)) * Polynomial.X - Polynomial.C (J_alpha β t))).coeff j =
              (if j = 0 then 0 else t ^ (n ^ 2) *
                (∏ β ∈ T, (Polynomial.C (t ^ (n ^ 2)) * Polynomial.X -
                  Polynomial.C (J_alpha β t))).coeff (j - 1)) -
              J_alpha α t *
                (∏ β ∈ T, (Polynomial.C (t ^ (n ^ 2)) * Polynomial.X -
                  Polynomial.C (J_alpha β t))).coeff j := by
            intro t
            rw [Finset.prod_insert hα, sub_mul, Polynomial.coeff_sub, mul_assoc,
              Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
            cases j <;> simp [Polynomial.coeff_X_mul]
          simp_rw [hstep]
          apply hasAlgTaylor_sub
          · split_ifs
            · exact hasAlgTaylor_const isAlgebraic_zero
            · exact hasAlgTaylor_mul (hasAlgTaylor_pow hasAlgTaylor_id _) (ih (j - 1))
          · exact hasAlgTaylor_mul (hJ_alpha_alg α) (ih j)
      exact hgen S
    have hCpoly_val : ∀ (z : ℍ),
        (Cpoly (Periodic.qParam (n : ℝ) z)).coeff k =
          (Periodic.qParam (n : ℝ) z) ^ (N * n ^ 2) * cFn k z := by
      intro z
      have hprod : Cpoly (Periodic.qParam (n : ℝ) z) =
          Polynomial.C ((Periodic.qParam (n : ℝ) z) ^ (N * n ^ 2)) * Fpoly z := by
        simp only [Cpoly, Fpoly]
        have h1 : ∀ α ∈ S,
            Polynomial.C ((Periodic.qParam (n : ℝ) z) ^ (n ^ 2)) * Polynomial.X -
              Polynomial.C (J_alpha α (Periodic.qParam (n : ℝ) z)) =
            Polynomial.C ((Periodic.qParam (n : ℝ) z) ^ (n ^ 2)) *
              (Polynomial.X - Polynomial.C (jFn (α.act z))) := fun α _ ↦ by
          rw [hJ_alpha_val α z, mul_sub, ← Polynomial.C_mul]
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
          ← hN_eq, ← Polynomial.C_pow, ← pow_mul, mul_comm (n ^ 2) N]
      rw [hprod, Polynomial.coeff_C_mul]
    have hEq_ball : (fun t : ℂ ↦ t ^ (N * n ^ 2) * cuspFunction 1 (gMod k) (t ^ n)) =ᶠ[𝓝 0]
        fun t ↦ (cuspFunction 1 ModularForm.discriminant (t ^ n)) ^ M * (Cpoly t).coeff k := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with t ht
      have htn_lt : ‖t ^ n‖ < 1 := by
        rw [norm_pow]
        have ht1 : ‖t‖ < 1 := by simpa [dist_zero_right] using ht
        exact pow_lt_one₀ (norm_nonneg t) ht1 hn_pos.ne'
      by_cases ht0 : t = 0
      · subst ht0
        have h00 : (0 : ℂ) ^ n = 0 := zero_pow hn_pos.ne'
        rw [h00]
        have hN_pos : 0 < N := by
          rw [hN_eq]
          refine Finset.card_pos.mpr ⟨⟨n, 1, 0, hn_pos, one_pos, mul_one n, one_pos, by simp⟩,
            mem_upperTriFinset _⟩
        have hNn : 0 < N * n ^ 2 := Nat.mul_pos hN_pos (pow_pos hn_pos 2)
        have hMpos : 0 < M := hM_eq ▸ Nat.mul_pos hN_pos hn_pos
        have hΔ0 : cuspFunction 1 ModularForm.discriminant 0 = 0 :=
          CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos
            one_mem_strictPeriods_SL
        rw [zero_pow hNn.ne', zero_mul, hΔ0, zero_pow hMpos.ne', zero_mul]
      · have ht_lt : ‖t‖ < 1 := by simpa [dist_zero_right] using ht
        have him := Periodic.im_invQParam_pos_of_norm_lt_one (Nat.cast_pos.mpr hn_pos) ht_lt ht0
        let z : ℍ := ⟨_, him⟩
        have hqz : Periodic.qParam (n : ℝ) z = t :=
          Periodic.qParam_right_inv (Nat.cast_ne_zero.mpr hn_pos.ne') ht0
        have hq1z : Periodic.qParam 1 z = t ^ n := by
          rw [← hqz]
          simp only [Periodic.qParam, ofReal_one, div_one, ← Complex.exp_nat_mul]
          congr 1
          have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
          push_cast
          field_simp [hn0]
        have hg_val : cuspFunction 1 (gMod k) (t ^ n) = (gMod k) z := by
          rw [← hq1z]
          exact eq_cuspFunction z one_ne_zero
            (SlashInvariantFormClass.periodic_comp_ofComplex (f := gMod k) one_mem_strictPeriods_SL)
        have hΔ_val : cuspFunction 1 ModularForm.discriminant (t ^ n) = ModularForm.discriminant z := by
          rw [← hq1z]
          exact eq_cuspFunction z one_ne_zero
            (SlashInvariantFormClass.periodic_comp_ofComplex (f := CuspForm.discriminant)
              one_mem_strictPeriods_SL)
        rw [hg_val, hΔ_val, ← hqz, hCpoly_val z, hgMod_apply]
        ring
    have hrhs_alg : HasAlgTaylor
        (fun t ↦ (cuspFunction 1 ModularForm.discriminant (t ^ n)) ^ M * (Cpoly t).coeff k) := by
      have hΔ_comp : HasAlgTaylor (fun t ↦ cuspFunction 1 ModularForm.discriminant (t ^ n)) := by
        simpa using hasAlgTaylor_comp_mul_pow hasAlgTaylor_cuspFunction_discriminant
          isAlgebraic_one hn_pos
      exact hasAlgTaylor_mul (hasAlgTaylor_pow hΔ_comp M) (hCpoly_alg k)
    have hgk_taylor : HasAlgTaylor (cuspFunction 1 (gMod k)) :=
      hasAlgTaylor_of_pow_mul_comp_pow
        (ModularFormClass.analyticAt_cuspFunction_zero (f := gMod k) one_pos one_mem_strictPeriods_SL)
        hn_pos (hasAlgTaylor_congr hEq_ball.symm hrhs_alg)
    intro m
    rw [qExpansion_coeff, ← one_div]
    exact isAlgebraic_mul (isAlgebraic_div isAlgebraic_one (isAlgebraic_natCast _))
      (hgk_taylor.2 m)
  choose aCoeff haCoeff_alg haCoeff_eq using
    fun k ↦ modularForm_basis_alg (gMod k) (hgMod_alg k)
  let Ppoly (k : ℕ) : Polynomial ℂ :=
    ∑ r ∈ Finset.range (M + 1), Polynomial.C (aCoeff k r) * Polynomial.X ^ r
  have hPpoly_eval : ∀ (k : ℕ) (z : ℍ), (Ppoly k).eval (jFn z) = cFn k z := by
    intro k z
    have hΔM : ModularForm.discriminant z ^ M ≠ 0 := pow_ne_zero M (discriminant_ne_zero z)
    have h1 := haCoeff_eq k z
    rw [hgMod_apply] at h1
    have h2 : ModularForm.discriminant z ^ M * cFn k z =
        ModularForm.discriminant z ^ M * (Ppoly k).eval (jFn z) := by
      calc ModularForm.discriminant z ^ M * cFn k z
          = ∑ r ∈ Finset.range (M + 1), aCoeff k r * (E₄ z ^ 3) ^ r *
              ModularForm.discriminant z ^ (M - r) := h1
        _ = ModularForm.discriminant z ^ M *
            ∑ r ∈ Finset.range (M + 1), aCoeff k r * jFn z ^ r := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              have hrle : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              rw [jFn, div_pow]
              have hsplit : ModularForm.discriminant z ^ M =
                  ModularForm.discriminant z ^ (M - r) * ModularForm.discriminant z ^ r := by
                rw [← pow_add, Nat.sub_add_cancel hrle]
              rw [hsplit]
              field_simp [discriminant_ne_zero z]
        _ = ModularForm.discriminant z ^ M * (Ppoly k).eval (jFn z) := by
              simp [Ppoly, Polynomial.eval_finsetSum]
    exact mul_left_cancel₀ hΔM h2.symm
  let Qpoly : Polynomial ℂ :=
    ∑ k ∈ Finset.range (N + 1), Ppoly k * Polynomial.X ^ k
  have hQpoly_eval : ∀ z : ℍ, Qpoly.eval (jFn z) = ∏ α ∈ S, (jFn z - jFn (α.act z)) := by
    intro z
    have hdeg : (Fpoly z).natDegree ≤ N := by
      refine (Polynomial.natDegree_prod_le S _).trans ?_
      have h1 : ∀ α ∈ S, (Polynomial.X - Polynomial.C (jFn (α.act z))).natDegree = 1 := fun α _ ↦
        Polynomial.natDegree_X_sub_C _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, ← hN_eq]
    have hsum : (Fpoly z).eval (jFn z) =
        ∑ k ∈ Finset.range (N + 1), (Fpoly z).coeff k * jFn z ^ k := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    calc Qpoly.eval (jFn z)
        = ∑ k ∈ Finset.range (N + 1), (Ppoly k).eval (jFn z) * jFn z ^ k := by
            simp [Qpoly, Polynomial.eval_finsetSum]
      _ = ∑ k ∈ Finset.range (N + 1), cFn k z * jFn z ^ k := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [hPpoly_eval]
      _ = (Fpoly z).eval (jFn z) := hsum.symm
      _ = ∏ α ∈ S, (jFn z - jFn (α.act z)) := by
            simp [Fpoly, Polynomial.eval_prod]
  have hQpoly_alg : ∀ m, IsAlgebraic ℚ (Qpoly.coeff m) := by
    intro m
    simp only [Qpoly, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_X_pow']
    refine isAlgebraic_finset_sum _ _ fun k _ ↦ ?_
    split_ifs
    · simp only [Ppoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      refine isAlgebraic_finset_sum _ _ fun r _ ↦ ?_
      split_ifs
      · exact haCoeff_alg k r
      · exact isAlgebraic_zero
    · exact isAlgebraic_zero
  have hQpoly_ne : Qpoly ≠ 0 := by
    intro hQ0
    have hfactor_ne : ∀ α ∈ S, ∀ᶠ z : ℍ in atImInfty, jFn z - jFn (α.act z) ≠ 0 := by
      intro α _
      have hq1 : Tendsto (fun z : ℍ ↦ Periodic.qParam 1 z) atImInfty (𝓝 0) :=
        UpperHalfPlane.qParam_tendsto_atImInfty one_pos
      have hqa : Tendsto (fun z : ℍ ↦ Periodic.qParam 1 (α.act z)) atImInfty (𝓝 0) := by
        have him : Tendsto (fun z : ℍ ↦ α.act z) atImInfty atImInfty := by
          rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
          change Tendsto (fun z : ℍ ↦ (α.act z).im) atImInfty atTop
          simp_rw [α.act_im]
          exact Filter.Tendsto.const_mul_atTop
            (div_pos (Nat.cast_pos.mpr α.ha) (Nat.cast_pos.mpr α.hd)) tendsto_comap
        exact (UpperHalfPlane.qParam_tendsto_atImInfty one_pos).comp him
      have hj1 : Tendsto (fun z : ℍ ↦ Periodic.qParam 1 z * jFn z) atImInfty (𝓝 1) := by
        have h := hasAlgTaylor_jCusp.1.continuousAt.tendsto.comp hq1
        rw [jCusp_zero] at h
        exact h.congr fun z ↦ jCusp_qParam z
      have hja : Tendsto (fun z : ℍ ↦ Periodic.qParam 1 (α.act z) * jFn (α.act z)) atImInfty (𝓝 1) := by
        have h := hasAlgTaylor_jCusp.1.continuousAt.tendsto.comp hqa
        rw [jCusp_zero] at h
        exact h.congr fun z ↦ jCusp_qParam (α.act z)
      rcases lt_trichotomy α.a α.d with hlt | heq | hgt
      · have hratio : Tendsto (fun z : ℍ ↦ Periodic.qParam 1 z / Periodic.qParam 1 (α.act z))
            atImInfty (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hnorm : ∀ z : ℍ, ‖Periodic.qParam 1 z / Periodic.qParam 1 (α.act z)‖ =
              Real.exp (-2 * π * (1 - (α.a : ℝ) / (α.d : ℝ)) * z.im) := fun z ↦ by
            rw [norm_div]
            have h1 : ‖Periodic.qParam 1 z‖ = Real.exp (-2 * π * z.im) := by
              simp [Periodic.qParam, Complex.norm_exp]
            have h2 : ‖Periodic.qParam 1 (α.act z)‖ =
                Real.exp (-2 * π * ((α.a : ℝ) / (α.d : ℝ)) * z.im) := α.norm_qParam_act z
            rw [h1, h2, ← Real.exp_sub]; ring_nf
          simp_rw [hnorm]
          have hcoeff : -2 * π * (1 - (α.a : ℝ) / (α.d : ℝ)) < 0 := by
            have hlt' : (α.a : ℝ) / (α.d : ℝ) < 1 :=
              (div_lt_one (Nat.cast_pos.mpr α.hd)).mpr (Nat.cast_lt.mpr hlt)
            nlinarith [pi_pos]
          rw [UpperHalfPlane.atImInfty]
          exact (Real.tendsto_exp_atBot.comp
            (Filter.Tendsto.const_mul_atTop_of_neg hcoeff tendsto_id)).comp tendsto_comap
        have hlim : Tendsto (fun z : ℍ ↦ Periodic.qParam 1 z * (jFn z - jFn (α.act z)))
            atImInfty (𝓝 1) := by
          have h := hj1.sub (hratio.mul hja)
          rw [zero_mul, sub_zero] at h
          refine h.congr fun z ↦ ?_
          have hne : Periodic.qParam 1 (α.act z) ≠ 0 := Complex.exp_ne_zero _
          field_simp [hne]
        filter_upwards [hlim.eventually_ne one_ne_zero] with z hz hzero
        exact hz (by rw [hzero, mul_zero])
      · have hd2 : 2 ≤ α.d := by
          have hsq : α.d * α.d = n := heq ▸ α.had
          nlinarith
        have hb_pos : 0 < α.b := by
          by_contra hb0
          have hb' : α.b = 0 := by omega
          have hprim := α.hprim
          rw [heq, hb', Nat.gcd_zero_left, Nat.gcd_self] at hprim
          omega
        set ζ : ℂ := cexp (-2 * π * I * (α.b : ℂ) / (α.d : ℂ))
        have hζ_ne : ζ ≠ 1 := by
          intro h1
          rw [Complex.exp_eq_one_iff] at h1
          obtain ⟨m, hm⟩ := h1
          have hdiv : -(α.b : ℂ) / (α.d : ℂ) = (m : ℂ) := by
            have hpi : (2 * π * I : ℂ) ≠ 0 :=
              mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)) I_ne_zero
            apply mul_left_cancel₀ hpi
            have : 2 * π * I * (-(α.b : ℂ) / (α.d : ℂ)) = -2 * π * I * (α.b : ℂ) / (α.d : ℂ) := by ring
            rw [this, hm]; ring
          have hmul : -(α.b : ℤ) = m * (α.d : ℤ) := by
            have hd0 : (α.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr α.hd.ne'
            have h2 : -(α.b : ℂ) = (m : ℂ) * (α.d : ℂ) := (div_eq_iff hd0).mp hdiv
            exact_mod_cast h2
          have hlt1 : (0 : ℤ) < (α.b : ℤ) := Int.natCast_pos.mpr hb_pos
          have hlt2 : (α.b : ℤ) < (α.d : ℤ) := Int.ofNat_lt.mpr α.hb
          have hm_neg : m < 0 := by nlinarith
          have hm_gt : -1 < m := by nlinarith
          omega
        have hratio_eq : ∀ z : ℍ, Periodic.qParam 1 z / Periodic.qParam 1 (α.act z) = ζ := fun z ↦ by
          simp only [Periodic.qParam, ofReal_one, div_one, UpperTri.act_coe, ζ, ← Complex.exp_sub]
          congr 1
          have hd0 : (α.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr α.hd.ne'
          rw [heq]
          field_simp [hd0]; ring
        have hlim : Tendsto (fun z : ℍ ↦ Periodic.qParam 1 z * (jFn z - jFn (α.act z)))
            atImInfty (𝓝 (1 - ζ)) := by
          have h := hj1.sub (hja.const_mul ζ)
          rw [mul_one] at h
          refine h.congr fun z ↦ ?_
          rw [← hratio_eq z]
          have hne : Periodic.qParam 1 (α.act z) ≠ 0 := Complex.exp_ne_zero _
          field_simp [hne]
        filter_upwards [hlim.eventually_ne (sub_ne_zero.mpr hζ_ne.symm)] with z hz hzero
        exact hz (by rw [hzero, mul_zero])
      · have hratio : Tendsto (fun z : ℍ ↦ Periodic.qParam 1 (α.act z) / Periodic.qParam 1 z)
            atImInfty (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hnorm : ∀ z : ℍ, ‖Periodic.qParam 1 (α.act z) / Periodic.qParam 1 z‖ =
              Real.exp (-2 * π * ((α.a : ℝ) / (α.d : ℝ) - 1) * z.im) := fun z ↦ by
            rw [norm_div]
            have h1 : ‖Periodic.qParam 1 z‖ = Real.exp (-2 * π * z.im) := by
              simp [Periodic.qParam, Complex.norm_exp]
            have h2 : ‖Periodic.qParam 1 (α.act z)‖ =
                Real.exp (-2 * π * ((α.a : ℝ) / (α.d : ℝ)) * z.im) := α.norm_qParam_act z
            rw [h1, h2, ← Real.exp_sub]; ring_nf
          simp_rw [hnorm]
          have hcoeff : -2 * π * ((α.a : ℝ) / (α.d : ℝ) - 1) < 0 := by
            have hgt' : 1 < (α.a : ℝ) / (α.d : ℝ) :=
              (one_lt_div (Nat.cast_pos.mpr α.hd)).mpr (Nat.cast_lt.mpr hgt)
            nlinarith [pi_pos]
          rw [UpperHalfPlane.atImInfty]
          exact (Real.tendsto_exp_atBot.comp
            (Filter.Tendsto.const_mul_atTop_of_neg hcoeff tendsto_id)).comp tendsto_comap
        have hlim : Tendsto (fun z : ℍ ↦ Periodic.qParam 1 (α.act z) * (jFn z - jFn (α.act z)))
            atImInfty (𝓝 (-1)) := by
          have h := (hratio.mul hj1).sub hja
          rw [zero_mul, zero_sub] at h
          refine h.congr fun z ↦ ?_
          have hne : Periodic.qParam 1 z ≠ 0 := Complex.exp_ne_zero _
          field_simp [hne]
        filter_upwards [hlim.eventually_ne (by norm_num : (-1 : ℂ) ≠ 0)] with z hz hzero
        exact hz (by rw [hzero, mul_zero])
    have hall : ∀ᶠ z : ℍ in atImInfty, ∀ α ∈ S, jFn z - jFn (α.act z) ≠ 0 :=
      Filter.eventually_all_finset S |>.mpr hfactor_ne
    obtain ⟨z, hz⟩ := hall.exists
    have hprod_ne : ∏ α ∈ S, (jFn z - jFn (α.act z)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hz
    rw [← hQpoly_eval z, hQ0, Polynomial.eval_zero] at hprod_ne
    exact hprod_ne rfl
  let z0 : ℍ := ⟨I * Real.sqrt n, by
    simp [Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)]⟩
  let M0 : Matrix (Fin 2) (Fin 2) ℤ := !![0, -(n : ℤ); 1, 0]
  have hM0_prim : IsPrimitiveDet n M0 := by
    refine ⟨by simp [M0, Matrix.det_fin_two], ?_⟩
    simp [M0]
  obtain ⟨γ0, α0, hγ0α0⟩ := hermite_exists hn_pos hM0_prim
  have hact_fix : γ0 • (α0.act z0) = z0 := by
    have h1 := upperTri_act_mul_SL α0 α0 1 1 (by simp) z0
    ext
    have hδd : denom γ0 (α0.act z0) ≠ 0 := UpperHalfPlane.denom_ne_zero γ0 (α0.act z0)
    have hdα : (α0.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr α0.hd.ne'
    have h00 : (γ0 0 0 : ℂ) * (α0.a : ℂ) = 0 := by
      have := congr_arg (Int.cast (R := ℂ)) (congr_fun (congr_fun hγ0α0 0) 0)
      simpa [UpperTri.mat, M0, Matrix.mul_apply, Fin.sum_univ_two] using this
    have h01 : (γ0 0 0 : ℂ) * (α0.b : ℂ) + (γ0 0 1 : ℂ) * (α0.d : ℂ) = -(n : ℂ) := by
      have := congr_arg (Int.cast (R := ℂ)) (congr_fun (congr_fun hγ0α0 0) 1)
      simpa [UpperTri.mat, M0, Matrix.mul_apply, Fin.sum_univ_two] using this
    have h10 : (γ0 1 0 : ℂ) * (α0.a : ℂ) = 1 := by
      have := congr_arg (Int.cast (R := ℂ)) (congr_fun (congr_fun hγ0α0 1) 0)
      simpa [UpperTri.mat, M0, Matrix.mul_apply, Fin.sum_univ_two] using this
    have h11 : (γ0 1 0 : ℂ) * (α0.b : ℂ) + (γ0 1 1 : ℂ) * (α0.d : ℂ) = 0 := by
      have := congr_arg (Int.cast (R := ℂ)) (congr_fun (congr_fun hγ0α0 1) 1)
      simpa [UpperTri.mat, M0, Matrix.mul_apply, Fin.sum_univ_two] using this
    have hδd' : (γ0 1 0 : ℂ) * (((α0.a : ℂ) * z0 + (α0.b : ℂ)) / (α0.d : ℂ)) + (γ0 1 1 : ℂ) ≠ 0 := by
      simpa [denom, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
        Int.coe_castRingHom, Matrix.map_apply, UpperTri.act_coe] using hδd
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperTri.act_coe]
    simp only [eq_intCast, Complex.ofReal_intCast]
    have hz0_sq : (z0 : ℂ) ^ 2 = -(n : ℂ) := by
      simp only [z0, mul_pow, I_sq, ← Complex.ofReal_pow,
        Real.sq_sqrt (Nat.cast_nonneg n)]
      simp
    rw [div_eq_iff hδd']
    field_simp [hdα]
    linear_combination (z0 : ℂ) * h00 + h01 - (z0 : ℂ) ^ 2 * h10 - (z0 : ℂ) * h11 - hz0_sq
  have hQ_root : Qpoly.eval (jFn z0) = 0 := by
    rw [hQpoly_eval z0]
    refine Finset.prod_eq_zero (mem_upperTriFinset α0) ?_
    rw [← jFn_SL_invariant γ0 (α0.act z0), hact_fix, sub_self]
  exact isAlgebraic_of_poly_root Qpoly hQpoly_ne hQpoly_alg hQ_root

theorem main_proof : ∀ n : ℕ, 1 ≤ n → IsAlgebraic ℚ (f n) := by
  intro n hn
  apply isAlgebraic_f_of_isAlgebraic_j n hn
  let z0 : ℍ := ⟨I * Real.sqrt n, by
    simp [Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < n))]⟩
  have hTz : ModularGroup.T • z0 = ⟨1 + I * Real.sqrt n, by
      simp [Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < n))]⟩ := by
    rw [UpperHalfPlane.modular_T_smul]
    ext
    simp [z0]
  rw [← hTz, jFn_SL_invariant]
  rcases eq_or_lt_of_le hn with rfl | hgt
  · convert isAlgebraic_jFn_I using 2
    ext; simp [z0]
  · exact isAlgebraic_jFn_sqrt n hgt

end OMA.P_mo_186183

theorem OMA.solution : type_of% @OMA.S_mo_186183.main :=
  OMA.P_mo_186183.main_proof

