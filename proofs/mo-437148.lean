import OMAStatements.S_mo_437148

open OMA.S_mo_437148 UpperHalfPlane ModularForm MatrixGroups EisensteinSeries PowerSeries

namespace OMA.P_mo_437148

noncomputable abbrev D : ModularForm 𝒮ℒ 12 := CuspForm.discriminant
noncomputable abbrev U : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E4.pow 3)
noncomputable abbrev V : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E6.pow 2)
noncomputable abbrev Q (f : ModularForm 𝒮ℒ 12) := qExpansion 1 f
noncomputable abbrev T : ModularForm 𝒮ℒ 12 := U - (720 : ℂ) • D

lemma qs (f g : ModularForm 𝒮ℒ 12) : Q (f - g) = Q f - Q g :=
  ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f g

lemma qm (a : ℂ) (f : ModularForm 𝒮ℒ 12) : Q (a • f) = a • Q f :=
  ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL a f

lemma d0 : (Q D).coeff 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL

lemma d1 : (Q D).coeff 1 = 1 := discriminant_qExpansion_coeff_one

lemma e0 : (Q E12).coeff 0 = 1 := E_qExpansion_coeff_zero _ ⟨6, rfl⟩

set_option maxHeartbeats 2000000 in
lemma epos (m : ℕ) (hm : m ≠ 0) :
    (Q E12).coeff m = (65520 / 691 : ℂ) * (ArithmeticFunction.sigma 11 m : ℂ) := by
  have hb : bernoulli 12 = -691 / 2730 := by decide +kernel
  unfold E12
  rw [E_qExpansion_coeff _ ⟨6, rfl⟩, if_neg hm, hb]
  norm_num

lemma decomp (f : ModularForm 𝒮ℒ 12) (z : ℍ) :
    f z = (Q f).coeff 0 * E12 z +
      ((Q f).coeff 1 - (65520 / 691 : ℂ) * (Q f).coeff 0) * D z := by
  obtain ⟨g, hg⟩ := sub_smul_isCuspForm f E12 e0
  obtain ⟨b, hb⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve g
  have h : f - (Q f).coeff 0 • E12 = b • D := by
    apply ModularForm.ext
    intro x
    exact (DFunLike.congr_fun hg x).symm.trans (DFunLike.congr_fun hb x).symm
  have hc := congrArg (fun F : ModularForm 𝒮ℒ 12 => (Q F).coeff 1) h
  simp only [qs, qm, map_sub, coeff_smul, smul_eq_mul, d1, mul_one,
    epos 1 one_ne_zero, ArithmeticFunction.sigma_one, Nat.cast_one] at hc
  have hx := DFunLike.congr_fun h z
  change f z - (Q f).coeff 0 * E12 z = b * D z at hx
  rw [← hc] at hx
  linear_combination hx

def S (k : ℕ) : PowerSeries ℤ := PowerSeries.mk fun m => ArithmeticFunction.sigma k m

noncomputable abbrev ZC := PowerSeries.map (Int.castRingHom ℂ)

lemma q4 (m : ℕ) : (qExpansion 1 E4).coeff m =
    (if m = 0 then 1 else 0) + 240 * (ArithmeticFunction.sigma 3 m : ℂ) := by
  unfold E4
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩]
  split <;> norm_num [*, show bernoulli 4 = -1 / 30 by decide +kernel]

lemma q6 (m : ℕ) : (qExpansion 1 E6).coeff m =
    (if m = 0 then 1 else 0) - 504 * (ArithmeticFunction.sigma 5 m : ℂ) := by
  unfold E6
  rw [E_qExpansion_coeff _ ⟨3, rfl⟩]
  split <;> norm_num [*, show bernoulli 6 = 1 / 42 by decide +kernel] <;> ring

lemma qu : Q U = (qExpansion 1 E4)^3 :=
  ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E4 3

lemma qv : Q V = (qExpansion 1 E6)^2 :=
  ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E6 2

lemma uv : Q U - Q V = C (1728 : ℂ) * Q D := by
  have h : U - V = (1728 : ℂ) • D := by
    apply ModularForm.ext
    intro z
    change E4 z ^ 3 - E6 z ^ 2 = 1728 * ModularForm.discriminant z
    have hd := discriminant_eq_E₄_cube_sub_E₆_sq z
    change ModularForm.discriminant z = (E4 z ^ 3 - E6 z ^ 2) / 1728 at hd
    linear_combination -1728 * hd
  rw [← qs, h, qm, PowerSeries.smul_eq_C_mul]

def weighted (m : ℕ) : ℤ :=
  5 * (ArithmeticFunction.sigma 3 m : ℤ) + 7 * (ArithmeticFunction.sigma 5 m : ℤ)

lemma weighted_dvd (m : ℕ) : (12 : ℤ) ∣ weighted m := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp
  have hz : ∀ x : ZMod 12, 5 * x^3 + 7 * x^5 = 0 := by decide +kernel
  simp only [weighted, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
    ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  simp [hz]

def W : PowerSeries ℤ := PowerSeries.mk fun m => weighted m / 12

lemma lin : C (12 : ℂ) * ZC W = C 5 * ZC (S 3) + C 7 * ZC (S 5) := by
  ext m
  simp only [coeff_C_mul, map_add, coeff_map, W, S, coeff_mk, Int.coe_castRingHom]
  exact_mod_cast calc
    (12 : ℤ) * (weighted m / 12) = weighted m := Int.mul_ediv_cancel' (weighted_dvd m)
    _ = _ := rfl

noncomputable def DI : PowerSeries ℤ := W + C 100 * (S 3)^2 + C 8000 * (S 3)^3 - C 147 * (S 5)^2

lemma ucast : qExpansion 1 E4 = ZC (1 + C 240 * S 3) := by
  ext m
  rw [q4]
  simp only [map_add, map_sub, map_mul, map_one, PowerSeries.map_C, Int.coe_castRingHom,
    Int.cast_ofNat, coeff_C_mul, map_add, map_sub, coeff_one,
    coeff_map, S, coeff_mk, Int.coe_castRingHom, Int.cast_natCast]

lemma vcast : qExpansion 1 E6 = ZC (1 - C 504 * S 5) := by
  ext m
  rw [q6]
  simp only [map_add, map_sub, map_mul, map_one, PowerSeries.map_C, Int.coe_castRingHom,
    Int.cast_ofNat, coeff_C_mul, map_add, map_sub, coeff_one,
    coeff_map, S, coeff_mk, Int.coe_castRingHom, Int.cast_natCast]

lemma dcast : Q D = ZC DI := by
  have h := uv
  rw [qu, qv, ucast, vcast] at h
  simp only [map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_C,
    Int.coe_castRingHom, Int.cast_ofNat] at h ⊢
  unfold DI
  simp only [map_add, map_sub, map_mul, map_pow, PowerSeries.map_C, Int.coe_castRingHom,
    Int.cast_ofNat]
  have he : C (1728 : ℂ) * Q D =
      C 1728 * (ZC W + C 100 * ZC (S 3)^2 + C 8000 * ZC (S 3)^3 - C 147 * ZC (S 5)^2) := by
    have hl := lin
    simp only [map_ofNat] at h hl ⊢
    linear_combination -h - 144 * hl
  exact mul_left_cancel₀ (by simp : C (1728 : ℂ) ≠ 0) he

lemma tcast : Q T = ZC ((1 + C 240 * S 3)^3 - C 720 * DI) := by
  rw [qs, qm, qu, ucast, dcast, PowerSeries.smul_eq_C_mul]
  simp only [map_sub, map_pow, map_mul, map_add, map_one, PowerSeries.map_C, map_ofNat]

lemma tc : (Q T).coeff 0 = 1 ∧ (Q T).coeff 1 = 0 := by
  rw [qs, qm, qu]
  have h0 : (qExpansion 1 E4).coeff 0 = 1 := E_qExpansion_coeff_zero _ ⟨2, rfl⟩
  have h1 : (qExpansion 1 E4).coeff 1 = 240 := E₄_qExpansion_coeff_one
  constructor
  · simp only [map_sub, coeff_smul, d0, smul_zero, sub_zero]
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, h0, one_pow]
  · rw [map_sub, coeff_smul, d1, coeff_one_pow, ← coeff_zero_eq_constantCoeff_apply, h0, h1]
    norm_num

lemma teq (f : ModularForm 𝒮ℒ 12) (h0 : (Q f).coeff 0 = 1) (h1 : (Q f).coeff 1 = 0) :
    f = T := by
  apply ModularForm.ext
  intro z
  rw [decomp f z, decomp T z, h0, h1, tc.1, tc.2]

lemma tq (m : ℕ) (hm : m ≠ 0) :
    (Q T).coeff m = (65520 / 691 : ℂ) *
      ((ArithmeticFunction.sigma 11 m : ℂ) - (Q D).coeff m) := by
  have h : T = E12 - (65520 / 691 : ℂ) • D := by
    apply ModularForm.ext
    intro z
    have ht := decomp T z
    rw [tc.1, tc.2, one_mul, mul_one, zero_sub, neg_mul, ← sub_eq_add_neg] at ht
    exact ht
  rw [h, qs, qm, map_sub, coeff_smul, smul_eq_mul, epos m hm, mul_sub]

lemma sig2 (k : ℕ) : ArithmeticFunction.sigma k 2 = 1 + 2^k := by
  simpa [Finset.sum_range_succ] using (ArithmeticFunction.sigma_apply_prime_pow (k := k)
    (i := 1) Nat.prime_two)

lemma sig3 (k : ℕ) : ArithmeticFunction.sigma k 3 = 1 + 3^k := by
  simpa [Finset.sum_range_succ] using (ArithmeticFunction.sigma_apply_prime_pow (k := k)
    (i := 1) Nat.prime_three)

lemma dsmall : (Q D).coeff 2 = -24 ∧ (Q D).coeff 3 = 252 := by
  constructor
  · have h : (Q U - Q V).coeff 2 = (C 1728 * Q D).coeff 2 := congrArg (coeff 2) uv
    rw [qu, qv] at h
    norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, q4, q6, sig2, sig3, ArithmeticFunction.sigma_one,
      -coeff_zero_eq_constantCoeff, coeff_C_mul] at h
    linear_combination -h / 1728
  · have h : (Q U - Q V).coeff 3 = (C 1728 * Q D).coeff 3 := congrArg (coeff 3) uv
    rw [qu, qv] at h
    norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, q4, q6, sig2, sig3, ArithmeticFunction.sigma_one,
      -coeff_zero_eq_constantCoeff, coeff_C_mul] at h
    linear_combination -h / 1728

end OMA.P_mo_437148

open OMA.P_mo_437148

theorem OMA.solution : type_of% @OMA.S_mo_437148.main := by
  refine ⟨⟨e0, epos⟩, decomp, ⟨⟨T, tc, fun f hf => teq f hf.1 hf.2⟩, ?_⟩,
    ⟨?_, ?_⟩, ⟨⟨d1, dsmall.1, dsmall.2⟩, ?_⟩⟩
  · intro f h0 h1 z
    have h : f z = E12 z - (65520 / 691 : ℂ) * D z := by
      simpa [h0, h1, sub_eq_add_neg] using decomp f z
    have hu : f z = E4 z ^ 3 - 720 * D z := DFunLike.congr_fun (teq f h0 h1) z
    have hd := discriminant_eq_E₄_cube_sub_E₆_sq z
    have ha : D z = (ModularForm.eta z)^24 := rfl
    have hp : (2 * Real.pi : ℂ)^12 ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    refine ⟨h, hu, ?_, ?_, ?_, rfl, ?_, ?_⟩
    · change ModularForm.discriminant z = (E4 z ^ 3 - E6 z ^ 2) / 1728 at hd
      change f z = _ at ⊢
      change f z = E4 z ^ 3 - 720 * ModularForm.discriminant z at hu
      linear_combination hu - 720 * hd
    · rw [h, ← ha]
      ring
    · rw [h, ← discriminant_eq_q_prod]
      change E12 z - (E12 z - (65520 / 691 : ℂ) * D z) = (65520 / 691 : ℂ) * D z
      ring
    · rw [h, deltaTao]
      change E12 z - (65520 / 691 : ℂ) / (2 * Real.pi : ℂ)^12 *
        ((2 * Real.pi : ℂ)^12 * D z) = _
      field_simp [hp]
    · rw [h]
      intro he
      have he' : (65520 / 691 : ℂ) * D z = 0 := by linear_combination -he
      exact (mul_ne_zero (by norm_num) (discriminant_ne_zero z)) he'
  · intro m
    exact ⟨DI.coeff m, by change (Q D).coeff m = _; rw [dcast, coeff_map]; rfl⟩
  · intro f h0 h1 m hm
    change (Q f).coeff m = _ ∧ _
    rw [teq f h0 h1]
    have ht : (Q D).coeff m = (DI.coeff m : ℂ) := by rw [dcast, coeff_map]; rfl
    let r := ((1 + C 240 * S 3)^3 - C 720 * DI).coeff m
    have hr : (Q T).coeff m = (r : ℂ) := by rw [tcast, coeff_map]; rfl
    refine ⟨tq m hm, r, DI.coeff m, hr, ht, ?_⟩
    have hc := tq m hm
    rw [ht, hr] at hc
    have hi : 691 * r = 65520 * ((ArithmeticFunction.sigma 11 m : ℤ) - DI.coeff m) := by
      exact_mod_cast (show (691 : ℂ) * (r : ℂ) =
        65520 * ((ArithmeticFunction.sigma 11 m : ℂ) - (DI.coeff m : ℂ)) by
        linear_combination 691 * hc)
    refine ⟨199 * r - 18869 * ((ArithmeticFunction.sigma 11 m : ℤ) - DI.coeff m), ?_⟩
    omega
  · intro f h0 h1
    change (Q f).coeff 2 = _ ∧ (Q f).coeff 3 = _
    rw [teq f h0 h1, tq 2 (by decide), tq 3 (by decide), dsmall.1, dsmall.2]
    norm_num [sig2, sig3]
