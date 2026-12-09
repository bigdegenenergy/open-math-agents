import OMAStatements.S_mo_428113

open OMA.S_mo_428113
open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries
open scoped ArithmeticFunction.sigma

namespace OMA.P_mo_428113

def S (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (ArithmeticFunction.sigma k n : ℤ)

noncomputable def P4 : PowerSeries ℤ := 1 + PowerSeries.C 240 * S 3
noncomputable def P6 : PowerSeries ℤ := 1 - PowerSeries.C 504 * S 5
noncomputable def A : PowerSeries ℤ := P4 ^ 3
noncomputable def B : PowerSeries ℤ := P6 ^ 2

noncomputable def F12 : ModularForm 𝒮ℒ 12 := E (by norm_num : 3 ≤ 12)

lemma q4 : qExpansion 1 E₄ = PowerSeries.map (Int.castRingHom ℂ) P4 := by
  ext m
  rw [E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩, PowerSeries.coeff_map]
  simp only [P4, map_add, PowerSeries.coeff_C_mul, S, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hm : m = 0
  · subst m
    simp
  · norm_num [hm, show bernoulli 4 = -1 / 30 by decide +kernel]

lemma q6 : qExpansion 1 E₆ = PowerSeries.map (Int.castRingHom ℂ) P6 := by
  ext m
  rw [E_qExpansion_coeff (by norm_num : 3 ≤ 6) ⟨3, rfl⟩, PowerSeries.coeff_map]
  simp only [P6, map_sub, PowerSeries.coeff_C_mul, S, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hm : m = 0
  · subst m
    simp
  · norm_num [hm, show bernoulli 6 = 1 / 42 by decide +kernel]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma q12 (m : ℕ) : (qExpansion 1 F12).coeff m =
    if m = 0 then 1 else (65520 / 691 : ℂ) * ArithmeticFunction.sigma 11 m := by
  unfold F12
  rw [E_qExpansion_coeff (by norm_num : 3 ≤ 12) ⟨6, rfl⟩]
  norm_num [show bernoulli 12 = -691 / 2730 by decide +kernel]

lemma decomp (f : ModularForm 𝒮ℒ 12) (hf : (qExpansion 1 f).coeff 0 = 1) :
    qExpansion 1 f - qExpansion 1 F12 =
      ((qExpansion 1 f).coeff 1 - 65520 / 691) • qExpansion 1 ModularForm.discriminant := by
  have h : IsCuspForm (f - F12) := by
    rw [isCuspForm_iff_coeffZero_eq_zero, FunLike.coe_sub,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, map_sub, hf, q12]
    simp
  obtain ⟨g, hg⟩ := h
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve g
  have hg' : (g : ℍ → ℂ) = (f - F12 : ModularForm 𝒮ℒ 12) := congrArg DFunLike.coe hg
  have hc' : (c • CuspForm.discriminant : ℍ → ℂ) = g := congrArg DFunLike.coe hc
  have hq := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c CuspForm.discriminant
  rw [hc', hg', FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL] at hq
  have h1 := congrArg (PowerSeries.coeff 1) hq
  norm_num [q12, ArithmeticFunction.sigma_one, PowerSeries.coeff_smul,
    discriminant_qExpansion_coeff_one] at h1
  rw [h1]
  exact hq

lemma rels (m : ℕ) (hm : m ≠ 0) :
    (691 : ℂ) * (A.coeff m : ℂ) =
      65520 * (ArithmeticFunction.sigma 11 m : ℂ) + 432000 * tau m ∧
    (691 : ℂ) * (B.coeff m : ℂ) =
      65520 * (ArithmeticFunction.sigma 11 m : ℂ) - 762048 * tau m := by
  let a : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E₄.pow 3)
  let b : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E₆.pow 2)
  have ha : qExpansion 1 a = (qExpansion 1 E₄)^3 := by
    simp [a, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hb : qExpansion 1 b = (qExpansion 1 E₆)^2 := by
    simp [b, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have da := decomp a (by
    rw [ha, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
      E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩]
    norm_num)
  have db := decomp b (by
    rw [hb, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
      E_qExpansion_coeff_zero (by norm_num : 3 ≤ 6) ⟨3, rfl⟩]
    norm_num)
  have a1 : (qExpansion 1 a).coeff 1 = 720 := by
    norm_num [ha, PowerSeries.coeff_one_pow, E₄_qExpansion_coeff_one,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩]
  have b1 : (qExpansion 1 b).coeff 1 = -1008 := by
    norm_num [hb, PowerSeries.coeff_one_pow, E₆_qExpansion_coeff_one,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      E_qExpansion_coeff_zero (by norm_num : 3 ≤ 6) ⟨3, rfl⟩]
  rw [a1, ha, q4, ← map_pow, ← A] at da
  rw [b1, hb, q6, ← map_pow, ← B] at db
  have da' := congrArg (PowerSeries.coeff m) da
  have db' := congrArg (PowerSeries.coeff m) db
  simp [q12, hm, PowerSeries.coeff_smul] at da' db'
  unfold tau
  constructor
  · linear_combination 691 * da'
  · linear_combination 691 * db'

lemma sum_div12 (m : ℕ) :
    (12 : ℤ) ∣ ((PowerSeries.C 5 * S 3 + PowerSeries.C 7 * S 5).coeff m) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp
  have h : ∀ x : ZMod 12, 5*x^3+7*x^5=0 := by decide
  simp only [map_add, PowerSeries.coeff_C_mul, S, PowerSeries.coeff_mk,
    ArithmeticFunction.sigma_apply, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
    Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
  push_cast
  exact Finset.sum_eq_zero fun x _ => h x

lemma ab_div (m : ℕ) : (1728 : ℤ) ∣ A.coeff m - B.coeff m := by
  have h : A - B = PowerSeries.C 144 * (PowerSeries.C 5 * S 3 + PowerSeries.C 7 * S 5) +
      PowerSeries.C 1728 * (PowerSeries.C 100 * S 3^2 +
        PowerSeries.C 8000 * S 3^3 - PowerSeries.C 147 * S 5^2) := by
    simp only [A, B, P4, P6, map_ofNat]
    ring
  have h' := congrArg (PowerSeries.coeff m) h
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul] at h'
  obtain ⟨z,hz⟩ := sum_div12 m
  simp only [map_add, PowerSeries.coeff_C_mul] at hz
  rw [hz] at h'
  refine ⟨z + (PowerSeries.C 100 * S 3^2 + PowerSeries.C 8000 * S 3^3 -
      PowerSeries.C 147 * S 5^2).coeff m, ?_⟩
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul]
  linarith

lemma witness (m : ℕ) (hm : m ≠ 0) : ∃ z : ℤ,
    (ArithmeticFunction.sigma 11 m : ℂ) - tau m = 691 * (z : ℂ) := by
  obtain ⟨ha,hb⟩ := rels m hm
  obtain ⟨t,ht⟩ := ab_div m
  have ht' : (A.coeff m : ℂ) - (B.coeff m : ℂ) = 1728 * (t : ℂ) := by exact_mod_cast ht
  have htau : tau m = (t : ℂ) := by linear_combination (hb - ha + 691 * ht') / 1194048
  have hi : 691 * A.coeff m = 65520 * (ArithmeticFunction.sigma 11 m : ℤ) + 432000 * t := by
    rw [htau] at ha
    exact_mod_cast ha
  have hdiv : (691 : ℤ) ∣ (ArithmeticFunction.sigma 11 m : ℤ) - t := by omega
  obtain ⟨z,hz⟩ := hdiv
  exact ⟨z, by rw [htau]; exact_mod_cast hz⟩

end OMA.P_mo_428113

open OMA.P_mo_428113

theorem OMA.solution : type_of% @OMA.S_mo_428113.main := by
  classical
  let z : ℕ → ℤ := fun m => if hm : m ≠ 0 then Classical.choose (witness m hm) else 0
  have hz (m : ℕ) (hm : m ≠ 0) :
      (ArithmeticFunction.sigma 11 m : ℂ) - tau m = 691 * (z m : ℂ) := by
    simpa [z, hm] using Classical.choose_spec (witness m hm)
  have h0 : P4.coeff 0 = 1 := by simp [P4, S]
  have h1 : P4.coeff 1 = 240 := by
    simp only [P4, map_add, PowerSeries.coeff_C_mul, S, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    norm_num [ ArithmeticFunction.sigma_one]
  have h2 : P4.coeff 2 = 2160 := by
    simp only [P4, map_add, PowerSeries.coeff_C_mul, S, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    norm_num [ show ArithmeticFunction.sigma 3 2 = 9 by decide]
  have h3 : P4.coeff 3 = 6720 := by
    simp only [P4, map_add, PowerSeries.coeff_C_mul, S, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    norm_num [ show ArithmeticFunction.sigma 3 3 = 28 by decide]
  have ha2 : A.coeff 2 = 179280 := by
    norm_num [A, pow_succ, PowerSeries.coeff_mul, h0, h1, h2,
      show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = ({(0,1),(1,0)} : Finset (ℕ × ℕ)) by rfl,
      show Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = ({(0,2),(1,1),(2,0)} : Finset (ℕ × ℕ)) by rfl]
  have ha3 : A.coeff 3 = 16954560 := by
    norm_num [A, pow_succ, PowerSeries.coeff_mul, h0, h1, h2, h3,
      show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = ({(0,1),(1,0)} : Finset (ℕ × ℕ)) by rfl,
      show Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = ({(0,2),(1,1),(2,0)} : Finset (ℕ × ℕ)) by rfl,
      show Finset.HasAntidiagonal.antidiagonal (3 : ℕ) = ({(0,3),(1,2),(2,1),(3,0)} : Finset (ℕ × ℕ)) by rfl]
  have z2 : z 2 = 3 := by
    have h := (rels 2 (by decide)).1
    have hh := hz 2 (by decide)
    norm_num [ha2, show ArithmeticFunction.sigma 11 2 = 2049 by decide] at h hh
    have : (z 2 : ℂ) = 3 := by linear_combination (h - 432000 * hh) / 298512000
    exact_mod_cast this
  have z3 : z 3 = 256 := by
    have h := (rels 3 (by decide)).1
    have hh := hz 3 (by decide)
    norm_num [ha3, show ArithmeticFunction.sigma 11 3 = 177148 by decide] at h hh
    have : (z 3 : ℂ) = 256 := by linear_combination (h - 432000 * hh) / 298512000
    exact_mod_cast this
  refine ⟨fun m => 65520 * z m, ?_, ?_⟩
  · intro m hm
    push_cast
    rw [hz m (by omega)]
    ring
  · intro d
    constructor
    · intro hd
      have h2 := hd 2 (by decide)
      have h3 := hd 3 (by decide)
      change d ∣ 65520 * z 2 at h2
      change d ∣ 65520 * z 3 at h3
      rw [z2] at h2
      rw [z3] at h3
      norm_num at h2 h3
      have hh := dvd_sub h3 (dvd_mul_of_dvd_right h2 (85 : ℤ))
      norm_num at hh
      exact hh
    · intro hd m _
      exact dvd_mul_of_dvd_left hd _
