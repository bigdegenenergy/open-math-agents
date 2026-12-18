import OMAStatements.S_mo_71856

open OMA.S_mo_71856

namespace OMA.P_mo_71856

lemma prime_pow_sub_one_ne (p : Nat.Primes) {n : ℕ} (hn : n ≠ 0) :
    (p : ℂ) ^ n - 1 ≠ 0 := by
  have h : 1 < (p : ℕ) ^ n := one_lt_pow₀ p.property.one_lt hn
  apply sub_ne_zero.mpr
  exact_mod_cast h.ne'

lemma euler_factor {z : ℂ} (hz : z ≠ 0) :
    (1 - z⁻¹)⁻¹ = z / (z - 1) := by
  have h : 1 - z⁻¹ = (z - 1) / z := by
    field_simp
  rw [h, inv_div]

lemma zeta_prod (n : ℕ) (hn : 1 < n) :
    HasProd (fun p : Nat.Primes ↦ (p : ℂ) ^ n / ((p : ℂ) ^ n - 1))
      (riemannZeta (n : ℂ)) := by
  have hre : 1 < (n : ℂ).re := by exact_mod_cast hn
  refine (riemannZeta_eulerProduct_hasProd hre).congr_fun fun p => ?_
  rw [Complex.cpow_neg, Complex.cpow_natCast]
  exact (euler_factor (pow_ne_zero n (by exact_mod_cast p.property.ne_zero :
    (p : ℂ) ≠ 0))).symm

lemma factor_identity (p : Nat.Primes) :
    (1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2)) =
      (((p : ℂ) ^ 2 / ((p : ℂ) ^ 2 - 1)) * ((p : ℂ) ^ 3 / ((p : ℂ) ^ 3 - 1))) /
        ((p : ℂ) ^ 6 / ((p : ℂ) ^ 6 - 1)) := by
  generalize hz : (p : ℂ) = z
  have hz0 : z ≠ 0 := by rw [← hz]; exact_mod_cast p.property.ne_zero
  have hz1 : z - 1 ≠ 0 := by
    rw [← hz]
    simpa only [pow_one] using prime_pow_sub_one_ne p one_ne_zero
  have h2 : z ^ 2 - 1 ≠ 0 := hz ▸ prime_pow_sub_one_ne p (by decide : 2 ≠ 0)
  have h3 : z ^ 3 - 1 ≠ 0 := hz ▸ prime_pow_sub_one_ne p (by decide : 3 ≠ 0)
  have h6 : z ^ 6 - 1 ≠ 0 := hz ▸ prime_pow_sub_one_ne p (by decide : 6 ≠ 0)
  have hd : z - z ^ 2 ≠ 0 := by
    rw [show z - z ^ 2 = -(z * (z - 1)) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero hz0 hz1)
  have h1 : 1 - z ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hz1).symm
  field_simp [hz0, hd, h1, h2, h3, h6] <;> ring_nf <;> field_simp [h1] <;> ring

lemma zeta_six : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by decide)
  norm_num [show bernoulli 6 = 1 / 42 by decide +kernel, Nat.factorial] at h
  rw [h]
  ring

end OMA.P_mo_71856

open OMA.P_mo_71856

theorem OMA.solution : type_of% @OMA.S_mo_71856.main := by
  change riemannZeta 3 = (2 * (Real.pi : ℂ) ^ 4 / 315) *
    ∏' p : Nat.Primes, (1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2))
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h6 : riemannZeta 6 ≠ 0 := by
    rw [zeta_six]
    exact div_ne_zero (pow_ne_zero _ hpi) (by norm_num)
  have h := ((zeta_prod 2 (by decide)).mul (zeta_prod 3 (by decide))).div₀
    (zeta_prod 6 (by decide)) (by simpa using h6)
  have hp := (h.congr_fun factor_identity).tprod_eq
  push_cast at hp
  rw [hp, riemannZeta_two, zeta_six]
  field_simp [hpi] <;> ring
