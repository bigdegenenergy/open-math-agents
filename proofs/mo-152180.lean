import OMAStatements.S_mo_152180

open OMA.S_mo_152180
open MeasureTheory Set Filter
open scoped Topology BigOperators Interval

namespace OMA.P_mo_152180

/-! ### Part 1: Case x = 0 via Beta integral -/

private lemma prod_range_add_eq_ascPochhammer (R : Type*) [CommRing R] (u : R) (n : ℕ) :
    ∏ j ∈ Finset.range n, (u + (j : R)) = (ascPochhammer R n).eval u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]

private lemma integrand_x_zero_eq (a : ℝ) (N k : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    integrand a 0 N k t =
      (t : ℂ) ^ ((1 - (a : ℂ)) - 1) * (1 - (t : ℂ)) ^ (((N + 1 : ℕ) : ℂ) - 1) := by
  have ht0' : 0 ≤ t := ht0.le
  have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
  simp only [integrand, zero_mul, mul_zero, sub_zero]
  have hgauss : gauss (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) 0 = 1 := by
    simp [gauss]
  rw [hgauss, mul_one, Complex.ofReal_one, Complex.one_cpow, mul_one]
  push_cast
  have h1 : ((t ^ (-a) : ℝ) : ℂ) = (t : ℂ) ^ (-(a : ℂ)) := by
    simpa using Complex.ofReal_cpow ht0' (-a)
  rw [h1, ← Complex.cpow_natCast (1 - (t : ℂ)) N]
  congr 2 <;> ring

private lemma x_zero_case (a : ℝ) (N k : ℕ) (ha0 : 0 < a) (ha1 : a < 1) :
    IntervalIntegrable (integrand a 0 N k) volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, integrand a 0 N k t) = closedForm a 0 N k := by
  have hu : 0 < (1 - (a : ℂ)).re := by simp [sub_pos, ha1]
  have hv : 0 < ((N + 1 : ℕ) : ℂ).re := by simp; positivity
  have hbeta_int := Complex.betaIntegral_convergent hu hv
  have h_ae : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      integrand a 0 N k t =
        (t : ℂ) ^ ((1 - (a : ℂ)) - 1) * (1 - (t : ℂ)) ^ (((N + 1 : ℕ) : ℂ) - 1) := by
    have hne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with t ht_ne ht
    rw [uIoc_of_le zero_le_one] at ht
    exact integrand_x_zero_eq a N k ht.1 (lt_of_le_of_ne ht.2 ht_ne)
  have h_ae_restrict : (fun t => integrand a 0 N k t) =ᵐ[volume.restrict (Ι (0 : ℝ) 1)]
      (fun t => (t : ℂ) ^ ((1 - (a : ℂ)) - 1) * (1 - (t : ℂ)) ^ (((N + 1 : ℕ) : ℂ) - 1)) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact h_ae
  refine ⟨hbeta_int.congr_ae h_ae_restrict.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae h_ae]
  push_cast
  change Complex.betaIntegral (1 - (a : ℂ)) ((N : ℂ) + 1) = closedForm a 0 N k
  rw [Complex.betaIntegral_eval_nat_add_one_right hu N,
    prod_range_add_eq_ascPochhammer ℂ (1 - (a : ℂ)) (N + 1)]
  simp only [closedForm, ↓reduceIte]
  have h_poch : (((ascPochhammer ℝ (N + 1)).eval (1 - a) : ℝ) : ℂ) =
      (ascPochhammer ℂ (N + 1)).eval (1 - (a : ℂ)) := by
    rw [← prod_range_add_eq_ascPochhammer ℝ (1 - a) (N + 1),
      ← prod_range_add_eq_ascPochhammer ℂ (1 - (a : ℂ)) (N + 1)]
    push_cast; rfl
  push_cast
  rw [h_poch]

/-! ### Part 2: Coefficient bounds and summability -/

private lemma abs_ascPochhammer_neg_div_factorial_le (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    ∀ m : ℕ, 1 ≤ m →
      |(ascPochhammer ℝ m).eval (-a)| / (m.factorial : ℝ) ≤ a * (m : ℝ) ^ (-(a + 1)) := by
  intro m hm
  suffices h : (m : ℝ) ^ (a + 1) * (|(ascPochhammer ℝ m).eval (-a)| / (m.factorial : ℝ)) ≤ a by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hpow : 0 < (m : ℝ) ^ (a + 1) := Real.rpow_pos_of_pos hm_pos _
    rw [Real.rpow_neg hm_pos.le, le_mul_inv_iff₀ hpow, mul_comm]
    linarith
  induction m, hm using Nat.le_induction with
  | base => simp [abs_of_pos ha0]
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hma_pos : 0 < (m : ℝ) - a := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      linarith
    have hstep : |(ascPochhammer ℝ (m + 1)).eval (-a)| / ((m + 1).factorial : ℝ) =
        (|(ascPochhammer ℝ m).eval (-a)| / (m.factorial : ℝ)) * (((m : ℝ) - a) / ((m : ℝ) + 1)) := by
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, abs_mul, Nat.factorial_succ, Nat.cast_mul]
      have h_abs : |-a + (m : ℝ)| = (m : ℝ) - a := by
        rw [add_comm, ← sub_eq_add_neg, abs_of_pos hma_pos]
      rw [h_abs]
      push_cast; field_simp
    have hbern : (1 + 1 / (m : ℝ)) ^ a ≤ 1 + a * (1 / (m : ℝ)) :=
      rpow_one_add_le_one_add_mul_self (by linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]) ha0.le ha1.le
    have hratio : ((m : ℝ) - a) / (m : ℝ) * (1 + 1 / (m : ℝ)) ^ a ≤ 1 := by
      have h1 : 0 ≤ ((m : ℝ) - a) / (m : ℝ) := div_nonneg hma_pos.le hm_pos.le
      calc ((m : ℝ) - a) / (m : ℝ) * (1 + 1 / (m : ℝ)) ^ a
          ≤ ((m : ℝ) - a) / (m : ℝ) * (1 + a * (1 / (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hbern h1
        _ = 1 - (a / (m : ℝ)) ^ 2 := by field_simp; ring
        _ ≤ 1 := sub_le_self _ (sq_nonneg _)
    have hpow_eq : ((m + 1 : ℕ) : ℝ) ^ (a + 1) =
        (m : ℝ) ^ (a + 1) * (1 + 1 / (m : ℝ)) ^ a * (((m : ℝ) + 1) / (m : ℝ)) := by
      have h1m : ((m + 1 : ℕ) : ℝ) = (m : ℝ) * (1 + 1 / (m : ℝ)) := by
        push_cast; field_simp
      rw [h1m, Real.mul_rpow hm_pos.le (by positivity), Real.rpow_add (by positivity : (0 : ℝ) < 1 + 1 / m),
        Real.rpow_one]
      have h1m' : (1 + 1 / (m : ℝ)) = ((m : ℝ) + 1) / (m : ℝ) := by field_simp
      rw [h1m']
      ring
    rw [hstep, hpow_eq]
    have h_alg : (m : ℝ) ^ (a + 1) * (1 + 1 / (m : ℝ)) ^ a * (((m : ℝ) + 1) / (m : ℝ)) *
        (|(ascPochhammer ℝ m).eval (-a)| / (m.factorial : ℝ) * (((m : ℝ) - a) / ((m : ℝ) + 1))) =
        ((m : ℝ) ^ (a + 1) * (|(ascPochhammer ℝ m).eval (-a)| / (m.factorial : ℝ))) *
          (((m : ℝ) - a) / (m : ℝ) * (1 + 1 / (m : ℝ)) ^ a) := by
      field_simp
    rw [h_alg]
    calc ((m : ℝ) ^ (a + 1) * (|(ascPochhammer ℝ m).eval (-a)| / (m.factorial : ℝ))) *
          (((m : ℝ) - a) / (m : ℝ) * (1 + 1 / (m : ℝ)) ^ a)
        ≤ a * 1 := mul_le_mul ih hratio (by positivity) ha0.le
      _ = a := mul_one a

private lemma abs_ascPochhammer_half_sub_div_le (c : ℝ) (hc : 0 < c) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m →
      |(ascPochhammer ℝ m).eval (c - 1 / 2)| / |(ascPochhammer ℝ m).eval c| ≤
        C * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let C₀ : ℝ := (c + 1) ^ (1 / 2 : ℝ) * (|c - 1 / 2| / c + 1)
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀_pos, fun m hm => ?_⟩
  suffices h : (c + (m : ℝ)) ^ (1 / 2 : ℝ) *
      (|(ascPochhammer ℝ m).eval (c - 1 / 2)| / |(ascPochhammer ℝ m).eval c|) ≤ C₀ by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hcm_pos : 0 < c + m := by linarith
    have hpow_cm : 0 < (c + m) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hcm_pos _
    have hle : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (c + m) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hm_pos.le (by linarith) (by norm_num)
    rw [Real.rpow_neg hm_pos.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hm_pos _)]
    calc |(ascPochhammer ℝ m).eval (c - 1 / 2)| / |(ascPochhammer ℝ m).eval c| * (m : ℝ) ^ (1 / 2 : ℝ)
        ≤ |(ascPochhammer ℝ m).eval (c - 1 / 2)| / |(ascPochhammer ℝ m).eval c| * (c + m) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (c + m) ^ (1 / 2 : ℝ) * (|(ascPochhammer ℝ m).eval (c - 1 / 2)| / |(ascPochhammer ℝ m).eval c|) :=
          mul_comm _ _
      _ ≤ C₀ := h
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, ascPochhammer_one, Polynomial.eval_X, C₀]
    rw [abs_of_pos hc]
    gcongr
    linarith
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hu : 1 < c + m := by linarith [(Nat.one_le_cast (α := ℝ)).mpr hm]
    have h_cm_pos : 0 < c + m := by linarith
    have h_num_pos : 0 < c - 1 / 2 + m := by linarith [(Nat.one_le_cast (α := ℝ)).mpr hm]
    have h_den_ne : (ascPochhammer ℝ m).eval c ≠ 0 := (ascPochhammer_pos m c hc).ne'
    have hstep : |(ascPochhammer ℝ (m + 1)).eval (c - 1 / 2)| / |(ascPochhammer ℝ (m + 1)).eval c| =
        (|(ascPochhammer ℝ m).eval (c - 1 / 2)| / |(ascPochhammer ℝ m).eval c|) *
          ((c - 1 / 2 + m) / (c + m)) := by
      simp_rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast]
      rw [abs_mul, abs_mul, abs_of_pos h_num_pos, abs_of_pos h_cm_pos]
      field_simp
    have hratio_sq : ((c + m + 1) / (c + m)) * ((c - 1 / 2 + m) / (c + m)) ^ 2 ≤ 1 := by
      have h_cub : 0 < (c + m) ^ 3 := pow_pos h_cm_pos 3
      rw [div_pow, div_mul_div_comm,
        show (c + (m : ℝ)) * (c + (m : ℝ)) ^ 2 = (c + (m : ℝ)) ^ 3 by ring, div_le_one h_cub]
      nlinarith
    have hratio : ((c + m + 1) / (c + m)) ^ (1 / 2 : ℝ) * ((c - 1 / 2 + m) / (c + m)) ≤ 1 := by
      have hsq := Real.sqrt_le_sqrt hratio_sq
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_one, Real.sqrt_eq_rpow] at hsq
      exact hsq
    have hpow_eq : (c + ((m + 1 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) =
        (c + (m : ℝ)) ^ (1 / 2 : ℝ) * ((c + m + 1) / (c + m)) ^ (1 / 2 : ℝ) := by
      push_cast
      rw [← Real.mul_rpow h_cm_pos.le (by positivity)]
      congr 1
      field_simp; ring
    rw [hstep, hpow_eq]
    calc (c + (m : ℝ)) ^ (1 / 2 : ℝ) * ((c + m + 1) / (c + m)) ^ (1 / 2 : ℝ) *
          (|(ascPochhammer ℝ m).eval (c - 1 / 2)| / |(ascPochhammer ℝ m).eval c| *
            ((c - 1 / 2 + m) / (c + m)))
        = ((c + (m : ℝ)) ^ (1 / 2 : ℝ) *
            (|(ascPochhammer ℝ m).eval (c - 1 / 2)| / |(ascPochhammer ℝ m).eval c|)) *
          (((c + m + 1) / (c + m)) ^ (1 / 2 : ℝ) * ((c - 1 / 2 + m) / (c + m))) := by ring
      _ ≤ C₀ * 1 := mul_le_mul ih hratio (by positivity) hC₀_pos.le
      _ = C₀ := mul_one C₀

private lemma abs_hypergeom_inner_coeff_le (a : ℝ) (k : ℕ) (ha0 : 0 < a) (ha1 : a < 1) (hk : 0 < k) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m →
      |ordinaryHypergeometricCoefficient (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) m| ≤
        C * (m : ℝ) ^ (-(a + 3 / 2)) := by
  have hc : 0 < (k : ℝ) - a := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    linarith
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := abs_ascPochhammer_half_sub_div_le ((k : ℝ) - a) hc
  refine ⟨a * C₀, mul_pos ha0 hC₀_pos, fun m hm => ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 := abs_ascPochhammer_neg_div_factorial_le a ha0 ha1 m hm
  have h2 := hC₀ m hm
  have h_eq : |ordinaryHypergeometricCoefficient (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) m| =
      (|(ascPochhammer ℝ m).eval (-a)| / (m.factorial : ℝ)) *
      (|(ascPochhammer ℝ m).eval ((k : ℝ) - a - 1 / 2)| / |(ascPochhammer ℝ m).eval ((k : ℝ) - a)|) := by
    have hfac_abs : |(m.factorial : ℝ)| = (m.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    simp only [ordinaryHypergeometricCoefficient, abs_mul, abs_inv, hfac_abs]
    ring
  rw [h_eq]
  have hpow : (m : ℝ) ^ (-(a + 1)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) = (m : ℝ) ^ (-(a + 3 / 2)) := by
    rw [← Real.rpow_add hm_pos]
    congr 1; ring
  calc (|(ascPochhammer ℝ m).eval (-a)| / (m.factorial : ℝ)) *
        (|(ascPochhammer ℝ m).eval ((k : ℝ) - a - 1 / 2)| / |(ascPochhammer ℝ m).eval ((k : ℝ) - a)|)
      ≤ (a * (m : ℝ) ^ (-(a + 1))) * (C₀ * (m : ℝ) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (a * C₀) * ((m : ℝ) ^ (-(a + 1)) * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
    _ = (a * C₀) * (m : ℝ) ^ (-(a + 3 / 2)) := by rw [hpow]

private lemma ascPochhammer_half_div_factorial_le (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2) / (n.factorial : ℝ) ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  suffices h : (2 * (n : ℝ) + 1) ^ (1 / 2 : ℝ) *
      ((ascPochhammer ℝ n).eval (1 / 2) / (n.factorial : ℝ)) ≤ 1 by
    have hn_pos : 0 < (n : ℝ) + 1 := by positivity
    have h2n_pos : 0 < 2 * (n : ℝ) + 1 := by positivity
    have hle : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ (2 * (n : ℝ) + 1) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hn_pos.le (by linarith) (by norm_num)
    have hnn : 0 ≤ (ascPochhammer ℝ n).eval (1 / 2) / (n.factorial : ℝ) :=
      div_nonneg (ascPochhammer_pos n (1 / 2) (by norm_num)).le (Nat.cast_nonneg _)
    rw [Real.rpow_neg hn_pos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _), mul_comm]
    calc ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((ascPochhammer ℝ n).eval (1 / 2) / (n.factorial : ℝ))
        ≤ (2 * (n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((ascPochhammer ℝ n).eval (1 / 2) / (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hle hnn
      _ ≤ 1 := h
  induction n with
  | zero => simp
  | succ n ih =>
    have h2n_pos : 0 < 2 * (n : ℝ) + 1 := by positivity
    have hstep : (ascPochhammer ℝ (n + 1)).eval (1 / 2) / ((n + 1).factorial : ℝ) =
        ((ascPochhammer ℝ n).eval (1 / 2) / (n.factorial : ℝ)) * (((n : ℝ) + 1 / 2) / ((n : ℝ) + 1)) := by
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, Nat.factorial_succ, Nat.cast_mul]
      push_cast; field_simp; ring
    have hratio_sq : ((2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 1)) * (((n : ℝ) + 1 / 2) / ((n : ℝ) + 1)) ^ 2 ≤ 1 := by
      have hden : 0 < (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 := by positivity
      rw [div_pow, div_mul_div_comm, div_le_one hden]
      nlinarith
    have hratio : ((2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 1)) ^ (1 / 2 : ℝ) *
        (((n : ℝ) + 1 / 2) / ((n : ℝ) + 1)) ≤ 1 := by
      have hsq := Real.sqrt_le_sqrt hratio_sq
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_one, Real.sqrt_eq_rpow] at hsq
      exact hsq
    have hpow_eq : (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ (1 / 2 : ℝ) =
        (2 * (n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 1)) ^ (1 / 2 : ℝ) := by
      push_cast
      rw [← Real.mul_rpow h2n_pos.le (by positivity)]
      congr 1; field_simp; ring
    rw [hstep, hpow_eq]
    calc (2 * (n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 1)) ^ (1 / 2 : ℝ) *
          (((ascPochhammer ℝ n).eval (1 / 2) / (n.factorial : ℝ)) * (((n : ℝ) + 1 / 2) / ((n : ℝ) + 1)))
        = ((2 * (n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((ascPochhammer ℝ n).eval (1 / 2) / (n.factorial : ℝ))) *
          (((2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 1)) ^ (1 / 2 : ℝ) * (((n : ℝ) + 1 / 2) / ((n : ℝ) + 1))) := by ring
      _ ≤ 1 * 1 := mul_le_mul ih hratio (by positivity) zero_le_one
      _ = 1 := mul_one 1

private lemma abs_ascPochhammer_inner_q_div_factorial_le (j : ℕ) :
    ∃ C > 0, ∀ n : ℕ,
      |(ascPochhammer ℝ n).eval ((1 - (j : ℝ)) / 2)| / (n.factorial : ℝ) ≤
        C * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  let q : ℝ := (1 - (j : ℝ)) / 2
  have hge : ∃ C₁ > 0, ∀ n : ℕ, j ≤ n →
      |(ascPochhammer ℝ n).eval q| ≤ C₁ * (ascPochhammer ℝ n).eval (1 / 2) := by
    let C₁ : ℝ := max 1 (|(ascPochhammer ℝ j).eval q| / (ascPochhammer ℝ j).eval (1 / 2))
    refine ⟨C₁, by positivity, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base =>
      have hpos : 0 < (ascPochhammer ℝ j).eval (1 / 2 : ℝ) :=
        ascPochhammer_pos j (1 / 2) (by norm_num)
      calc |(ascPochhammer ℝ j).eval q|
          = (|(ascPochhammer ℝ j).eval q| / (ascPochhammer ℝ j).eval (1 / 2)) *
              (ascPochhammer ℝ j).eval (1 / 2) := by field_simp
        _ ≤ C₁ * (ascPochhammer ℝ j).eval (1 / 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le
    | succ n hn ih =>
      simp_rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast]
      rw [abs_mul]
      have hqn : 0 ≤ q + (n : ℝ) := by
        have : (j : ℝ) ≤ n := Nat.cast_le.mpr hn
        dsimp [q]; linarith
      have hle : |q + (n : ℝ)| ≤ (1 / 2 : ℝ) + (n : ℝ) := by
        rw [abs_of_nonneg hqn]
        dsimp [q]; linarith [Nat.cast_nonneg (α := ℝ) j]
      calc |(ascPochhammer ℝ n).eval q| * |q + (n : ℝ)|
          ≤ (C₁ * (ascPochhammer ℝ n).eval (1 / 2)) * ((1 / 2 : ℝ) + (n : ℝ)) :=
            mul_le_mul ih hle (abs_nonneg _)
              (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
                (ascPochhammer_pos n (1 / 2) (by norm_num)).le)
        _ = C₁ * ((ascPochhammer ℝ n).eval (1 / 2) * ((1 / 2 : ℝ) + (n : ℝ))) := by ring
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hge
  let C₂ : ℝ := ∑ i ∈ Finset.range j,
    (|(ascPochhammer ℝ i).eval q| / (i.factorial : ℝ)) * ((i : ℝ) + 1) ^ (1 / 2 : ℝ)
  refine ⟨C₁ + C₂, by positivity, fun n => ?_⟩
  by_cases hn : j ≤ n
  · calc |(ascPochhammer ℝ n).eval q| / (n.factorial : ℝ)
        ≤ (C₁ * (ascPochhammer ℝ n).eval (1 / 2)) / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_right (hC₁ n hn) (Nat.cast_nonneg _)
      _ = C₁ * ((ascPochhammer ℝ n).eval (1 / 2) / (n.factorial : ℝ)) := by ring
      _ ≤ C₁ * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (ascPochhammer_half_div_factorial_le n) hC₁_pos.le
      _ ≤ (C₁ + C₂) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
          have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg fun i _ => by positivity
          gcongr; linarith
  · have hlt : n ∈ Finset.range j := Finset.mem_range.mpr (Nat.lt_of_not_ge hn)
    have hterm : (|(ascPochhammer ℝ n).eval q| / (n.factorial : ℝ)) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ C₂ := by
      dsimp [C₂]
      exact Finset.single_le_sum
        (f := fun i => (|(ascPochhammer ℝ i).eval q| / (i.factorial : ℝ)) * ((i : ℝ) + 1) ^ (1 / 2 : ℝ))
        (fun i _ => by positivity) hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.rpow_neg hn_pos.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
    calc |(ascPochhammer ℝ n).eval q| / (n.factorial : ℝ) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)
        ≤ C₂ := hterm
      _ ≤ C₁ + C₂ := le_add_of_nonneg_left hC₁_pos.le

set_option maxHeartbeats 800000 in
private lemma summable_inner_kampe_norm (a : ℝ) (k j : ℕ) (ha0 : 0 < a) (ha1 : a < 1) (hk : 0 < k) :
    Summable (fun mn : ℕ × ℕ =>
      |ordinaryHypergeometricCoefficient (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) mn.1| *
        (|(ascPochhammer ℝ mn.2).eval ((1 - (j : ℝ)) / 2)| / (mn.2.factorial : ℝ)) /
        (1 - a + (mn.1 : ℝ) + (mn.2 : ℝ))) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := abs_hypergeom_inner_coeff_le a k ha0 ha1 hk
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := abs_ascPochhammer_inner_q_div_factorial_le j
  let c₀ : ℝ := |ordinaryHypergeometricCoefficient (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) 0|
  let d₀ : ℝ := |(ascPochhammer ℝ 0).eval ((1 - (j : ℝ)) / 2)| / ((0 : ℕ).factorial : ℝ)
  have h_1ma : 0 < 1 - a := sub_pos.mpr ha1
  let B₀ : ℕ → ℝ := fun n => c₀ * C₂ / (1 - a) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))
  let A₀ : ℕ → ℝ := fun m => C₁ * d₀ * (m : ℝ) ^ (-(a + 3 / 2)) +
    (if m = 0 then c₀ * d₀ / (1 - a) else 0)
  let AB : ℕ → ℝ := fun m => C₁ * (m : ℝ) ^ (-(a + 7 / 4))
  let BB : ℕ → ℝ := fun n => C₂ * (n : ℝ) ^ (-(5 / 4 : ℝ))
  have hB₀_sum : Summable B₀ := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
      (Real.summable_nat_rpow (p := -(3 / 2 : ℝ))).mpr (by norm_num)
    have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
      ((summable_nat_add_iff 1).mpr h1).congr fun n => by simp [Nat.cast_add, Nat.cast_one]
    exact hs.mul_left (c₀ * C₂ / (1 - a))
  have hA₀_sum : Summable A₀ := by
    have hs1 : Summable (fun m : ℕ => (m : ℝ) ^ (-(a + 3 / 2))) :=
      (Real.summable_nat_rpow (p := -(a + 3 / 2))).mpr (by linarith)
    have hs2 : Summable (fun m : ℕ => if m = 0 then c₀ * d₀ / (1 - a) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun m hm => by simp at hm; simp [hm]
    exact (hs1.mul_left (C₁ * d₀)).add hs2
  have hAB_sum : Summable AB :=
    ((Real.summable_nat_rpow (p := -(a + 7 / 4))).mpr (by linarith)).mul_left C₁
  have hBB_sum : Summable BB :=
    ((Real.summable_nat_rpow (p := -(5 / 4 : ℝ))).mpr (by norm_num)).mul_left C₂
  have hI0 : Summable (fun m : ℕ => if m = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun m hm => by simp at hm; simp [hm]
  have hP1 : Summable (fun mn : ℕ × ℕ => (if mn.1 = 0 then (1 : ℝ) else 0) * B₀ mn.2) :=
    summable_mul_of_summable_norm (hI0.norm) (hB₀_sum.norm)
  have hP2 : Summable (fun mn : ℕ × ℕ => A₀ mn.1 * (if mn.2 = 0 then (1 : ℝ) else 0)) :=
    summable_mul_of_summable_norm (hA₀_sum.norm) (hI0.norm)
  have hP3 : Summable (fun mn : ℕ × ℕ => AB mn.1 * BB mn.2) :=
    summable_mul_of_summable_norm (hAB_sum.norm) (hBB_sum.norm)
  refine ((hP1.add hP2).add hP3).of_nonneg_of_le (fun mn => by positivity) (fun ⟨m, n⟩ => ?_)
  have hden_pos : 0 < 1 - a + (m : ℝ) + (n : ℝ) := by positivity
  by_cases hm0 : m = 0
  · subst hm0
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h_inv_le : (1 - a + (0 : ℕ) + (n : ℝ))⁻¹ ≤ (1 - a)⁻¹ * ((n : ℝ) + 1)⁻¹ := by
      have hge : (1 - a) * ((n : ℝ) + 1) ≤ 1 - a + (0 : ℕ) + (n : ℝ) := by
        simp; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      rw [← mul_inv]
      exact inv_anti₀ (by positivity) hge
    have hpow : ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1)⁻¹ = ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn1_pos]; congr 1; ring
    have hle1 : c₀ * (|(ascPochhammer ℝ n).eval ((1 - (j : ℝ)) / 2)| / (n.factorial : ℝ)) /
        (1 - a + (0 : ℕ) + (n : ℝ)) ≤ B₀ n := by
      rw [div_eq_mul_inv]
      calc c₀ * (|(ascPochhammer ℝ n).eval ((1 - (j : ℝ)) / 2)| / (n.factorial : ℝ)) *
            (1 - a + (0 : ℕ) + (n : ℝ))⁻¹
          ≤ c₀ * (C₂ * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) * ((1 - a)⁻¹ * ((n : ℝ) + 1)⁻¹) := by
            gcongr; exact hC₂ n
        _ = c₀ * C₂ / (1 - a) * (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1)⁻¹) := by ring
        _ = B₀ n := by rw [hpow]
    have hnonneg2 : 0 ≤ A₀ 0 * (if n = 0 then (1 : ℝ) else 0) :=
      mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg hC₁_pos.le (by positivity))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by split_ifs <;> positivity)) (by split_ifs <;> norm_num)
    have hnonneg3 : 0 ≤ AB 0 * BB n :=
      mul_nonneg (mul_nonneg hC₁_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (mul_nonneg hC₂_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    simpa [c₀] using add_le_add (add_le_add hle1 hnonneg2) hnonneg3
  · by_cases hn0 : n = 0
    · subst hn0
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have h_inv_le : (1 - a + (m : ℝ) + (0 : ℕ))⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right; linarith [(Nat.one_le_cast (α := ℝ)).mpr hm1]
      have hle2 : |ordinaryHypergeometricCoefficient (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) m| *
          d₀ / (1 - a + (m : ℝ) + (0 : ℕ)) ≤ A₀ m := by
        rw [div_eq_mul_inv]
        calc |ordinaryHypergeometricCoefficient (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) m| * d₀ *
              (1 - a + (m : ℝ) + (0 : ℕ))⁻¹
            ≤ (C₁ * (m : ℝ) ^ (-(a + 3 / 2))) * d₀ * 1 := by
              gcongr; exact hC₁ m hm1
          _ = C₁ * d₀ * (m : ℝ) ^ (-(a + 3 / 2)) := by ring
          _ ≤ A₀ m := by simp [A₀, hm0]
      have hnonneg1 : 0 ≤ (if m = 0 then (1 : ℝ) else 0) * B₀ 0 := by positivity
      have hnonneg3 : 0 ≤ AB m * BB 0 :=
        mul_nonneg (mul_nonneg hC₁_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (mul_nonneg hC₂_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      simpa [hm0, d₀] using add_le_add (add_le_add hnonneg1 hle2) hnonneg3
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hmn_pow : (m : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) ≤ (m : ℝ) + (n : ℝ) := by
        have h4 : ((m : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 4 ≤ ((m : ℝ) + (n : ℝ)) ^ 4 := by
          have h_lhs : ((m : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (m : ℝ) * (n : ℝ) ^ 3 := by
            rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le,
              ← Real.rpow_mul hn_pos.le]
            norm_num
          rw [h_lhs]
          have hexp : ((m : ℝ) + n) ^ 4 - (m : ℝ) * (n : ℝ) ^ 3 =
              (m : ℝ) ^ 4 + 4 * (m : ℝ) ^ 3 * n + 6 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 +
                3 * (m : ℝ) * (n : ℝ) ^ 3 + (n : ℝ) ^ 4 := by ring
          have hnn : 0 ≤ (m : ℝ) ^ 4 + 4 * (m : ℝ) ^ 3 * n + 6 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 +
              3 * (m : ℝ) * (n : ℝ) ^ 3 + (n : ℝ) ^ 4 := by positivity
          linarith
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
      have h_inv_le : (1 - a + (m : ℝ) + (n : ℝ))⁻¹ ≤
          (m : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
        have h1 : (m : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) ≤ 1 - a + (m : ℝ) + (n : ℝ) := by
          linarith
        have hpos_lhs : 0 < (m : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by positivity
        rw [Real.rpow_neg hm_pos.le, Real.rpow_neg hn_pos.le, ← mul_inv]
        exact inv_anti₀ hpos_lhs h1
      have hn_le : ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hn_pos.le]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hn_pos.le (by linarith) (by norm_num))
      have hm_pow : (m : ℝ) ^ (-(a + 3 / 2)) * (m : ℝ) ^ (-(1 / 4 : ℝ)) = (m : ℝ) ^ (-(a + 7 / 4)) := by
        rw [← Real.rpow_add hm_pos]; congr 1; ring
      have hn_pow : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(3 / 4 : ℝ)) = (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hle3 : |ordinaryHypergeometricCoefficient (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) m| *
          (|(ascPochhammer ℝ n).eval ((1 - (j : ℝ)) / 2)| / (n.factorial : ℝ)) /
          (1 - a + (m : ℝ) + (n : ℝ)) ≤ AB m * BB n := by
        rw [div_eq_mul_inv]
        calc |ordinaryHypergeometricCoefficient (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) m| *
              (|(ascPochhammer ℝ n).eval ((1 - (j : ℝ)) / 2)| / (n.factorial : ℝ)) *
              (1 - a + (m : ℝ) + (n : ℝ))⁻¹
            ≤ (C₁ * (m : ℝ) ^ (-(a + 3 / 2))) * (C₂ * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
                ((m : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(3 / 4 : ℝ))) := by
              gcongr
              · exact hC₁ m hm1
              · exact (hC₂ n).trans (mul_le_mul_of_nonneg_left hn_le hC₂_pos.le)
          _ = (C₁ * ((m : ℝ) ^ (-(a + 3 / 2)) * (m : ℝ) ^ (-(1 / 4 : ℝ)))) *
              (C₂ * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(3 / 4 : ℝ)))) := by ring
          _ = AB m * BB n := by dsimp [AB, BB]; rw [hm_pow, hn_pow]
      have hnonneg1 : 0 ≤ (if m = 0 then (1 : ℝ) else 0) * B₀ n := by positivity
      have hnonneg2 : 0 ≤ A₀ m * (if n = 0 then (1 : ℝ) else 0) := by positivity
      calc |ordinaryHypergeometricCoefficient (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) m| *
            (|(ascPochhammer ℝ n).eval ((1 - (j : ℝ)) / 2)| / (n.factorial : ℝ)) /
            (1 - a + (m : ℝ) + (n : ℝ))
          ≤ AB m * BB n := hle3
        _ ≤ ((if m = 0 then (1 : ℝ) else 0) * B₀ n + A₀ m * (if n = 0 then (1 : ℝ) else 0)) + AB m * BB n :=
            le_add_of_nonneg_left (add_nonneg hnonneg1 hnonneg2)

/-! ### Part 3: Integral representation of `moment` -/

private lemma ring_choose_eq_ascPochhammer_div (q : ℝ) (n : ℕ) :
    Ring.choose (q + (n : ℝ) - 1) n = (ascPochhammer ℝ n).eval q / (n.factorial : ℝ) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose (q + (n : ℝ) - 1) n
  have h2 : (descPochhammer ℤ n).smeval (q + (n : ℝ) - 1) = (ascPochhammer ℝ n).eval q := by
    rw [Polynomial.descPochhammer_smeval_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_cast,
      Polynomial.ascPochhammer_smeval_eq_eval]
    congr 1; ring
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [h2, nsmul_eq_mul] at h1
  field_simp
  linarith [h1]

private lemma one_sub_rpow_neg_hasSum (q u : ℝ) (hu : |u| < 1) :
    HasSum (fun n : ℕ => ((ascPochhammer ℝ n).eval q / (n.factorial : ℝ)) * u ^ n) ((1 - u) ^ (-q)) := by
  have hball := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero q
  have heball : u ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [Metric.mem_eball, Real.enorm_eq_ofReal_abs u, ENNReal.ofReal_lt_one] using hu
  have hs := hball.hasSum heball
  simp only [zero_add, one_div, ← Real.rpow_neg (by linarith [abs_lt.mp hu] : 0 ≤ 1 - u)] at hs
  refine hs.congr_fun fun n => ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ring_choose_eq_ascPochhammer_div]

private lemma one_sub_rpow_neg_summable_norm (q u : ℝ) (hu : |u| < 1) :
    Summable (fun n : ℕ => ‖((ascPochhammer ℝ n).eval q / (n.factorial : ℝ)) * u ^ n‖) := by
  have hball := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero q
  have hlt : u ∈ Metric.eball (0 : ℝ)
      (FormalMultilinearSeries.ofScalars ℝ fun n => Ring.choose (q + n - 1) n).radius := by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_lt_of_le ?_ hball.r_le
    simpa [Real.enorm_eq_ofReal_abs u, ENNReal.ofReal_lt_one] using hu
  have hs := (FormalMultilinearSeries.ofScalars ℝ fun n => Ring.choose (q + n - 1) n).summable_norm_apply hlt
  refine hs.congr fun n => ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ring_choose_eq_ascPochhammer_div]

private lemma ordinaryHypergeometric_continuousOn_of_summable_norm (a b c r : ℝ) (hr : 0 ≤ r)
    (hs : Summable (fun m : ℕ => |ordinaryHypergeometricCoefficient (-a) b c m| * r ^ m)) :
    ContinuousOn (ordinaryHypergeometric (-a) b c) (Icc 0 r) := by
  simp_rw [ordinaryHypergeometric_eq_tsum, smul_eq_mul]
  refine continuousOn_tsum (fun m => (continuous_const.mul (continuous_pow m)).continuousOn) hs ?_
  intro m u hu
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hu.1]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 m) (abs_nonneg _)

private lemma moment_eq_integral_of_lt_one (a b c q z : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hsum_hyp : Summable (fun m : ℕ => |ordinaryHypergeometricCoefficient (-a) b c m| * z ^ m)) :
    IntervalIntegrable
      (fun u => u ^ (-a) * ordinaryHypergeometric (-a) b c u * (1 - u) ^ (-q)) volume 0 z ∧
      (∫ u in (0 : ℝ)..z, u ^ (-a) * ordinaryHypergeometric (-a) b c u * (1 - u) ^ (-q)) =
        moment a b c q z := by
  have hcont_hyp : ContinuousOn (ordinaryHypergeometric (-a) b c) (Icc 0 z) :=
    ordinaryHypergeometric_continuousOn_of_summable_norm a b c z hz0 hsum_hyp
  have hcont_pow : ContinuousOn (fun u : ℝ => (1 - u) ^ (-q)) (Icc 0 z) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun u hu => ?_
    left; linarith [hu.2]
  have hint : IntervalIntegrable
      (fun u => u ^ (-a) * ordinaryHypergeometric (-a) b c u * (1 - u) ^ (-q)) volume 0 z := by
    have h_rpow : IntervalIntegrable (fun u : ℝ => u ^ (-a)) volume 0 z :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h_prod := h_rpow.mul_continuousOn (by simpa [uIcc_of_le hz0] using hcont_hyp.mul hcont_pow)
    exact h_prod.congr (fun u _ => by simp only [Pi.mul_apply]; ring)
  refine ⟨hint, ?_⟩
  rcases hz0.eq_or_lt with rfl | hz_pos
  · simp [moment, Real.zero_rpow (by linarith : 1 - a ≠ 0)]
  let c_f : ℕ → ℝ := fun m => ordinaryHypergeometricCoefficient (-a) b c m
  let d_f : ℕ → ℝ := fun n => (ascPochhammer ℝ n).eval q / (n.factorial : ℝ)
  have hsum_d_z : Summable (fun n : ℕ => ‖d_f n * z ^ n‖) :=
    one_sub_rpow_neg_summable_norm q z (by rw [abs_of_nonneg hz0]; exact hz1)
  have hsum_c_z : Summable (fun m : ℕ => ‖c_f m * z ^ m‖) := by
    refine hsum_hyp.congr fun m => ?_
    rw [Real.norm_eq_abs, abs_mul (c_f m) (z ^ m), abs_pow, abs_of_nonneg hz0]
  let F : ℕ × ℕ → ℝ → ℝ := fun mn u => u ^ (-a) * (c_f mn.1 * d_f mn.2 * u ^ (mn.1 + mn.2))
  let μ : Measure ℝ := volume.restrict (Ioc 0 z)
  have hF_int : ∀ mn : ℕ × ℕ, Integrable (F mn) μ := by
    intro ⟨m, n⟩
    have hi : IntervalIntegrable (fun u : ℝ => c_f m * d_f n * u ^ (-a + ((m + n : ℕ) : ℝ))) volume 0 z :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith [Nat.cast_nonneg (α := ℝ) (m + n)])).const_mul _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz0] at hi
    refine hi.congr_fun (fun u hu => ?_) measurableSet_Ioc
    simp only [F]
    rw [Real.rpow_add hu.1, Real.rpow_natCast]
    ring
  have hF_norm_int : ∀ mn : ℕ × ℕ,
      ∫ u in Ioc 0 z, ‖F mn u‖ =
        |c_f mn.1| * |d_f mn.2| * (z ^ (1 - a + (mn.1 : ℝ) + (mn.2 : ℝ)) / (1 - a + (mn.1 : ℝ) + (mn.2 : ℝ))) := by
    intro ⟨m, n⟩
    have h_eq : ∀ u ∈ Ioc 0 z,
        ‖F (m, n) u‖ = (|c_f m| * |d_f n|) * u ^ (-a + ((m + n : ℕ) : ℝ)) := by
      intro u hu
      simp only [F, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.rpow_pos_of_pos hu.1 _),
        abs_of_pos hu.1]
      rw [Real.rpow_add hu.1, Real.rpow_natCast]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc h_eq, MeasureTheory.integral_const_mul,
      ← intervalIntegral.integral_of_le hz0, integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) (m + n)]))]
    rw [Real.zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (m + n)]), sub_zero]
    congr 2 <;> push_cast <;> ring
  have hF_norm_sum : Summable (fun mn : ℕ × ℕ => ∫ u in Ioc 0 z, ‖F mn u‖) := by
    simp_rw [hF_norm_int]
    have h_prod : Summable (fun mn : ℕ × ℕ => (z ^ (1 - a) / (1 - a)) * (‖c_f mn.1 * z ^ mn.1‖ * ‖d_f mn.2 * z ^ mn.2‖)) :=
      (summable_mul_of_summable_norm hsum_c_z.norm hsum_d_z.norm).mul_left _
    refine h_prod.of_nonneg_of_le (fun mn => by positivity) (fun ⟨m, n⟩ => ?_)
    have hpow_eq : z ^ (1 - a + (m : ℝ) + (n : ℝ)) = z ^ (1 - a) * z ^ m * z ^ n := by
      rw [add_assoc, Real.rpow_add hz_pos, Real.rpow_add hz_pos, Real.rpow_natCast, Real.rpow_natCast]
      ring
    have hden_le : (1 - a + (m : ℝ) + (n : ℝ))⁻¹ ≤ (1 - a)⁻¹ := by
      gcongr; linarith
    have h1 : ‖c_f m * z ^ m‖ = |c_f m| * z ^ m := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hz0]
    have h2 : ‖d_f n * z ^ n‖ = |d_f n| * z ^ n := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hz0]
    rw [h1, h2, hpow_eq, div_eq_mul_inv]
    calc |c_f m| * |d_f n| * (z ^ (1 - a) * z ^ m * z ^ n * (1 - a + (m : ℝ) + (n : ℝ))⁻¹)
        ≤ |c_f m| * |d_f n| * (z ^ (1 - a) * z ^ m * z ^ n * (1 - a)⁻¹) := by gcongr
      _ = z ^ (1 - a) / (1 - a) * (|c_f m| * z ^ m * (|d_f n| * z ^ n)) := by ring
  have hF_sum_ae : ∀ u ∈ Ioc 0 z,
      (∑' mn : ℕ × ℕ, F mn u) = u ^ (-a) * ordinaryHypergeometric (-a) b c u * (1 - u) ^ (-q) := by
    intro u hu
    have hu_abs : |u| < 1 := by rw [abs_of_pos hu.1]; exact hu.2.trans_lt hz1
    have hsc : Summable (fun m : ℕ => ‖c_f m * u ^ m‖) := by
      refine hsum_c_z.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hu.1, abs_of_nonneg hz0]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1.le hu.2 m) (abs_nonneg _)
    have hsd : Summable (fun n : ℕ => ‖d_f n * u ^ n‖) := one_sub_rpow_neg_summable_norm q u hu_abs
    have h_hyp_u : ordinaryHypergeometric (-a) b c u = ∑' m : ℕ, c_f m * u ^ m := by
      simp [ordinaryHypergeometric_eq_tsum, smul_eq_mul, c_f]
    have h_pow_u : (1 - u) ^ (-q) = ∑' n : ℕ, d_f n * u ^ n :=
      (one_sub_rpow_neg_hasSum q u hu_abs).tsum_eq.symm
    rw [h_hyp_u, h_pow_u, mul_assoc, tsum_mul_tsum_of_summable_norm hsc hsd, ← tsum_mul_left]
    congr 1; ext ⟨m, n⟩
    simp only [F, pow_add]
    ring
  have h_int_eq := integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  rw [intervalIntegral.integral_of_le hz0, ← setIntegral_congr_fun measurableSet_Ioc hF_sum_ae, ← h_int_eq]
  have hF_eval : ∀ mn : ℕ × ℕ,
      (∫ u in Ioc 0 z, F mn u) =
        (z ^ (1 - a) / (1 - a)) * ((1 - a) / (1 - a + (mn.1 : ℝ) + (mn.2 : ℝ)) *
          c_f mn.1 * d_f mn.2 * z ^ mn.1 * z ^ mn.2) := by
    intro ⟨m, n⟩
    have h_eq : ∀ u ∈ Ioc 0 z, F (m, n) u = (c_f m * d_f n) * u ^ (-a + ((m + n : ℕ) : ℝ)) := by
      intro u hu
      simp only [F]
      rw [Real.rpow_add hu.1, Real.rpow_natCast]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc h_eq, MeasureTheory.integral_const_mul,
      ← intervalIntegral.integral_of_le hz0, integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) (m + n)]))]
    rw [Real.zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (m + n)]), sub_zero]
    have hpow_eq : z ^ (1 - a + ((m + n : ℕ) : ℝ)) = z ^ (1 - a) * z ^ m * z ^ n := by
      push_cast
      rw [Real.rpow_add hz_pos, Real.rpow_add hz_pos, Real.rpow_natCast, Real.rpow_natCast]
      ring
    rw [show -a + ((m + n : ℕ) : ℝ) + 1 = 1 - a + ((m + n : ℕ) : ℝ) by ring, hpow_eq]
    have h_1ma : 1 - a ≠ 0 := by linarith
    have h_den : 1 - a + ((m + n : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    all_goals ring
  have hF_eval' : ∀ mn : ℕ × ℕ,
      (∫ u, F mn u ∂μ) =
        (z ^ (1 - a) / (1 - a)) * ((1 - a) / (1 - a + (mn.1 : ℝ) + (mn.2 : ℝ)) *
          c_f mn.1 * d_f mn.2 * z ^ mn.1 * z ^ mn.2) := hF_eval
  simp_rw [hF_eval']
  rw [tsum_mul_left]
  rfl

private lemma inner_hypergeom_summable_one (a : ℝ) (k : ℕ) (ha0 : 0 < a) (ha1 : a < 1) (hk : 0 < k) :
    Summable (fun m : ℕ => |ordinaryHypergeometricCoefficient (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) m|) := by
  obtain ⟨C, hC_pos, hC⟩ := abs_hypergeom_inner_coeff_le a k ha0 ha1 hk
  have hs : Summable (fun m : ℕ => if m = 0 then (0 : ℝ) else C * (m : ℝ) ^ (-(a + 3 / 2))) := by
    have h1 := (Real.summable_nat_rpow (p := -(a + 3 / 2))).mpr (by linarith)
    refine (summable_nat_add_iff 1).mp ?_
    simpa [Nat.succ_ne_zero] using ((summable_nat_add_iff 1).mpr h1).mul_left C
  have hs0 : Summable (fun m : ℕ => if m = 0 then
      |ordinaryHypergeometricCoefficient (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) 0| else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun m hm => by simp at hm; simp [hm]
  refine (hs.add hs0).of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_)
  by_cases hm0 : m = 0
  · subst hm0; simp
  · simp only [hm0, ↓reduceIte, add_zero]
    exact hC m (Nat.one_le_iff_ne_zero.mpr hm0)

private lemma inner_moment_eq_integral (a : ℝ) (k j : ℕ) (ha0 : 0 < a) (ha1 : a < 1) (hk : 0 < k)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    IntervalIntegrable
      (fun u => u ^ (-a) * ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) u *
        (1 - u) ^ (-((1 - (j : ℝ)) / 2))) volume 0 z ∧
      (∫ u in (0 : ℝ)..z, u ^ (-a) * ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) u *
        (1 - u) ^ (-((1 - (j : ℝ)) / 2))) =
        moment a ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) ((1 - (j : ℝ)) / 2) z := by
  have hs1 := inner_hypergeom_summable_one a k ha0 ha1 hk
  have hcont_hyp : ContinuousOn (ordinaryHypergeometric (𝔸 := ℝ) (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a))
      (Icc (0 : ℝ) 1) := by
    simpa using ordinaryHypergeometric_continuousOn_of_summable_norm a ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) 1 zero_le_one
      (by simpa using hs1)
  have hint1 : IntervalIntegrable
      (fun u => u ^ (-a) * ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) u *
        (1 - u) ^ (-((1 - (j : ℝ)) / 2))) volume 0 1 := by
    have hleft : IntervalIntegrable
        (fun u => u ^ (-a) * ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) u *
          (1 - u) ^ (-((1 - (j : ℝ)) / 2))) volume 0 (1 / 2) := by
      have hrpow : IntervalIntegrable (fun u : ℝ => u ^ (-a)) volume 0 (1 / 2) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hcont : ContinuousOn
          (fun u : ℝ => ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) u *
            (1 - u) ^ (-((1 - (j : ℝ)) / 2))) [[(0 : ℝ), 1 / 2]] := by
        rw [uIcc_of_le (by norm_num)]
        refine (ContinuousOn.mono hcont_hyp (Icc_subset_Icc_right (by norm_num))).mul ?_
        refine ContinuousOn.rpow_const (by fun_prop) fun u hu => ?_
        left; linarith [hu.2]
      exact (hrpow.mul_continuousOn hcont).congr (fun u _ => by ring)
    have hright : IntervalIntegrable
        (fun u => u ^ (-a) * ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) u *
          (1 - u) ^ (-((1 - (j : ℝ)) / 2))) volume (1 / 2) 1 := by
      have h_q : -1 < -((1 - (j : ℝ)) / 2) := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hrpow0 : IntervalIntegrable (fun u : ℝ => u ^ (-((1 - (j : ℝ)) / 2))) volume 0 (1 / 2) :=
        intervalIntegral.intervalIntegrable_rpow' h_q
      have hrpow : IntervalIntegrable (fun u : ℝ => (1 - u) ^ (-((1 - (j : ℝ)) / 2))) volume (1 / 2) 1 := by
        have hrpow' := (hrpow0.comp_sub_left 1).symm
        rw [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hrpow'
        exact hrpow'
      have hcont : ContinuousOn
          (fun u : ℝ => u ^ (-a) * ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) u)
          [[(1 / 2 : ℝ), 1]] := by
        rw [uIcc_of_le (by norm_num)]
        refine (ContinuousOn.rpow_const (by fun_prop) fun u hu => Or.inl (by linarith [hu.1])).mul ?_
        exact ContinuousOn.mono hcont_hyp (Icc_subset_Icc_left (by norm_num))
      exact (hrpow.continuousOn_mul hcont).congr (fun u _ => by ring)
    exact hleft.trans hright
  have hint_z : IntervalIntegrable
      (fun u => u ^ (-a) * ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) u *
        (1 - u) ^ (-((1 - (j : ℝ)) / 2))) volume 0 z :=
    hint1.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le zero_le_one]; exact ⟨hz0, hz1⟩))
  refine ⟨hint_z, ?_⟩
  rcases hz1.lt_or_eq with hz_lt | rfl
  · have hs_z : Summable (fun m : ℕ =>
        |ordinaryHypergeometricCoefficient (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) m| * z ^ m) := by
      refine hs1.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hz0 hz_lt.le)
    exact (moment_eq_integral_of_lt_one a ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) ((1 - (j : ℝ)) / 2)
      z ha0 ha1 hz0 hz_lt hs_z).2
  · have hcont_int : ContinuousOn
        (fun w => ∫ u in (0 : ℝ)..w, u ^ (-a) * ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) u *
          (1 - u) ^ (-((1 - (j : ℝ)) / 2))) (Icc 0 1) := by
      simpa [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval' hint1 left_mem_uIcc
    have hcont_mom : ContinuousOn
        (fun w => moment a ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) ((1 - (j : ℝ)) / 2) w) (Icc 0 1) := by
      have h_eq : ∀ w ∈ Icc (0 : ℝ) 1,
          moment a ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) ((1 - (j : ℝ)) / 2) w =
            ∑' mn : ℕ × ℕ,
              ordinaryHypergeometricCoefficient (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) mn.1 *
                ((ascPochhammer ℝ mn.2).eval ((1 - (j : ℝ)) / 2) / (mn.2.factorial : ℝ)) /
                (1 - a + (mn.1 : ℝ) + (mn.2 : ℝ)) * w ^ (1 - a + (mn.1 : ℝ) + (mn.2 : ℝ)) := by
        intro w hw
        simp only [moment, kampe, div_eq_mul_inv]
        rw [← tsum_mul_left]
        congr 1; ext ⟨m, n⟩
        have h1ma : 1 - a ≠ 0 := by linarith
        have hw_rpow : w ^ (1 - a) * w ^ m * w ^ n = w ^ (1 - a + (m : ℝ) + (n : ℝ)) := by
          rcases hw.1.eq_or_lt with rfl | hw_pos
          · have h1 : 1 - a ≠ 0 := by linarith
            have h2 : 1 - a + (m : ℝ) + (n : ℝ) ≠ 0 := by positivity
            simp [Real.zero_rpow h1, Real.zero_rpow h2]
          · rw [add_assoc, Real.rpow_add hw_pos, Real.rpow_add hw_pos, Real.rpow_natCast, Real.rpow_natCast]
            ring
        have hden : 1 - a + (m : ℝ) + (n : ℝ) ≠ 0 := by positivity
        rw [← hw_rpow]
        field_simp
        all_goals ring
      refine ContinuousOn.congr ?_ h_eq
      refine continuousOn_tsum (fun mn => ?_) (summable_inner_kampe_norm a k j ha0 ha1 hk) ?_
      · refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun w hw => ?_)
        right; positivity
      · intro ⟨m, n⟩ w hw
        dsimp only
        have hden_pos : 0 < 1 - a + (m : ℝ) + (n : ℝ) := by positivity
        have hfac_abs : |(n.factorial : ℝ)| = (n.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg hw.1 _),
          abs_of_pos hden_pos, abs_div, hfac_abs]
        have hpow_le : w ^ (1 - a + (m : ℝ) + (n : ℝ)) ≤ 1 :=
          Real.rpow_le_one hw.1 hw.2 (by positivity)
        calc |ordinaryHypergeometricCoefficient (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) m| *
              (|(ascPochhammer ℝ n).eval ((1 - (j : ℝ)) / 2)| / (n.factorial : ℝ)) /
              (1 - a + (m : ℝ) + (n : ℝ)) * w ^ (1 - a + (m : ℝ) + (n : ℝ))
            ≤ |ordinaryHypergeometricCoefficient (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) m| *
                (|(ascPochhammer ℝ n).eval ((1 - (j : ℝ)) / 2)| / (n.factorial : ℝ)) /
                (1 - a + (m : ℝ) + (n : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = _ := mul_one _
    have htend_int : Tendsto
        (fun w => ∫ u in (0 : ℝ)..w, u ^ (-a) * ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) u *
          (1 - u) ^ (-((1 - (j : ℝ)) / 2))) (𝓝[<] 1)
        (𝓝 (∫ u in (0 : ℝ)..1, u ^ (-a) * ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) u *
          (1 - u) ^ (-((1 - (j : ℝ)) / 2)))) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (0 : ℝ) < 1)]
      exact (hcont_int 1 (by norm_num)).mono_left (nhdsWithin_mono 1 Ioo_subset_Icc_self)
    have htend_mom : Tendsto
        (fun w => moment a ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) ((1 - (j : ℝ)) / 2) w) (𝓝[<] 1)
        (𝓝 (moment a ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) ((1 - (j : ℝ)) / 2) 1)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (0 : ℝ) < 1)]
      exact (hcont_mom 1 (by norm_num)).mono_left (nhdsWithin_mono 1 Ioo_subset_Icc_self)
    have hev : ∀ᶠ w in 𝓝[<] (1 : ℝ),
        (∫ u in (0 : ℝ)..w, u ^ (-a) * ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) u *
          (1 - u) ^ (-((1 - (j : ℝ)) / 2))) =
          moment a ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) ((1 - (j : ℝ)) / 2) w := by
      have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
      filter_upwards [hmem] with w hw
      have hs_w : Summable (fun m : ℕ =>
          |ordinaryHypergeometricCoefficient (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) m| * w ^ m) := by
        refine hs1.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (pow_nonneg hw.1.le _)) (fun m => ?_)
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hw.1.le hw.2.le)
      exact (moment_eq_integral_of_lt_one a ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) ((1 - (j : ℝ)) / 2)
        w ha0 ha1 hw.1.le hw.2 hs_w).2
    exact tendsto_nhds_unique (htend_int.congr' hev) htend_mom

private lemma outer_moment_eq_integral (a : ℝ) (k j : ℕ) (ha0 : 0 < a) (ha1 : a < 1) (hk : 0 < k)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IntervalIntegrable
      (fun u => u ^ (-a) * ordinaryHypergeometric (-a) (1 / 2) ((k : ℝ) - a) u *
        (1 - u) ^ (-(((j : ℝ) + 3) / 2))) volume 0 r ∧
      (∫ u in (0 : ℝ)..r, u ^ (-a) * ordinaryHypergeometric (-a) (1 / 2) ((k : ℝ) - a) u *
        (1 - u) ^ (-(((j : ℝ) + 3) / 2))) =
        moment a (1 / 2) ((k : ℝ) - a) (((j : ℝ) + 3) / 2) r := by
  have hrad : (ordinaryHypergeometricSeries ℝ (-a) (1 / 2 : ℝ) ((k : ℝ) - a)).radius = 1 := by
    refine ordinaryHypergeometricSeries_radius_eq_one ℝ (-a) (1 / 2 : ℝ) ((k : ℝ) - a) fun n => ?_
    refine ⟨?_, ?_, ?_⟩
    · intro h
      rcases n with _ | n
      · simp at h; linarith
      · push_cast at h; linarith
    · intro h; linarith [Nat.cast_nonneg (α := ℝ) n]
    · intro h
      have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlt : r ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ (-a) (1 / 2 : ℝ) ((k : ℝ) - a)).radius := by
    rw [hrad]
    simpa [Metric.mem_eball, Real.enorm_eq_ofReal_abs r, abs_of_nonneg hr0, ENNReal.ofReal_lt_one] using hr1
  have hs_r : Summable (fun m : ℕ =>
      |ordinaryHypergeometricCoefficient (-a) (1 / 2 : ℝ) ((k : ℝ) - a) m| * r ^ m) := by
    have hs := (ordinaryHypergeometricSeries ℝ (-a) (1 / 2 : ℝ) ((k : ℝ) - a)).summable_norm_apply hlt
    refine hs.congr fun m => ?_
    rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg hr0]
  exact moment_eq_integral_of_lt_one a (1 / 2) ((k : ℝ) - a) (((j : ℝ) + 3) / 2) r ha0 ha1 hr0 hr1 hs_r

/-! ### Part 4: Algebraic & substitution lemmas for each branch -/

private noncomputable def innerFn (a : ℝ) (k j : ℕ) (u : ℝ) : ℝ :=
  u ^ (-a) * ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) u *
    (1 - u) ^ (-((1 - (j : ℝ)) / 2))

private noncomputable def outerFn (a : ℝ) (k j : ℕ) (u : ℝ) : ℝ :=
  u ^ (-a) * ordinaryHypergeometric (-a) (1 / 2) ((k : ℝ) - a) u *
    (1 - u) ^ (-(((j : ℝ) + 3) / 2))

private lemma real_integrand_eq_inner_left (a x : ℝ) (N k : ℕ) (hx : 0 < x)
    {t : ℝ} (ht0 : 0 < t) (ht1 : 1 - x * t > 0) (ht2 : 1 - 2 * x * t > 0) :
    t ^ (-a) * (1 - t) ^ N *
      gauss (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) (4 * x * t * (1 - x * t)) * (1 - x * t) ^ (-a) =
      ((4 * x) ^ a / (4 * x * (2 * x) ^ N)) *
        ∑ j ∈ Finset.range (N + 1), ((N.choose j : ℝ) * (2 * x - 1) ^ (N - j)) *
          (innerFn a k j (4 * x * t * (1 - x * t)) * (4 * x * (1 - 2 * x * t))) := by
  let z : ℝ := 4 * x * t * (1 - x * t)
  have hz_pos : 0 < z := by positivity
  have h1z_eq : 1 - z = (1 - 2 * x * t) ^ 2 := by dsimp [z]; ring
  have h1z_pos : 0 < 1 - z := by rw [h1z_eq]; positivity
  have hgauss : gauss (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) z =
      ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) z := by
    simp [gauss, not_lt.mpr hz_pos.le]
  have hsqrt : Real.sqrt (1 - z) = 1 - 2 * x * t := by
    rw [h1z_eq, Real.sqrt_sq ht2.le]
  have h1mt : 1 - t = (Real.sqrt (1 - z) + (2 * x - 1)) / (2 * x) := by
    rw [hsqrt]; field_simp; ring
  have h_pow_N : (1 - t) ^ N = (2 * x) ^ (-((N : ℕ) : ℝ)) *
      ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (2 * x - 1) ^ (N - j) * (Real.sqrt (1 - z)) ^ j := by
    rw [h1mt, div_pow, add_pow, div_eq_mul_inv, mul_comm _ (((2 * x) ^ N)⁻¹)]
    congr 1
    · rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    · apply Finset.sum_congr rfl fun j _ => ?_
      ring
  have h_rpow_t : t ^ (-a) * (1 - x * t) ^ (-a) = (4 * x) ^ a * z ^ (-a) := by
    have hz_mul : z = (4 * x) * (t * (1 - x * t)) := by dsimp [z]; ring
    rw [← Real.mul_rpow ht0.le ht1.le, hz_mul, Real.mul_rpow (by positivity) (mul_pos ht0 ht1).le,
      Real.rpow_neg (by positivity : 0 ≤ 4 * x)]
    have h4x_ne : (4 * x) ^ a ≠ 0 := (Real.rpow_pos_of_pos (by positivity) a).ne'
    field_simp
  have h_sqrt_pow (j : ℕ) :
      (Real.sqrt (1 - z)) ^ j * (1 - 2 * x * t) =
        (1 - z) ^ (-((1 - (j : ℝ)) / 2)) * (1 - 2 * x * t) ^ 2 := by
    rw [← h1z_eq, ← hsqrt, Real.sqrt_eq_rpow]
    have hpow1 : ((1 - z) ^ (1 / 2 : ℝ)) ^ j = (1 - z) ^ ((j : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1z_pos.le]; congr 1; ring
    rw [hpow1, ← Real.rpow_add h1z_pos]
    conv_rhs => arg 2; rw [← Real.rpow_one (1 - z)]
    rw [← Real.rpow_add h1z_pos]
    congr 1; ring
  have h2x_pow : ((2 * x) ^ N : ℝ)⁻¹ = (2 * x) ^ (-((N : ℕ) : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [hgauss]
  have h1z_ne : 1 - 2 * x * t ≠ 0 := ht2.ne'
  calc t ^ (-a) * (1 - t) ^ N * ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) z *
        (1 - x * t) ^ (-a)
      = (t ^ (-a) * (1 - x * t) ^ (-a)) * (1 - t) ^ N *
          ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) z := by ring
    _ = ((4 * x) ^ a * z ^ (-a)) *
          ((2 * x) ^ (-((N : ℕ) : ℝ)) *
            ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (2 * x - 1) ^ (N - j) * (Real.sqrt (1 - z)) ^ j) *
          ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) z := by rw [h_rpow_t, h_pow_N]
    _ = ((4 * x) ^ a / (4 * x * (2 * x) ^ N)) *
          ∑ j ∈ Finset.range (N + 1), ((N.choose j : ℝ) * (2 * x - 1) ^ (N - j)) *
            ((z ^ (-a) * ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) z *
              ((Real.sqrt (1 - z)) ^ j * (1 - 2 * x * t))) * (4 * x) / (1 - 2 * x * t)) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        have h4x_ne : 4 * x ≠ 0 := by positivity
        have h2xN_ne : (2 * x) ^ N ≠ 0 := pow_ne_zero N (by positivity)
        rw [← h2x_pow]
        generalize 1 - 2 * x * t = d at h1z_ne ⊢
        field_simp
        all_goals ring
    _ = ((4 * x) ^ a / (4 * x * (2 * x) ^ N)) *
          ∑ j ∈ Finset.range (N + 1), ((N.choose j : ℝ) * (2 * x - 1) ^ (N - j)) *
            (innerFn a k j z * (4 * x * (1 - 2 * x * t))) := by
        congr 1; apply Finset.sum_congr rfl; intro j _
        rw [h_sqrt_pow j]
        dsimp [innerFn, z]
        field_simp
        all_goals ring

private lemma real_integrand_eq_inner_right (a x : ℝ) (N k : ℕ) (hx : 0 < x)
    {t : ℝ} (ht0 : 0 < t) (ht1 : 1 - x * t > 0) (ht2 : 2 * x * t - 1 > 0) :
    t ^ (-a) * (1 - t) ^ N *
      gauss (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) (4 * x * t * (1 - x * t)) * (1 - x * t) ^ (-a) =
      -((4 * x) ^ a / (4 * x * (2 * x) ^ N)) *
        ∑ j ∈ Finset.range (N + 1), ((N.choose j : ℝ) * (2 * x - 1) ^ (N - j) * (-1 : ℝ) ^ j) *
          (innerFn a k j (4 * x * t * (1 - x * t)) * (4 * x * (1 - 2 * x * t))) := by
  let z : ℝ := 4 * x * t * (1 - x * t)
  have hz_pos : 0 < z := by positivity
  have h1z_eq : 1 - z = (2 * x * t - 1) ^ 2 := by dsimp [z]; ring
  have h1z_pos : 0 < 1 - z := by rw [h1z_eq]; positivity
  have hgauss : gauss (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) z =
      ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) z := by
    simp [gauss, not_lt.mpr hz_pos.le]
  have hsqrt : Real.sqrt (1 - z) = 2 * x * t - 1 := by
    rw [h1z_eq, Real.sqrt_sq ht2.le]
  have h1mt : 1 - t = ((-Real.sqrt (1 - z)) + (2 * x - 1)) / (2 * x) := by
    rw [hsqrt]; field_simp; ring
  have h_pow_N : (1 - t) ^ N = ((2 * x) ^ N : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (N + 1),
        (N.choose j : ℝ) * (2 * x - 1) ^ (N - j) * (-1 : ℝ) ^ j * (Real.sqrt (1 - z)) ^ j := by
    rw [h1mt, div_pow, add_pow, div_eq_mul_inv, mul_comm _ (((2 * x) ^ N)⁻¹)]
    congr 1
    apply Finset.sum_congr rfl fun j _ => ?_
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  have h_rpow_t : t ^ (-a) * (1 - x * t) ^ (-a) = (4 * x) ^ a * z ^ (-a) := by
    have hz_mul : z = (4 * x) * (t * (1 - x * t)) := by dsimp [z]; ring
    rw [← Real.mul_rpow ht0.le ht1.le, hz_mul, Real.mul_rpow (by positivity) (mul_pos ht0 ht1).le,
      Real.rpow_neg (by positivity : 0 ≤ 4 * x)]
    have h4x_ne : (4 * x) ^ a ≠ 0 := (Real.rpow_pos_of_pos (by positivity) a).ne'
    field_simp
  have h_sqrt_pow (j : ℕ) :
      (Real.sqrt (1 - z)) ^ j * (2 * x * t - 1) =
        (1 - z) ^ (-((1 - (j : ℝ)) / 2)) * (2 * x * t - 1) ^ 2 := by
    rw [← h1z_eq, ← hsqrt, Real.sqrt_eq_rpow]
    have hpow1 : ((1 - z) ^ (1 / 2 : ℝ)) ^ j = (1 - z) ^ ((j : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1z_pos.le]; congr 1; ring
    rw [hpow1, ← Real.rpow_add h1z_pos]
    conv_rhs => arg 2; rw [← Real.rpow_one (1 - z)]
    rw [← Real.rpow_add h1z_pos]
    congr 1; ring
  have h1z_ne : 2 * x * t - 1 ≠ 0 := ht2.ne'
  rw [hgauss]
  calc t ^ (-a) * (1 - t) ^ N * ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) z *
        (1 - x * t) ^ (-a)
      = (t ^ (-a) * (1 - x * t) ^ (-a)) * (1 - t) ^ N *
          ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) z := by ring
    _ = ((4 * x) ^ a * z ^ (-a)) *
          (((2 * x) ^ N : ℝ)⁻¹ *
            ∑ j ∈ Finset.range (N + 1),
              (N.choose j : ℝ) * (2 * x - 1) ^ (N - j) * (-1 : ℝ) ^ j * (Real.sqrt (1 - z)) ^ j) *
          ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) z := by rw [h_rpow_t, h_pow_N]
    _ = -((4 * x) ^ a / (4 * x * (2 * x) ^ N)) *
          ∑ j ∈ Finset.range (N + 1), ((N.choose j : ℝ) * (2 * x - 1) ^ (N - j) * (-1 : ℝ) ^ j) *
            ((z ^ (-a) * ordinaryHypergeometric (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) z *
              ((Real.sqrt (1 - z)) ^ j * (2 * x * t - 1))) * (4 * x * (1 - 2 * x * t)) / ((2 * x * t - 1) ^ 2)) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        have h4x_ne : 4 * x ≠ 0 := by positivity
        have h2xN_ne : (2 * x) ^ N ≠ 0 := pow_ne_zero N (by positivity)
        have h12_eq : 1 - 2 * x * t = -(2 * x * t - 1) := by ring
        rw [h12_eq]
        generalize 2 * x * t - 1 = d at h1z_ne ⊢
        field_simp
        all_goals ring
    _ = -((4 * x) ^ a / (4 * x * (2 * x) ^ N)) *
          ∑ j ∈ Finset.range (N + 1), ((N.choose j : ℝ) * (2 * x - 1) ^ (N - j) * (-1 : ℝ) ^ j) *
            (innerFn a k j z * (4 * x * (1 - 2 * x * t))) := by
        congr 1; apply Finset.sum_congr rfl; intro j _
        rw [h_sqrt_pow j]
        dsimp [innerFn, z]
        field_simp
        all_goals ring

private lemma real_integrand_eq_outer (a x : ℝ) (N k : ℕ) (hx_ne : x ≠ 0)
    {t : ℝ} (ht0 : 0 < t) (hxt_neg : x * t * (1 - x * t) < 0) (hs : 0 < (1 - 2 * x * t) * (-x) ∨ (1 - 2 * x * t) * (-x) < 0) :
    t ^ (-a) * (1 - t) ^ N *
      gauss (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) (4 * x * t * (1 - x * t)) * |1 - x * t| ^ (-a) =
      ((4 * |x|) ^ a / (4 * |x| * (2 * |x|) ^ N)) *
        ∑ j ∈ Finset.range (N + 1),
          ((N.choose j : ℝ) * (if x < 0 then 1 - 2 * x else 2 * x - 1) ^ (N - j) * (-1 : ℝ) ^ j) *
            (outerFn a k j (1 - (1 - 2 * x * t) ^ (-2 : ℤ)) * (-4 * x * (1 - 2 * x * t) ^ (-3 : ℤ))) := by
  let s : ℝ := |1 - 2 * x * t|
  let r : ℝ := 1 - (1 - 2 * x * t) ^ (-2 : ℤ)
  let z : ℝ := 4 * x * t * (1 - x * t)
  have hz_neg : z < 0 := by dsimp [z]; linarith
  have h1z_eq : 1 - z = (1 - 2 * x * t) ^ 2 := by dsimp [z]; ring
  have h_abs12 : 1 < s := by
    have hsq : 1 < (1 - 2 * x * t) ^ 2 := by rw [← h1z_eq]; linarith
    have hs_pos : 0 ≤ s := abs_nonneg _
    nlinarith [sq_abs (1 - 2 * x * t)]
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = (1 - 2 * x * t) ^ 2 := sq_abs _
  have h1r_eq : 1 - r = s ^ (-2 : ℤ) := by
    dsimp [r]
    rw [sub_sub_cancel, zpow_neg, zpow_neg, zpow_two, zpow_two, ← sq, ← sq, hs_sq]
  have hr_pos : 0 < r := by
    dsimp [r]
    rw [sub_pos, zpow_neg, zpow_two, ← sq, ← hs_sq, inv_lt_one_iff₀]
    right
    nlinarith
  have h1r_pos : 0 < 1 - r := by rw [h1r_eq]; positivity
  have hzr_eq : z / (z - 1) = r := by
    have hzm1 : z - 1 = -(1 - 2 * x * t) ^ 2 := by rw [← neg_sub, h1z_eq]
    have h12_ne : 1 - 2 * x * t ≠ 0 := abs_pos.mp hs_pos
    have hsq_ne : (1 - 2 * x * t) ^ 2 ≠ 0 := pow_ne_zero 2 h12_ne
    rw [hzm1]
    dsimp [r, z]
    rw [show 4 * x * t * (1 - x * t) = 1 - (1 - 2 * x * t) ^ 2 by ring, zpow_neg, zpow_two, ← sq]
    generalize (1 - 2 * x * t) ^ 2 = q at hsq_ne ⊢
    field_simp
    ring
  have hgauss : gauss (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) z =
      (1 - z) ^ a * ordinaryHypergeometric (-a) (1 / 2) ((k : ℝ) - a) r := by
    simp only [gauss, hz_neg, ↓reduceIte, neg_neg, hzr_eq]
    congr 2; ring
  have h_rpow_1z : (1 - z) ^ a = (1 - r) ^ (-a) := by
    rw [h1z_eq, ← hs_sq, h1r_eq, zpow_neg, zpow_two, ← sq, Real.inv_rpow (sq_nonneg s),
      Real.rpow_neg (sq_nonneg s), inv_inv]
  have h_rpow_t : t ^ (-a) * |1 - x * t| ^ (-a) * (1 - z) ^ a = (4 * |x|) ^ a * r ^ (-a) := by
    have h_abs_eq : t * |1 - x * t| = (-z) / (4 * |x|) := by
      have h_mul : |x| * (t * |1 - x * t|) = -(x * t * (1 - x * t)) := by
        calc |x| * (t * |1 - x * t|) = |x| * (|t| * |1 - x * t|) := by rw [abs_of_pos ht0]
          _ = |x * t * (1 - x * t)| := by rw [← abs_mul, ← abs_mul]; ring_nf
          _ = -(x * t * (1 - x * t)) := abs_of_neg hxt_neg
      have hx_abs_ne : |x| ≠ 0 := abs_ne_zero.mpr hx_ne
      have h_eq : t * |1 - x * t| = -(x * t * (1 - x * t)) / |x| := by
        rw [← h_mul]; field_simp
      rw [h_eq]; dsimp [z]; field_simp
    have h_neg_z : -z = r / (1 - r) := by
      have hzm1_ne : z - 1 ≠ 0 := by linarith
      have hz_rel : z = r * (z - 1) := (div_eq_iff hzm1_ne).mp hzr_eq
      have h1r_ne : 1 - r ≠ 0 := h1r_pos.ne'
      field_simp; linarith
    rw [← Real.mul_rpow ht0.le (abs_nonneg _), h_abs_eq, h_neg_z, h_rpow_1z,
      Real.div_rpow (div_nonneg hr_pos.le h1r_pos.le) (by positivity),
      Real.div_rpow hr_pos.le h1r_pos.le,
      Real.rpow_neg (by positivity : 0 ≤ 4 * |x|),
      Real.rpow_neg hr_pos.le,
      Real.rpow_neg h1r_pos.le]
    have h1r_ne : (1 - r) ^ a ≠ 0 := (Real.rpow_pos_of_pos h1r_pos a).ne'
    have hr_ne : r ^ a ≠ 0 := (Real.rpow_pos_of_pos hr_pos a).ne'
    have h4x_ne : (4 * |x|) ^ a ≠ 0 := (Real.rpow_pos_of_pos (by positivity) a).ne'
    field_simp
  -- Now handle sign of (1 - 2*x*t) and x:
  -- Case 1: x < 0, then 1 - 2*x*t > 0 (since t > 0)
  -- Case 2: x > 0, then x*t*(1-x*t) < 0 implies 1 - x*t < 0, so 1 - 2*x*t < 0
  have h_branch : (1 - t = ((if x < 0 then 1 - 2 * x else 2 * x - 1) - s) / (2 * |x|)) ∧
      (-4 * x * (1 - 2 * x * t) ^ (-3 : ℤ) = 4 * |x| * s ^ (-3 : ℤ)) := by
    rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
    · have h12_pos : 0 < 1 - 2 * x * t := by nlinarith
      have hs_eq : s = 1 - 2 * x * t := abs_of_pos h12_pos
      have hx_abs : |x| = -x := abs_of_neg hx_neg
      rw [if_pos hx_neg, hs_eq, hx_abs]
      refine ⟨by field_simp; ring, ?_⟩
      ring
    · have hxt_gt1 : 1 < x * t := by nlinarith [mul_pos hx_pos ht0]
      have h12_neg : 1 - 2 * x * t < 0 := by linarith
      have hs_eq : s = -(1 - 2 * x * t) := abs_of_neg h12_neg
      have hx_abs : |x| = x := abs_of_pos hx_pos
      rw [if_neg (not_lt.mpr hx_pos.le), hs_eq, hx_abs]
      refine ⟨by field_simp; ring, ?_⟩
      rw [zpow_neg, zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, zpow_natCast]
      have h3 : (-(1 - 2 * x * t)) ^ 3 = -((1 - 2 * x * t) ^ 3) := by ring
      rw [h3, inv_neg]; ring
  have hs_rpow_inv : s = (1 - r) ^ (-(1 / 2 : ℝ)) := by
    rw [h1r_eq, zpow_neg, zpow_two, ← sq, Real.inv_rpow (by positivity), ← Real.rpow_natCast s 2,
      ← Real.rpow_mul hs_pos.le]
    norm_num
    simp [Real.rpow_neg hs_pos.le]
  have h_pow_N : (1 - t) ^ N = ((2 * |x|) ^ N : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (N + 1),
        (N.choose j : ℝ) * (if x < 0 then 1 - 2 * x else 2 * x - 1) ^ (N - j) * (-1 : ℝ) ^ j * s ^ j := by
    rw [h_branch.1, div_pow, sub_eq_add_neg, add_comm, add_pow, div_eq_mul_inv, mul_comm _ (((2 * |x|) ^ N)⁻¹)]
    congr 1
    apply Finset.sum_congr rfl fun j _ => ?_
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  have h_s_pow (j : ℕ) : s ^ j * s ^ (3 : ℕ) = (1 - r) ^ (-(((j : ℝ) + 3) / 2)) := by
    rw [← pow_add, hs_rpow_inv, ← Real.rpow_natCast, ← Real.rpow_mul h1r_pos.le]
    congr 1; push_cast; ring
  rw [hgauss, h_branch.2]
  calc t ^ (-a) * (1 - t) ^ N * ((1 - z) ^ a * ordinaryHypergeometric (-a) (1 / 2) ((k : ℝ) - a) r) *
        |1 - x * t| ^ (-a)
      = (t ^ (-a) * |1 - x * t| ^ (-a) * (1 - z) ^ a) * (1 - t) ^ N *
          ordinaryHypergeometric (-a) (1 / 2) ((k : ℝ) - a) r := by ring
    _ = ((4 * |x|) ^ a * r ^ (-a)) *
          (((2 * |x|) ^ N : ℝ)⁻¹ *
            ∑ j ∈ Finset.range (N + 1),
              (N.choose j : ℝ) * (if x < 0 then 1 - 2 * x else 2 * x - 1) ^ (N - j) * (-1 : ℝ) ^ j * s ^ j) *
          ordinaryHypergeometric (-a) (1 / 2) ((k : ℝ) - a) r := by rw [h_rpow_t, h_pow_N]
    _ = ((4 * |x|) ^ a / (4 * |x| * (2 * |x|) ^ N)) *
          ∑ j ∈ Finset.range (N + 1),
            ((N.choose j : ℝ) * (if x < 0 then 1 - 2 * x else 2 * x - 1) ^ (N - j) * (-1 : ℝ) ^ j) *
              (r ^ (-a) * ordinaryHypergeometric (-a) (1 / 2) ((k : ℝ) - a) r * (s ^ j * s ^ (3 : ℕ)) *
                (4 * |x| * s ^ (-3 : ℤ))) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        have h4x_ne : 4 * |x| ≠ 0 := by positivity
        have h2xN_ne : (2 * |x|) ^ N ≠ 0 := pow_ne_zero N (by positivity)
        have hs3_eq : s ^ (3 : ℕ) * s ^ (-3 : ℤ) = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ hs_pos.ne']; norm_num
        calc ((4 * |x|) ^ a * r ^ (-a)) *
              (((2 * |x|) ^ N)⁻¹ *
                ((N.choose j : ℝ) * (if x < 0 then 1 - 2 * x else 2 * x - 1) ^ (N - j) * (-1 : ℝ) ^ j * s ^ j)) *
              ordinaryHypergeometric (-a) (1 / 2) ((k : ℝ) - a) r
            = ((4 * |x|) ^ a / (4 * |x| * (2 * |x|) ^ N)) *
                ((N.choose j : ℝ) * (if x < 0 then 1 - 2 * x else 2 * x - 1) ^ (N - j) * (-1 : ℝ) ^ j) *
                (r ^ (-a) * ordinaryHypergeometric (-a) (1 / 2) ((k : ℝ) - a) r * s ^ j * (4 * |x|)) := by
              field_simp
          _ = ((4 * |x|) ^ a / (4 * |x| * (2 * |x|) ^ N)) *
                (((N.choose j : ℝ) * (if x < 0 then 1 - 2 * x else 2 * x - 1) ^ (N - j) * (-1 : ℝ) ^ j) *
                  (r ^ (-a) * ordinaryHypergeometric (-a) (1 / 2) ((k : ℝ) - a) r * (s ^ j * s ^ (3 : ℕ)) *
                    (4 * |x| * s ^ (-3 : ℤ)))) := by
              have h_s : s ^ j * (4 * |x|) = (s ^ j * s ^ (3 : ℕ)) * (4 * |x| * s ^ (-3 : ℤ)) := by
                calc s ^ j * (4 * |x|) = s ^ j * 1 * (4 * |x|) := by ring
                  _ = s ^ j * (s ^ (3 : ℕ) * s ^ (-3 : ℤ)) * (4 * |x|) := by rw [hs3_eq]
                  _ = (s ^ j * s ^ (3 : ℕ)) * (4 * |x| * s ^ (-3 : ℤ)) := by ring
              calc ((4 * |x|) ^ a / (4 * |x| * (2 * |x|) ^ N)) *
                    ((N.choose j : ℝ) * (if x < 0 then 1 - 2 * x else 2 * x - 1) ^ (N - j) * (-1 : ℝ) ^ j) *
                    (r ^ (-a) * ordinaryHypergeometric (-a) (1 / 2) ((k : ℝ) - a) r * s ^ j * (4 * |x|))
                  = ((4 * |x|) ^ a / (4 * |x| * (2 * |x|) ^ N)) *
                      (((N.choose j : ℝ) * (if x < 0 then 1 - 2 * x else 2 * x - 1) ^ (N - j) * (-1 : ℝ) ^ j) *
                        (r ^ (-a) * ordinaryHypergeometric (-a) (1 / 2) ((k : ℝ) - a) r * (s ^ j * (4 * |x|)))) := by ring
                _ = _ := by rw [h_s]; ring
    _ = _ := by
        congr 1; apply Finset.sum_congr rfl; intro j _
        rw [h_s_pow j]
        dsimp [outerFn, r]

/-! ### Part 5: Integrating each piece -/

private lemma mul_sum_mul_eq (C : ℝ) (s : Finset ℕ) (g : ℕ → ℝ) (d : ℝ) :
    C * (∑ j ∈ s, g j * d) = (C * ∑ j ∈ s, g j) * d := by
  rw [← Finset.sum_mul, mul_assoc]

private lemma hasDerivAt_quad (x t : ℝ) :
    HasDerivAt (fun u => 4 * x * u * (1 - x * u)) (4 * x * (1 - 2 * x * t)) t := by
  have h1 : HasDerivAt (fun u : ℝ => 4 * x * u) (4 * x) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * x)
  have h2_raw := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul x)
  have h2 : HasDerivAt (fun u : ℝ => 1 - x * u) (-x) t := by
    rw [show (0 - x * 1 : ℝ) = -x by ring] at h2_raw
    exact h2_raw
  have h12 := h1.mul h2
  rw [show 4 * x * (1 - x * t) + 4 * x * t * -x = 4 * x * (1 - 2 * x * t) by ring] at h12
  exact h12

private lemma hasDerivAt_inv_sq (x t : ℝ) (h12 : 1 - 2 * x * t ≠ 0) :
    HasDerivAt (fun u => 1 - (1 - 2 * x * u) ^ (-2 : ℤ)) (-4 * x * (1 - 2 * x * t) ^ (-3 : ℤ)) t := by
  have h1_raw := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (2 * x))
  have h1 : HasDerivAt (fun u : ℝ => 1 - 2 * x * u) (-2 * x) t := by
    rw [show (0 - 2 * x * 1 : ℝ) = -2 * x by ring] at h1_raw
    exact h1_raw
  have h2 := (hasDerivAt_zpow (-2 : ℤ) (1 - 2 * x * t) (Or.inl h12)).comp t h1
  have h3 := (hasDerivAt_const t (1 : ℝ)).sub h2
  rw [show 0 - ((-2 : ℤ) : ℝ) * (1 - 2 * x * t) ^ (-2 - 1 : ℤ) * (-2 * x) =
      -4 * x * (1 - 2 * x * t) ^ (-3 : ℤ) by norm_num; ring] at h3
  exact h3

private lemma piece_inner_left (a x : ℝ) (N k : ℕ) (ha0 : 0 < a) (ha1 : a < 1) (hk : 0 < k)
    (hx : 0 < x) :
    let t₁ := min 1 (1 / (2 * x))
    IntervalIntegrable (integrand a x N k) volume 0 t₁ ∧
      (∫ t in (0 : ℝ)..t₁, integrand a x N k t) =
        (((4 * x) ^ a / (4 * x * (2 * x) ^ N) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range (N + 1),
            (((N.choose j : ℝ) * (2 * x - 1) ^ (N - j) : ℝ) : ℂ) *
              (moment a ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) ((1 - (j : ℝ)) / 2) (4 * x * t₁ * (1 - x * t₁)) : ℂ) := by
  intro t₁
  have ht₁_nn : 0 ≤ t₁ := le_min zero_le_one (by positivity)
  have ht₁_le1 : t₁ ≤ 1 := min_le_left _ _
  have ht₁_le2 : t₁ ≤ 1 / (2 * x) := min_le_right _ _
  let f : ℝ → ℝ := fun t => 4 * x * t * (1 - x * t)
  let f' : ℝ → ℝ := fun t => 4 * x * (1 - 2 * x * t)
  have hf_cont : ContinuousOn f [[(0 : ℝ), t₁]] := by fun_prop
  have hff' : ∀ t ∈ Ioo (min 0 t₁) (max 0 t₁), HasDerivAt f (f' t) t := fun t _ => hasDerivAt_quad x t
  have hf'_nn : ∀ t ∈ Ioo (min 0 t₁) (max 0 t₁), 0 ≤ f' t := by
    intro t ht
    rw [min_eq_left ht₁_nn, max_eq_right ht₁_nn] at ht
    have h2xt : 2 * x * t ≤ 1 := by
      have : t ≤ 1 / (2 * x) := ht.2.le.trans ht₁_le2
      calc 2 * x * t ≤ 2 * x * (1 / (2 * x)) := by gcongr
        _ = 1 := by field_simp
    dsimp [f']; nlinarith
  let w₁ : ℝ := f t₁
  have hw₁0 : 0 ≤ w₁ := by
    have hxt : x * t₁ ≤ 1 := by
      have : t₁ ≤ 1 / (2 * x) := ht₁_le2
      calc x * t₁ ≤ x * (1 / (2 * x)) := by gcongr
        _ = 1 / 2 := by field_simp
        _ ≤ 1 := by norm_num
    dsimp [w₁, f]
    exact mul_nonneg (by positivity) (by linarith)
  have hw₁1 : w₁ ≤ 1 := by
    dsimp [w₁, f]
    nlinarith [sq_nonneg (1 - 2 * x * t₁)]
  have hj_int : ∀ j ∈ Finset.range (N + 1),
      IntervalIntegrable (innerFn a k j) volume (f 0) (f t₁) ∧
        (∫ u in f 0..f t₁, innerFn a k j u) =
          moment a ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) ((1 - (j : ℝ)) / 2) w₁ := by
    intro j _
    have h_res := inner_moment_eq_integral a k j ha0 ha1 hk hw₁0 hw₁1
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0]
    exact h_res
  let G : ℝ → ℝ := fun u =>
    ((4 * x) ^ a / (4 * x * (2 * x) ^ N)) *
      ∑ j ∈ Finset.range (N + 1), ((N.choose j : ℝ) * (2 * x - 1) ^ (N - j)) * innerFn a k j u
  have hG_int : IntervalIntegrable G volume (f 0) (f t₁) := by
    have hsum : IntervalIntegrable (∑ j ∈ Finset.range (N + 1), fun u =>
        ((N.choose j : ℝ) * (2 * x - 1) ^ (N - j)) * innerFn a k j u) volume (f 0) (f t₁) :=
      IntervalIntegrable.sum (Finset.range (N + 1)) fun j hj => (hj_int j hj).1.const_mul _
    simpa [G, Finset.sum_apply] using hsum.const_mul ((4 * x) ^ a / (4 * x * (2 * x) ^ N))
  have hGf_int : IntervalIntegrable (fun t => G (f t) * f' t) volume 0 t₁ :=
    (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hf_cont hff' hf'_nn).mpr hG_int
  have hGf_eq : ∀ t ∈ Ioo 0 t₁, (integrand a x N k t) = ((G (f t) * f' t : ℝ) : ℂ) := by
    intro t ht
    have hxt1 : 0 < 1 - x * t := by
      have : t < 1 / (2 * x) := ht.2.trans_le ht₁_le2
      have : 2 * x * t < 1 := (lt_div_iff₀' (by positivity)).mp this
      linarith
    have h2xt : 0 < 1 - 2 * x * t := by
      have : t < 1 / (2 * x) := ht.2.trans_le ht₁_le2
      have : 2 * x * t < 1 := (lt_div_iff₀' (by positivity)).mp this
      linarith
    have hc_pow : ((1 - x * t : ℝ) : ℂ) ^ (-(a : ℂ)) = (((1 - x * t) ^ (-a) : ℝ) : ℂ) := by
      simpa using (Complex.ofReal_cpow hxt1.le (-a)).symm
    simp only [integrand, hc_pow, ← Complex.ofReal_mul]
    refine congrArg Complex.ofReal ?_
    rw [real_integrand_eq_inner_left a x N k hx ht.1 hxt1 h2xt]
    dsimp [G, f, f']
    rw [← mul_sum_mul_eq]
    congr 1; apply Finset.sum_congr rfl; intro j _; ring
  have h_ae_forall : ∀ᵐ t ∂volume, t ∈ Ι 0 t₁ →
      integrand a x N k t = ((G (f t) * f' t : ℝ) : ℂ) := by
    have hne : ∀ᵐ t ∂volume, t ≠ t₁ := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with t ht_ne ht
    rw [uIoc_of_le ht₁_nn] at ht
    exact hGf_eq t ⟨ht.1, lt_of_le_of_ne ht.2 ht_ne⟩
  have h_ae : (fun t => integrand a x N k t) =ᵐ[volume.restrict (Ι 0 t₁)]
      (fun t => ((G (f t) * f' t : ℝ) : ℂ)) :=
    (ae_restrict_iff' measurableSet_uIoc).mpr h_ae_forall
  refine ⟨IntervalIntegrable.congr_ae ⟨hGf_int.1.ofReal, hGf_int.2.ofReal⟩ h_ae.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae h_ae_forall]
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := G) hf_cont hff' hf'_nn
  dsimp [Function.comp_def] at hcov
  rw [intervalIntegral.integral_ofReal, hcov]
  have hG_eval : (∫ u in f 0..f t₁, G u) =
      ((4 * x) ^ a / (4 * x * (2 * x) ^ N)) *
        ∑ j ∈ Finset.range (N + 1), ((N.choose j : ℝ) * (2 * x - 1) ^ (N - j)) *
          moment a ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) ((1 - (j : ℝ)) / 2) w₁ := by
    dsimp [G]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finset_sum fun j hj => (hj_int j hj).1.const_mul _]
    congr 1; apply Finset.sum_congr rfl fun j hj => ?_
    rw [intervalIntegral.integral_const_mul, (hj_int j hj).2]
  rw [hG_eval]
  push_cast
  rfl

private lemma piece_inner_right (a x : ℝ) (N k : ℕ) (ha0 : 0 < a) (ha1 : a < 1) (hk : 0 < k)
    (hx : 1 < 2 * x) :
    let t₁ := 1 / (2 * x)
    let t₂ := min 1 (1 / x)
    let w₂ := 4 * x * t₂ * (1 - x * t₂)
    IntervalIntegrable (integrand a x N k) volume t₁ t₂ ∧
      (∫ t in t₁..t₂, integrand a x N k t) =
        (((4 * x) ^ a / (4 * x * (2 * x) ^ N) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range (N + 1),
            (((N.choose j : ℝ) * (2 * x - 1) ^ (N - j) : ℝ) : ℂ) *
              (((-1 : ℝ) ^ j * (moment a ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) ((1 - (j : ℝ)) / 2) 1 -
                moment a ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) ((1 - (j : ℝ)) / 2) w₂) : ℝ) : ℂ) := by
  intro t₁ t₂ w₂
  have hx_pos : 0 < x := by linarith
  have ht₁_le_t₂ : t₁ ≤ t₂ := by
    refine le_min ?_ ?_
    · rw [div_le_one (by positivity)]; linarith
    · exact div_le_div_of_nonneg_left zero_le_one hx_pos (by linarith)
  let f : ℝ → ℝ := fun t => 4 * x * t * (1 - x * t)
  let f' : ℝ → ℝ := fun t => 4 * x * (1 - 2 * x * t)
  have hf_cont : ContinuousOn f [[t₁, t₂]] := by fun_prop
  have hff' : ∀ t ∈ Ioo (min t₁ t₂) (max t₁ t₂), HasDerivAt f (f' t) t := fun t _ => hasDerivAt_quad x t
  have hf'_np : ∀ t ∈ Ioo (min t₁ t₂) (max t₁ t₂), f' t ≤ 0 := by
    intro t ht
    rw [min_eq_left ht₁_le_t₂, max_eq_right ht₁_le_t₂] at ht
    have h1 : 1 < 2 * x * t := by
      have : 1 / (2 * x) < t := ht.1
      calc 1 = 2 * x * (1 / (2 * x)) := by field_simp
        _ < 2 * x * t := by gcongr
    dsimp [f']; nlinarith
  have hf_t₁ : f t₁ = 1 := by dsimp [f, t₁]; field_simp; ring
  have hw₂0 : 0 ≤ w₂ := by
    have hxt : x * t₂ ≤ 1 := by
      calc x * t₂ ≤ x * (1 / x) := by gcongr; exact min_le_right _ _
        _ = 1 := by field_simp
    have ht₂_nn : 0 ≤ t₂ := le_min zero_le_one (by positivity)
    dsimp [w₂]
    exact mul_nonneg (by positivity) (by linarith)
  have hw₂1 : w₂ ≤ 1 := by
    dsimp [w₂]
    nlinarith [sq_nonneg (1 - 2 * x * t₂)]
  have hj_int : ∀ j ∈ Finset.range (N + 1),
      IntervalIntegrable (innerFn a k j) volume w₂ 1 ∧
        (∫ u in w₂..1, innerFn a k j u) =
          moment a ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) ((1 - (j : ℝ)) / 2) 1 -
            moment a ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) ((1 - (j : ℝ)) / 2) w₂ := by
    intro j _
    have h1 := inner_moment_eq_integral a k j ha0 ha1 hk zero_le_one le_rfl
    have h2 := inner_moment_eq_integral a k j ha0 ha1 hk hw₂0 hw₂1
    refine ⟨h1.1.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le zero_le_one]; exact ⟨hw₂0, hw₂1⟩)), ?_⟩
    have hsub := intervalIntegral.integral_interval_sub_left h1.1 h2.1
    rw [h1.2, h2.2] at hsub
    exact hsub.symm
  let G : ℝ → ℝ := fun u =>
    -((4 * x) ^ a / (4 * x * (2 * x) ^ N)) *
      ∑ j ∈ Finset.range (N + 1), ((N.choose j : ℝ) * (2 * x - 1) ^ (N - j) * (-1 : ℝ) ^ j) * innerFn a k j u
  have hG_int : IntervalIntegrable G volume (f t₁) (f t₂) := by
    rw [hf_t₁]
    have hsum : IntervalIntegrable (∑ j ∈ Finset.range (N + 1), fun u =>
        ((N.choose j : ℝ) * (2 * x - 1) ^ (N - j) * (-1 : ℝ) ^ j) * innerFn a k j u) volume 1 w₂ :=
      IntervalIntegrable.sum (Finset.range (N + 1)) fun j hj => (hj_int j hj).1.symm.const_mul _
    simpa [G, Finset.sum_apply] using hsum.const_mul (-((4 * x) ^ a / (4 * x * (2 * x) ^ N)))
  have hGf_int : IntervalIntegrable (fun t => G (f t) * f' t) volume t₁ t₂ :=
    (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos hf_cont hff' hf'_np).mpr hG_int
  have hGf_eq : ∀ t ∈ Ioo t₁ t₂, (integrand a x N k t) = ((G (f t) * f' t : ℝ) : ℂ) := by
    intro t ht
    have ht0 : 0 < t := lt_trans (by positivity) ht.1
    have hxt1 : 0 < 1 - x * t := by
      have : t < 1 / x := ht.2.trans_le (min_le_right _ _)
      have : x * t < 1 := (lt_div_iff₀' hx_pos).mp this
      linarith
    have h2xt : 0 < 2 * x * t - 1 := by
      have : 1 / (2 * x) < t := ht.1
      have : 1 < 2 * x * t := (div_lt_iff₀' (by positivity)).mp this
      linarith
    have hc_pow : ((1 - x * t : ℝ) : ℂ) ^ (-(a : ℂ)) = (((1 - x * t) ^ (-a) : ℝ) : ℂ) := by
      simpa using (Complex.ofReal_cpow hxt1.le (-a)).symm
    simp only [integrand, hc_pow, ← Complex.ofReal_mul]
    refine congrArg Complex.ofReal ?_
    rw [real_integrand_eq_inner_right a x N k hx_pos ht0 hxt1 h2xt]
    dsimp [G, f, f']
    rw [← mul_sum_mul_eq]
    congr 1; apply Finset.sum_congr rfl; intro j _; ring
  have h_ae_forall : ∀ᵐ t ∂volume, t ∈ Ι t₁ t₂ →
      integrand a x N k t = ((G (f t) * f' t : ℝ) : ℂ) := by
    have hne : ∀ᵐ t ∂volume, t ≠ t₂ := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with t ht_ne ht
    rw [uIoc_of_le ht₁_le_t₂] at ht
    exact hGf_eq t ⟨ht.1, lt_of_le_of_ne ht.2 ht_ne⟩
  have h_ae : (fun t => integrand a x N k t) =ᵐ[volume.restrict (Ι t₁ t₂)]
      (fun t => ((G (f t) * f' t : ℝ) : ℂ)) :=
    (ae_restrict_iff' measurableSet_uIoc).mpr h_ae_forall
  refine ⟨IntervalIntegrable.congr_ae ⟨hGf_int.1.ofReal, hGf_int.2.ofReal⟩ h_ae.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae h_ae_forall]
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g := G) hf_cont hff' hf'_np
  dsimp [Function.comp_def] at hcov
  rw [intervalIntegral.integral_ofReal, hcov, hf_t₁, show f t₂ = w₂ from rfl,
    intervalIntegral.integral_symm w₂ 1]
  have hG_eval : -(∫ u in w₂..1, G u) =
      ((4 * x) ^ a / (4 * x * (2 * x) ^ N)) *
        ∑ j ∈ Finset.range (N + 1), ((N.choose j : ℝ) * (2 * x - 1) ^ (N - j)) *
          ((-1 : ℝ) ^ j * (moment a ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) ((1 - (j : ℝ)) / 2) 1 -
            moment a ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) ((1 - (j : ℝ)) / 2) w₂)) := by
    dsimp [G]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finset_sum fun j hj => (hj_int j hj).1.const_mul _,
      neg_mul, neg_neg]
    congr 1; apply Finset.sum_congr rfl fun j hj => ?_
    rw [intervalIntegral.integral_const_mul, (hj_int j hj).2]
    ring
  rw [hG_eval]
  push_cast
  rfl

private lemma piece_outer (a x : ℝ) (N k : ℕ) (ha0 : 0 < a) (ha1 : a < 1) (hk : 0 < k)
    (hx_ne : x ≠ 0) (hx_cond : x < 0 ∨ 1 < x) :
    let t₀ := if x < 0 then (0 : ℝ) else 1 / x
    let w := 4 * x * (1 - x)
    let phase : ℂ := if x < 0 then 1 else Complex.exp (-(a : ℂ) * (Real.pi : ℂ) * Complex.I)
    IntervalIntegrable (integrand a x N k) volume t₀ 1 ∧
      (∫ t in t₀..1, integrand a x N k t) =
        phase * (((4 * |x|) ^ a / (4 * |x| * (2 * |x|) ^ N) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range (N + 1),
            (((N.choose j : ℝ) * (if x < 0 then 1 - 2 * x else 2 * x - 1) ^ (N - j) : ℝ) : ℂ) *
              (((-1 : ℝ) ^ j * moment a (1 / 2) ((k : ℝ) - a) (((j : ℝ) + 3) / 2) (w / (w - 1)) : ℝ) : ℂ) := by
  intro t₀ w phase
  have ht₀_lt1 : t₀ < 1 := by
    rcases hx_cond with hx_neg | hx_gt1
    · simp [t₀, hx_neg]
    · simp only [t₀, not_lt.mpr (by linarith : 0 ≤ x), ↓reduceIte]
      exact (div_lt_one (by linarith)).mpr hx_gt1
  have ht₀_nn : 0 ≤ t₀ := by
    rcases hx_cond with hx_neg | hx_gt1
    · simp [t₀, hx_neg]
    · simp only [t₀, not_lt.mpr (by linarith : 0 ≤ x), ↓reduceIte]
      positivity
  let f : ℝ → ℝ := fun t => 1 - (1 - 2 * x * t) ^ (-2 : ℤ)
  let f' : ℝ → ℝ := fun t => -4 * x * (1 - 2 * x * t) ^ (-3 : ℤ)
  have h12_ne : ∀ t ∈ Icc t₀ 1, 1 - 2 * x * t ≠ 0 := by
    intro t ht
    rcases hx_cond with hx_neg | hx_gt1
    · have ht0 : 0 ≤ t := by simpa [t₀, hx_neg] using ht.1
      linarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 2 * x ≤ 0) ht0]
    · have ht0 : 1 / x ≤ t := by simpa [t₀, not_lt.mpr (by linarith : 0 ≤ x)] using ht.1
      have hxt : 1 ≤ x * t := (div_le_iff₀' (by linarith : 0 < x)).mp ht0
      linarith
  have hf_cont : ContinuousOn f [[t₀, 1]] := by
    rw [uIcc_of_le ht₀_lt1.le]
    refine continuousOn_const.sub (ContinuousOn.zpow₀ (by fun_prop) _ fun t ht => Or.inl (h12_ne t ht))
  have hff' : ∀ t ∈ Ioo (min t₀ 1) (max t₀ 1), HasDerivAt f (f' t) t := by
    intro t ht
    rw [min_eq_left ht₀_lt1.le, max_eq_right ht₀_lt1.le] at ht
    exact hasDerivAt_inv_sq x t (h12_ne t ⟨ht.1.le, ht.2.le⟩)
  have hf'_nn : ∀ t ∈ Ioo (min t₀ 1) (max t₀ 1), 0 ≤ f' t := by
    intro t ht
    rw [min_eq_left ht₀_lt1.le, max_eq_right ht₀_lt1.le] at ht
    rcases hx_cond with hx_neg | hx_gt1
    · have h12_pos : 0 < 1 - 2 * x * t := by
        have ht0 : 0 < t := by simpa [t₀, hx_neg] using ht.1
        nlinarith
      have h4x_nn : 0 ≤ -4 * x := by linarith
      dsimp [f']; positivity
    · have ht0 : 1 / x < t := by simpa [t₀, not_lt.mpr (by linarith : 0 ≤ x)] using ht.1
      have hxt : 1 < x * t := (div_lt_iff₀' (by linarith : 0 < x)).mp ht0
      have h12_neg : 1 - 2 * x * t < 0 := by linarith
      have hpow_neg : (1 - 2 * x * t) ^ (-3 : ℤ) < 0 := by
        rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, inv_lt_zero]
        nlinarith [sq_nonneg (1 - 2 * x * t)]
      dsimp [f']
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hpow_neg.le
  have hf_t₀ : f t₀ = 0 := by
    rcases hx_cond with hx_neg | hx_gt1
    · simp [f, t₀, hx_neg]
    · simp only [f, t₀, not_lt.mpr (by linarith : 0 ≤ x), ↓reduceIte]
      have h_eq : 1 - 2 * x * (1 / x) = -1 := by field_simp; ring
      rw [h_eq]; norm_num
  have hf_1 : f 1 = w / (w - 1) := by
    dsimp [f, w]
    have h12_1 : 1 - 2 * x ≠ 0 := by simpa using h12_ne 1 ⟨ht₀_lt1.le, le_rfl⟩
    have hprod_ne : (1 - 2 * x) * (1 - 2 * x) ≠ 0 := mul_ne_zero h12_1 h12_1
    have hsq : (1 - 2 * x) * (1 - 2 * x) = -(4 * x * (1 - x) - 1) := by ring
    have hw_ne : 4 * x * (1 - x) - 1 ≠ 0 := by
      intro h; apply hprod_ne; rw [hsq, h, neg_zero]
    rw [mul_one, zpow_neg, zpow_two, hsq]
    field_simp
    ring
  have hw_neg : w < 0 := by
    dsimp [w]
    rcases hx_cond with hx_neg | hx_gt1
    · nlinarith
    · nlinarith
  have hr0 : 0 ≤ w / (w - 1) := div_nonneg_of_nonpos hw_neg.le (by linarith)
  have hr1 : w / (w - 1) < 1 := by
    rw [div_lt_one_of_neg (by linarith)]; linarith
  have hj_int : ∀ j ∈ Finset.range (N + 1),
      IntervalIntegrable (outerFn a k j) volume (f t₀) (f 1) ∧
        (∫ u in f t₀..f 1, outerFn a k j u) =
          moment a (1 / 2) ((k : ℝ) - a) (((j : ℝ) + 3) / 2) (w / (w - 1)) := by
    intro j _
    have h_res := outer_moment_eq_integral a k j ha0 ha1 hk hr0 hr1
    rw [hf_t₀, hf_1]
    exact h_res
  let base : ℝ := if x < 0 then 1 - 2 * x else 2 * x - 1
  let G : ℝ → ℝ := fun u =>
    ((4 * |x|) ^ a / (4 * |x| * (2 * |x|) ^ N)) *
      ∑ j ∈ Finset.range (N + 1), ((N.choose j : ℝ) * base ^ (N - j) * (-1 : ℝ) ^ j) * outerFn a k j u
  have hG_int : IntervalIntegrable G volume (f t₀) (f 1) := by
    have hsum : IntervalIntegrable (∑ j ∈ Finset.range (N + 1), fun u =>
        ((N.choose j : ℝ) * base ^ (N - j) * (-1 : ℝ) ^ j) * outerFn a k j u) volume (f t₀) (f 1) :=
      IntervalIntegrable.sum (Finset.range (N + 1)) fun j hj => (hj_int j hj).1.const_mul _
    simpa [G, Finset.sum_apply] using hsum.const_mul ((4 * |x|) ^ a / (4 * |x| * (2 * |x|) ^ N))
  have hGf_int : IntervalIntegrable (fun t => G (f t) * f' t) volume t₀ 1 :=
    (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hf_cont hff' hf'_nn).mpr hG_int
  have hGf_eq : ∀ t ∈ Ioo t₀ 1, integrand a x N k t = phase * ((G (f t) * f' t : ℝ) : ℂ) := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt ht₀_nn ht.1
    have hxt_neg : x * t * (1 - x * t) < 0 := by
      rcases hx_cond with hx_neg | hx_gt1
      · have ht0' : 0 < t := by simpa [t₀, hx_neg] using ht.1
        have hxt : x * t < 0 := mul_neg_of_neg_of_pos hx_neg ht0'
        exact mul_neg_of_neg_of_pos hxt (by linarith)
      · have ht0' : 1 / x < t := by simpa [t₀, not_lt.mpr (by linarith : 0 ≤ x)] using ht.1
        have hxt : 1 < x * t := (div_lt_iff₀' (by linarith : 0 < x)).mp ht0'
        nlinarith
    have hc_pow : ((1 - x * t : ℝ) : ℂ) ^ (-(a : ℂ)) = phase * ((|1 - x * t| ^ (-a) : ℝ) : ℂ) := by
      rcases hx_cond with hx_neg | hx_gt1
      · have h1xt : 0 ≤ 1 - x * t := by nlinarith
        simpa [phase, hx_neg, abs_of_nonneg h1xt] using (Complex.ofReal_cpow h1xt (-a)).symm
      · have ht0' : 1 / x < t := by simpa [t₀, not_lt.mpr (by linarith : 0 ≤ x)] using ht.1
        have hxt : 1 < x * t := (div_lt_iff₀' (by linarith : 0 < x)).mp ht0'
        have h1xt : 1 - x * t ≤ 0 := by linarith
        have h1xt' : 0 ≤ -(1 - x * t) := by linarith
        simp only [phase, not_lt.mpr (by linarith : 0 ≤ x), ↓reduceIte]
        rw [Complex.ofReal_cpow_of_nonpos h1xt]
        have hneg : (-((1 - x * t : ℝ) : ℂ)) ^ (-(a : ℂ)) = ((|1 - x * t| ^ (-a) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_neg, abs_of_nonpos h1xt]
          simpa using (Complex.ofReal_cpow h1xt' (-a)).symm
        rw [hneg, mul_comm]
        congr 2; ring
    have hs_disj : 0 < (1 - 2 * x * t) * (-x) ∨ (1 - 2 * x * t) * (-x) < 0 := by
      rcases hx_cond with hx_neg | hx_gt1
      · have h12 : 0 < 1 - 2 * x * t :=
          by linarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 2 * x ≤ 0) ht0.le]
        exact Or.inl (mul_pos h12 (by linarith))
      · have ht0' : 1 / x < t := by simpa [t₀, not_lt.mpr (by linarith : 0 ≤ x)] using ht.1
        have hxt : 1 < x * t := (div_lt_iff₀' (by linarith : 0 < x)).mp ht0'
        have h12 : 1 - 2 * x * t < 0 := by linarith
        exact Or.inl (mul_pos_of_neg_of_neg h12 (by linarith))
    have hid := real_integrand_eq_outer a x N k hx_ne ht0 hxt_neg hs_disj
    calc integrand a x N k t
        = ((t ^ (-a) * (1 - t) ^ N * gauss (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a)
            (4 * x * t * (1 - x * t)) : ℝ) : ℂ) * (phase * ((|1 - x * t| ^ (-a) : ℝ) : ℂ)) := by
          simp only [integrand, hc_pow]
      _ = phase * ((t ^ (-a) * (1 - t) ^ N * gauss (-a) ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a)
            (4 * x * t * (1 - x * t)) * |1 - x * t| ^ (-a) : ℝ) : ℂ) := by
          push_cast; ring
      _ = phase * ((G (f t) * f' t : ℝ) : ℂ) := by
          rw [hid]
          refine congrArg (phase * ·) (congrArg Complex.ofReal ?_)
          dsimp [G, base, f, f']
          rw [← mul_sum_mul_eq]
          congr 1; apply Finset.sum_congr rfl; intro j _; ring
  have h_ae_forall : ∀ᵐ t ∂volume, t ∈ Ι t₀ 1 →
      integrand a x N k t = phase * ((G (f t) * f' t : ℝ) : ℂ) := by
    have hne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with t ht_ne ht
    rw [uIoc_of_le ht₀_lt1.le] at ht
    exact hGf_eq t ⟨ht.1, lt_of_le_of_ne ht.2 ht_ne⟩
  have h_ae : (fun t => integrand a x N k t) =ᵐ[volume.restrict (Ι t₀ 1)]
      (fun t => phase * ((G (f t) * f' t : ℝ) : ℂ)) :=
    (ae_restrict_iff' measurableSet_uIoc).mpr h_ae_forall
  have hGf_c : IntervalIntegrable (fun t => ((G (f t) * f' t : ℝ) : ℂ)) volume t₀ 1 :=
    ⟨hGf_int.1.ofReal, hGf_int.2.ofReal⟩
  refine ⟨(hGf_c.const_mul phase).congr_ae h_ae.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae h_ae_forall]
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := G) hf_cont hff' hf'_nn
  dsimp [Function.comp_def] at hcov
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hcov]
  have hG_eval : (∫ u in f t₀..f 1, G u) =
      ((4 * |x|) ^ a / (4 * |x| * (2 * |x|) ^ N)) *
        ∑ j ∈ Finset.range (N + 1), ((N.choose j : ℝ) * base ^ (N - j)) *
          ((-1 : ℝ) ^ j * moment a (1 / 2) ((k : ℝ) - a) (((j : ℝ) + 3) / 2) (w / (w - 1))) := by
    dsimp [G]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finset_sum fun j hj => (hj_int j hj).1.const_mul _]
    congr 1; apply Finset.sum_congr rfl fun j hj => ?_
    rw [intervalIntegral.integral_const_mul, (hj_int j hj).2]
    ring
  rw [hG_eval]
  push_cast
  ring

end OMA.P_mo_152180

theorem OMA.solution : type_of% @OMA.S_mo_152180.main := by
  intro a x N k ha0 ha1 hN hk
  by_cases hx0 : x = 0
  · subst hx0
    exact OMA.P_mo_152180.x_zero_case a N k ha0 ha1
  · by_cases hx_neg : x < 0
    · have h := OMA.P_mo_152180.piece_outer a x N k ha0 ha1 hk hx0 (Or.inl hx_neg)
      dsimp only at h
      simp only [hx_neg, ↓reduceIte, one_mul] at h
      refine ⟨h.1, ?_⟩
      rw [h.2]
      simp only [closedForm, hx0, ↓reduceIte, hx_neg, branchMoment]
    · have hx_pos : 0 < x := lt_of_le_of_ne (not_lt.mp hx_neg) (Ne.symm hx0)
      by_cases h2x : 2 * x ≤ 1
      · have h := OMA.P_mo_152180.piece_inner_left a x N k ha0 ha1 hk hx_pos
        dsimp only at h
        have ht1 : min 1 (1 / (2 * x)) = 1 := min_eq_left (one_le_div (by positivity) |>.mpr h2x)
        rw [ht1] at h
        refine ⟨h.1, ?_⟩
        rw [h.2]
        simp only [closedForm, hx0, ↓reduceIte, hx_neg, branchMoment, h2x, abs_of_pos hx_pos, mul_one]
      · have h2x_gt : 1 < 2 * x := not_le.mp h2x
        have hleft := OMA.P_mo_152180.piece_inner_left a x N k ha0 ha1 hk hx_pos
        dsimp only at hleft
        have ht1 : min 1 (1 / (2 * x)) = 1 / (2 * x) :=
          min_eq_right ((div_le_one (by positivity)).mpr h2x_gt.le)
        have hf1 : 4 * x * (1 / (2 * x)) * (1 - x * (1 / (2 * x))) = 1 := by field_simp; ring
        rw [ht1, hf1] at hleft
        have hright := OMA.P_mo_152180.piece_inner_right a x N k ha0 ha1 hk h2x_gt
        dsimp only at hright
        by_cases hx1 : x ≤ 1
        · have ht2 : min 1 (1 / x) = 1 := min_eq_left (one_le_div hx_pos |>.mpr hx1)
          rw [ht2] at hright
          refine ⟨hleft.1.trans hright.1, ?_⟩
          rw [← intervalIntegral.integral_add_adjacent_intervals hleft.1 hright.1, hleft.2, hright.2]
          simp only [closedForm, hx0, ↓reduceIte, hx_neg, branchMoment, h2x, hx1, abs_of_pos hx_pos, mul_one]
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1; apply Finset.sum_congr rfl fun j _ => ?_
          push_cast; ring
        · have hx_gt1 : 1 < x := not_le.mp hx1
          have ht2 : min 1 (1 / x) = 1 / x := min_eq_right ((div_le_one hx_pos).mpr hx_gt1.le)
          have hf2 : 4 * x * (1 / x) * (1 - x * (1 / x)) = 0 := by field_simp; ring
          rw [ht2, hf2] at hright
          have houter := OMA.P_mo_152180.piece_outer a x N k ha0 ha1 hk hx0 (Or.inr hx_gt1)
          dsimp only at houter
          simp only [hx_neg, ↓reduceIte] at houter
          refine ⟨(hleft.1.trans hright.1).trans houter.1, ?_⟩
          rw [← intervalIntegral.integral_add_adjacent_intervals (hleft.1.trans hright.1) houter.1,
            ← intervalIntegral.integral_add_adjacent_intervals hleft.1 hright.1,
            hleft.2, hright.2, houter.2]
          simp only [closedForm, hx0, ↓reduceIte, hx_neg, branchMoment, h2x, hx1, abs_of_pos hx_pos]
          have hmom0_all : ∀ j : ℕ,
              moment a ((k : ℝ) - a - 1 / 2) ((k : ℝ) - a) ((1 - (j : ℝ)) / 2) 0 = 0 := fun j => by
            simp [moment, Real.zero_rpow (by linarith : 1 - a ≠ 0)]
          simp_rw [hmom0_all, sub_zero]
          have hc_eq : (Complex.exp (-(a : ℂ) * (Real.pi : ℂ) * Complex.I) *
              (((4 * x) ^ a / (4 * x * (2 * x) ^ N) : ℝ) : ℂ)) =
              (((4 * x) ^ a / (4 * x * (2 * x) ^ N) : ℝ) : ℂ) *
                Complex.exp (-(a : ℂ) * (Real.pi : ℂ) * Complex.I) := mul_comm _ _
          rw [hc_eq, mul_assoc _ (Complex.exp _) _, ← mul_add, ← mul_add]
          congr 1
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl fun j _ => ?_
          push_cast; ring
