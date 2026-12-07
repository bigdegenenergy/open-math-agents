import OMAStatements.S_mo_389815

open OMA.S_mo_389815

namespace OMA.P_mo_389815

open PowerSeries Polynomial

-- ============================================================
-- Part 1: PowerSeries helpers and derivative of shefferSeries
-- ============================================================

private lemma constantCoeff_map_C (f : PowerSeries ℝ) :
    PowerSeries.constantCoeff (PowerSeries.map Polynomial.C f) =
      Polynomial.C (PowerSeries.constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff]

private lemma hasSubst_CX_mul_map_H {H : PowerSeries ℝ}
    (hH0 : PowerSeries.constantCoeff H = 0) :
    PowerSeries.HasSubst (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H) := by
  have h0 : PowerSeries.constantCoeff
      (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H) = 0 := by
    rw [map_mul, constantCoeff_map_C, hH0, map_zero, mul_zero]
  exact PowerSeries.hasSubst_iff.mpr (MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => h0))

private lemma constantCoeff_exp_subst {H : PowerSeries ℝ}
    (hH0 : PowerSeries.constantCoeff H = 0) :
    PowerSeries.constantCoeff
      ((PowerSeries.exp (Polynomial ℝ)).subst
        (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H)) = 1 := by
  have hg := hasSubst_CX_mul_map_H hH0
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst' hg]
  rw [finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]
  · intro k hk
    have h0 : PowerSeries.constantCoeff
        (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H) = 0 := by
      rw [map_mul, constantCoeff_map_C, hH0, map_zero, mul_zero]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, h0, zero_pow hk, smul_zero]

private lemma isUnit_exp_subst {H : PowerSeries ℝ}
    (hH0 : PowerSeries.constantCoeff H = 0) :
    IsUnit ((PowerSeries.exp (Polynomial ℝ)).subst
      (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_exp_subst hH0]
  exact isUnit_one

private lemma isUnit_of_constantCoeff_eq_one {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) : IsUnit f := by
  rw [PowerSeries.isUnit_iff_constantCoeff, hf]
  exact isUnit_one

private lemma derivative_map_C (f : PowerSeries ℝ) :
    PowerSeries.derivative (Polynomial ℝ) (PowerSeries.map Polynomial.C f) =
      PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ f) := by
  ext n
  simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]

private lemma derivative_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    PowerSeries.derivative R (f * g) =
      f * PowerSeries.derivative R g + g * PowerSeries.derivative R f := by
  simpa [smul_eq_mul] using (PowerSeries.derivative R).leibniz f g

private lemma derivative_shefferSeries {A H : PowerSeries ℝ}
    (hH0 : PowerSeries.constantCoeff H = 0) :
    PowerSeries.derivative (Polynomial ℝ) (shefferSeries A H) =
      (PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ A) +
        PowerSeries.C Polynomial.X *
          PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ H * A)) *
        ((PowerSeries.exp (Polynomial ℝ)).subst
          (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H)) := by
  unfold shefferSeries
  set E := (PowerSeries.exp (Polynomial ℝ)).subst
    (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H)
  have hg := hasSubst_CX_mul_map_H hH0
  have hE : PowerSeries.derivative (Polynomial ℝ) E =
      E * (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ H)) := by
    dsimp only [E]
    rw [PowerSeries.derivative_subst hg, PowerSeries.derivative_exp]
    congr 1
    rw [derivative_mul, PowerSeries.derivative_C, mul_zero, add_zero, derivative_map_C]
  rw [derivative_mul, hE, derivative_map_C]
  simp only [map_mul]
  ring

-- ============================================================
-- Part 2: Degree and monicity of shefferPoly
-- ============================================================

private lemma coeff_pow_eq_zero_of_lt {H : PowerSeries ℝ}
    (hH0 : PowerSeries.constantCoeff H = 0) :
    ∀ k n : ℕ, n < k → PowerSeries.coeff n (H ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    by_cases hj : ij.2 = 0
    · rw [hj, PowerSeries.coeff_zero_eq_constantCoeff, hH0, mul_zero]
    · have hi : ij.1 < k := by omega
      rw [ih ij.1 hi, zero_mul]

private lemma coeff_pow_self {H : PowerSeries ℝ}
    (hH0 : PowerSeries.constantCoeff H = 0) :
    ∀ k : ℕ, PowerSeries.coeff k (H ^ k) = (PowerSeries.coeff 1 H) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (k, 1)]
    · rw [ih]
    · intro ij hij hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      by_cases hj : ij.2 = 0
      · rw [hj, PowerSeries.coeff_zero_eq_constantCoeff, hH0, mul_zero]
      · have hi : ij.1 < k := by
          have : ij.2 ≠ 1 := by
            intro h1
            apply hne
            ext <;> omega
          omega
        rw [coeff_pow_eq_zero_of_lt hH0 k ij.1 hi, zero_mul]
    · intro hmem
      exfalso
      apply hmem
      simp [Finset.HasAntidiagonal.mem_antidiagonal]

private lemma coeff_exp_subst_eq {H : PowerSeries ℝ}
    (hH0 : PowerSeries.constantCoeff H = 0) (n : ℕ) :
    PowerSeries.coeff n
      ((PowerSeries.exp (Polynomial ℝ)).subst
        (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H)) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((Nat.factorial k : ℝ)⁻¹ * PowerSeries.coeff n (H ^ k)) *
          Polynomial.X ^ k := by
  have hg := hasSubst_CX_mul_map_H hH0
  rw [PowerSeries.coeff_subst' hg]
  have hterm : ∀ k : ℕ,
      PowerSeries.coeff k (PowerSeries.exp (Polynomial ℝ)) •
        PowerSeries.coeff n ((PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H) ^ k) =
      Polynomial.C ((Nat.factorial k : ℝ)⁻¹ * PowerSeries.coeff n (H ^ k)) *
        Polynomial.X ^ k := by
    intro k
    rw [smul_eq_mul, PowerSeries.coeff_exp, mul_pow, ← map_pow, ← map_pow,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_map]
    have hq : algebraMap ℚ (Polynomial ℝ) (1 / (Nat.factorial k : ℚ)) =
        Polynomial.C ((Nat.factorial k : ℝ)⁻¹) := by
      have : algebraMap ℚ (Polynomial ℝ) = Polynomial.C.comp (algebraMap ℚ ℝ) := rfl
      rw [this, RingHom.comp_apply]
      congr 1
      simp [one_div]
    rw [hq, map_mul]
    ring
  simp_rw [hterm]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  intro k hk
  simp only [Function.mem_support, ne_eq] at hk
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hlt
  push_neg at hlt
  apply hk
  rw [coeff_pow_eq_zero_of_lt hH0 k n (by omega)]
  simp

private lemma coeff_exp_subst_poly_coeff_gt {H : PowerSeries ℝ}
    (hH0 : PowerSeries.constantCoeff H = 0) (n m : ℕ) (hm : n < m) :
    (PowerSeries.coeff n
      ((PowerSeries.exp (Polynomial ℝ)).subst
        (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H))).coeff m = 0 := by
  rw [coeff_exp_subst_eq hH0 n, Polynomial.finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro k hk
  rw [Finset.mem_range] at hk
  rw [Polynomial.coeff_C_mul_X_pow]
  rw [if_neg (by omega)]

private lemma coeff_exp_subst_poly_coeff_self {H : PowerSeries ℝ}
    (hH0 : PowerSeries.constantCoeff H = 0) (hH1 : PowerSeries.coeff 1 H = 1) (n : ℕ) :
    (PowerSeries.coeff n
      ((PowerSeries.exp (Polynomial ℝ)).subst
        (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H))).coeff n =
      (Nat.factorial n : ℝ)⁻¹ := by
  rw [coeff_exp_subst_eq hH0 n, Polynomial.finset_sum_coeff]
  rw [Finset.sum_eq_single n]
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl, coeff_pow_self hH0 n, hH1, one_pow, mul_one]
  · intro k hk hne
    rw [Polynomial.coeff_C_mul_X_pow, if_neg hne.symm]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_range.mpr (Nat.lt_succ_self n))

private lemma coeff_shefferSeries_poly_coeff_gt {A H : PowerSeries ℝ}
    (hH0 : PowerSeries.constantCoeff H = 0) (n m : ℕ) (hm : n < m) :
    (PowerSeries.coeff n (shefferSeries A H)).coeff m = 0 := by
  unfold shefferSeries
  rw [PowerSeries.coeff_mul, Polynomial.finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro ij hij
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rw [PowerSeries.coeff_map, Polynomial.coeff_C_mul]
  rw [coeff_exp_subst_poly_coeff_gt hH0 ij.2 m (by omega), mul_zero]

private lemma coeff_shefferSeries_poly_coeff_self {A H : PowerSeries ℝ}
    (hA0 : PowerSeries.constantCoeff A = 1)
    (hH0 : PowerSeries.constantCoeff H = 0)
    (hH1 : PowerSeries.coeff 1 H = 1) (n : ℕ) :
    (PowerSeries.coeff n (shefferSeries A H)).coeff n = (Nat.factorial n : ℝ)⁻¹ := by
  unfold shefferSeries
  rw [PowerSeries.coeff_mul, Polynomial.finset_sum_coeff]
  rw [Finset.sum_eq_single (0, n)]
  · rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, hA0,
      Polynomial.coeff_C_mul, one_mul, coeff_exp_subst_poly_coeff_self hH0 hH1 n]
  · intro ij hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hj : ij.2 < n := by
      have : ij.1 ≠ 0 := by
        intro h0
        apply hne
        ext <;> omega
      omega
    rw [PowerSeries.coeff_map, Polynomial.coeff_C_mul,
      coeff_exp_subst_poly_coeff_gt hH0 ij.2 n hj, mul_zero]
  · intro hmem
    exfalso
    apply hmem
    simp [Finset.mem_antidiagonal]

private lemma shefferPoly_zero {A H : PowerSeries ℝ}
    (hA0 : PowerSeries.constantCoeff A = 1)
    (hH0 : PowerSeries.constantCoeff H = 0) :
    shefferPoly A H 0 = 1 := by
  unfold shefferPoly shefferSeries
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, constantCoeff_map_C,
    hA0, map_one, one_mul, constantCoeff_exp_subst hH0]
  simp

private lemma shefferPoly_monic_and_natDegree {A H : PowerSeries ℝ}
    (hA0 : PowerSeries.constantCoeff A = 1)
    (hH0 : PowerSeries.constantCoeff H = 0)
    (hH1 : PowerSeries.coeff 1 H = 1) (n : ℕ) :
    (shefferPoly A H n).Monic ∧ (shefferPoly A H n).natDegree = n := by
  have hgt : ∀ m, n < m → (shefferPoly A H n).coeff m = 0 := by
    intro m hm
    unfold shefferPoly
    rw [Polynomial.coeff_smul, smul_eq_mul, coeff_shefferSeries_poly_coeff_gt hH0 n m hm, mul_zero]
  have hself : (shefferPoly A H n).coeff n = 1 := by
    unfold shefferPoly
    rw [Polynomial.coeff_smul, smul_eq_mul, coeff_shefferSeries_poly_coeff_self hA0 hH0 hH1 n]
    have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    exact mul_inv_cancel₀ hfac
  have hdeg : (shefferPoly A H n).natDegree = n := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt
    · rw [hself]; exact one_ne_zero
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hdeg, hself]

-- ============================================================
-- Part 3: Three-term recurrence <-> ShefferODE
-- ============================================================

private lemma coeff_derivative_eq (F : PowerSeries (Polynomial ℝ)) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.derivative (Polynomial ℝ) F) =
      ((n + 1 : ℕ) : ℝ) • PowerSeries.coeff (n + 1) F := by
  rw [PowerSeries.coeff_derivative, Algebra.smul_def, Polynomial.algebraMap_eq]
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, map_natCast]
  ring

private lemma coeff_X_mul_eq {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * f) = if n = 0 then 0 else PowerSeries.coeff (n - 1) f := by
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n => simp [PowerSeries.coeff_succ_X_mul]

private lemma coeff_X_sq_mul_eq {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ 2 * f) =
      if n < 2 then 0 else PowerSeries.coeff (n - 2) f := by
  rw [pow_two, mul_assoc]
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    cases n with
    | zero => simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff]
    | succ n => simp [PowerSeries.coeff_succ_X_mul]

private lemma shefferSeries_ode_of_ShefferODE {A H : PowerSeries ℝ} {d f g h : ℝ}
    (hH0 : PowerSeries.constantCoeff H = 0)
    (hODE : ShefferODE A H d f g h) :
    PowerSeries.map Polynomial.C (1 + PowerSeries.C d * PowerSeries.X + PowerSeries.C g * PowerSeries.X ^ 2) *
        PowerSeries.derivative (Polynomial ℝ) (shefferSeries A H) =
      (PowerSeries.C Polynomial.X -
        PowerSeries.C (Polynomial.C f) -
        PowerSeries.C (Polynomial.C (g + h)) * PowerSeries.X) *
        shefferSeries A H := by
  rcases hODE with ⟨hH_ode, hA_ode⟩
  rw [derivative_shefferSeries hH0]
  unfold shefferSeries
  set D : PowerSeries ℝ := 1 + PowerSeries.C d * PowerSeries.X + PowerSeries.C g * PowerSeries.X ^ 2
  set E := (PowerSeries.exp (Polynomial ℝ)).subst
    (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H)
  have h1 : PowerSeries.map Polynomial.C D *
      PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ A) =
      PowerSeries.map Polynomial.C ((-PowerSeries.C f - PowerSeries.C (g + h) * PowerSeries.X) * A) := by
    rw [← map_mul, hA_ode]
  have h2 : PowerSeries.map Polynomial.C D *
      PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ H * A) =
      PowerSeries.map Polynomial.C A := by
    rw [← map_mul, ← mul_assoc, hH_ode, one_mul]
  calc PowerSeries.map Polynomial.C D *
        ((PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ A) +
          PowerSeries.C Polynomial.X *
            PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ H * A)) * E)
      = (PowerSeries.map Polynomial.C D * PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ A) +
          PowerSeries.C Polynomial.X *
            (PowerSeries.map Polynomial.C D *
              PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ H * A))) * E := by ring
    _ = (PowerSeries.map Polynomial.C ((-PowerSeries.C f - PowerSeries.C (g + h) * PowerSeries.X) * A) +
          PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C A) * E := by rw [h1, h2]
    _ = (PowerSeries.C Polynomial.X - PowerSeries.C (Polynomial.C f) -
          PowerSeries.C (Polynomial.C (g + h)) * PowerSeries.X) *
          (PowerSeries.map Polynomial.C A * E) := by
        simp only [map_mul, map_sub, map_neg, PowerSeries.map_C, PowerSeries.map_X]
        ring

private lemma isThreeTermRec_of_ode {A H : PowerSeries ℝ} {d f g h : ℝ}
    {c lam : ℕ → ℝ}
    (hA0 : PowerSeries.constantCoeff A = 1)
    (hH0 : PowerSeries.constantCoeff H = 0)
    (hc : ∀ n : ℕ, c n = d * (n : ℝ) + f)
    (hlam : ∀ n ≥ 1, lam n = (n : ℝ) * (g * (n : ℝ) + h))
    (hODE : ShefferODE A H d f g h) :
    IsThreeTermRec (shefferPoly A H) c lam := by
  have hF := shefferSeries_ode_of_ShefferODE hH0 hODE
  set F := shefferSeries A H
  have hcoeff : ∀ n : ℕ,
      ((n + 1 : ℕ) : ℝ) • PowerSeries.coeff (n + 1) F +
        Polynomial.C (d * (n : ℝ)) * PowerSeries.coeff n F +
        (if n = 0 then 0 else Polynomial.C (g * ((n - 1 : ℕ) : ℝ)) * PowerSeries.coeff (n - 1) F) =
      (Polynomial.X - Polynomial.C f) * PowerSeries.coeff n F -
        (if n = 0 then 0 else Polynomial.C (g + h) * PowerSeries.coeff (n - 1) F) := by
    intro n
    set gh := g + h
    have hn := congr_arg (PowerSeries.coeff n) hF
    simp only [map_add, map_one, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X,
      add_mul, one_mul, sub_mul, map_sub, PowerSeries.coeff_C_mul] at hn
    rw [mul_assoc (PowerSeries.C (Polynomial.C d)),
      mul_assoc (PowerSeries.C (Polynomial.C g)),
      mul_assoc (PowerSeries.C (Polynomial.C gh))] at hn
    simp only [PowerSeries.coeff_C_mul] at hn
    rw [coeff_X_mul_eq, coeff_X_sq_mul_eq, coeff_X_mul_eq] at hn
    simp only [coeff_derivative_eq] at hn
    have hterm1 : (if n = 0 then 0 else (((n - 1 + 1 : ℕ) : ℝ) • PowerSeries.coeff (n - 1 + 1) F)) =
        ((n : ℝ) • PowerSeries.coeff n F) := by
      cases n <;> simp
    have hterm2 : (if n < 2 then 0 else (((n - 2 + 1 : ℕ) : ℝ) • PowerSeries.coeff (n - 2 + 1) F)) =
        (if n = 0 then 0 else (((n - 1 : ℕ) : ℝ) • PowerSeries.coeff (n - 1) F)) := by
      rcases n with _ | _ | k <;> simp
    rw [hterm1, hterm2] at hn
    have hC1 : Polynomial.C d * ((n : ℝ) • PowerSeries.coeff n F) =
        Polynomial.C (d * (n : ℝ)) * PowerSeries.coeff n F := by
      rw [Algebra.smul_def, Polynomial.algebraMap_eq]
      simp only [map_mul]; ring
    have hC2 : Polynomial.C g *
        (if n = 0 then 0 else (((n - 1 : ℕ) : ℝ) • PowerSeries.coeff (n - 1) F)) =
        if n = 0 then 0 else Polynomial.C (g * ((n - 1 : ℕ) : ℝ)) * PowerSeries.coeff (n - 1) F := by
      split_ifs
      · simp
      · rw [Algebra.smul_def, Polynomial.algebraMap_eq]
        simp only [map_mul]; ring
    have hC3 : Polynomial.C (g + h) * (if n = 0 then 0 else PowerSeries.coeff (n - 1) F) =
        if n = 0 then 0 else Polynomial.C (g + h) * PowerSeries.coeff (n - 1) F := by
      split_ifs <;> simp
    rw [hC1, hC2, hC3] at hn
    calc ((n + 1 : ℕ) : ℝ) • PowerSeries.coeff (n + 1) F +
          Polynomial.C (d * (n : ℝ)) * PowerSeries.coeff n F +
          (if n = 0 then 0 else Polynomial.C (g * ((n - 1 : ℕ) : ℝ)) * PowerSeries.coeff (n - 1) F)
        = Polynomial.X * PowerSeries.coeff n F - Polynomial.C f * PowerSeries.coeff n F -
          (if n = 0 then 0 else Polynomial.C (g + h) * PowerSeries.coeff (n - 1) F) := hn
      _ = (Polynomial.X - Polynomial.C f) * PowerSeries.coeff n F -
          (if n = 0 then 0 else Polynomial.C (g + h) * PowerSeries.coeff (n - 1) F) := by ring
  refine ⟨shefferPoly_zero hA0 hH0, ?_, ?_⟩
  · have h0 := hcoeff 0
    simp only [Nat.zero_add, Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero, ↓reduceIte,
      sub_zero, Nat.cast_one, one_smul] at h0
    have hF0 : PowerSeries.coeff 0 F = 1 := by
      have := shefferPoly_zero hA0 hH0
      unfold shefferPoly at this
      simpa using this
    unfold shefferPoly
    simp only [Nat.factorial_one, Nat.cast_one, one_smul, hc 0, Nat.cast_zero, mul_zero, zero_add]
    change PowerSeries.coeff 1 F = Polynomial.X - Polynomial.C f
    rw [h0, hF0, mul_one]
  · intro n hn
    have h1 := hcoeff n
    have hn0 : n ≠ 0 := by omega
    simp only [hn0, ↓reduceIte] at h1
    have h2 : ((n + 1 : ℕ) : ℝ) • PowerSeries.coeff (n + 1) F =
        (Polynomial.X - Polynomial.C (d * (n : ℝ) + f)) * PowerSeries.coeff n F -
          Polynomial.C (g * (n : ℝ) + h) * PowerSeries.coeff (n - 1) F := by
      have hgn : g * ((n - 1 : ℕ) : ℝ) + (g + h) = g * (n : ℝ) + h := by
        have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hn
        rw [this]; ring
      have hsub : Polynomial.C (d * (n : ℝ) + f) = Polynomial.C (d * (n : ℝ)) + Polynomial.C f :=
        map_add _ _ _
      have hsub2 : Polynomial.C (g * (n : ℝ) + h) =
          Polynomial.C (g * ((n - 1 : ℕ) : ℝ)) + Polynomial.C (g + h) := by
        rw [← map_add, hgn]
      rw [hsub, hsub2]
      calc ((n + 1 : ℕ) : ℝ) • PowerSeries.coeff (n + 1) F
          = ((Polynomial.X - Polynomial.C f) * PowerSeries.coeff n F -
              Polynomial.C (g + h) * PowerSeries.coeff (n - 1) F) -
              Polynomial.C (d * (n : ℝ)) * PowerSeries.coeff n F -
              Polynomial.C (g * ((n - 1 : ℕ) : ℝ)) * PowerSeries.coeff (n - 1) F := by
            rw [← h1]; ring
        _ = (Polynomial.X - (Polynomial.C (d * (n : ℝ)) + Polynomial.C f)) * PowerSeries.coeff n F -
              (Polynomial.C (g * ((n - 1 : ℕ) : ℝ)) + Polynomial.C (g + h)) *
                PowerSeries.coeff (n - 1) F := by ring
    have h3 := congr_arg ((Nat.factorial n : ℝ) • ·) h2
    unfold shefferPoly
    rw [hc n, hlam n hn]
    have hfac1 : (Nat.factorial (n + 1) : ℝ) = (Nat.factorial n : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac2 : (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by
      have := Nat.mul_factorial_pred (by omega : n ≠ 0)
      exact_mod_cast this.symm
    rw [hfac1, mul_smul, h3, hfac2]
    dsimp only [F]
    simp only [Algebra.smul_def, Polynomial.algebraMap_eq, map_mul]
    ring

private lemma ode_of_isThreeTermRec_formulas {A H : PowerSeries ℝ} {d f g h : ℝ}
    {c lam : ℕ → ℝ}
    (hA0 : PowerSeries.constantCoeff A = 1)
    (hH0 : PowerSeries.constantCoeff H = 0)
    (hRec : IsThreeTermRec (shefferPoly A H) c lam)
    (hc : ∀ n : ℕ, c n = d * (n : ℝ) + f)
    (hlam : ∀ n ≥ 1, lam n = (n : ℝ) * (g * (n : ℝ) + h)) :
    ShefferODE A H d f g h := by
  set F := shefferSeries A H
  set D : PowerSeries ℝ := 1 + PowerSeries.C d * PowerSeries.X + PowerSeries.C g * PowerSeries.X ^ 2
  set E := (PowerSeries.exp (Polynomial ℝ)).subst
    (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H)
  have hF_ode : PowerSeries.map Polynomial.C D * PowerSeries.derivative (Polynomial ℝ) F =
      (PowerSeries.C Polynomial.X - PowerSeries.C (Polynomial.C f) -
        PowerSeries.C (Polynomial.C (g + h)) * PowerSeries.X) * F := by
    set gh := g + h
    have hD : PowerSeries.map Polynomial.C D =
        1 + PowerSeries.C (Polynomial.C d) * PowerSeries.X +
          PowerSeries.C (Polynomial.C g) * PowerSeries.X ^ 2 := by
      simp [D]
    rw [hD]
    refine PowerSeries.ext fun n => ?_
    simp only [add_mul, one_mul, sub_mul, map_add, map_sub]
    rw [mul_assoc (PowerSeries.C (Polynomial.C d)),
      mul_assoc (PowerSeries.C (Polynomial.C g)),
      mul_assoc (PowerSeries.C (Polynomial.C gh))]
    simp only [PowerSeries.coeff_C_mul]
    rw [coeff_X_mul_eq, coeff_X_sq_mul_eq, coeff_X_mul_eq]
    simp only [coeff_derivative_eq]
    rcases n with _ | k
    · simp only [↓reduceIte, mul_zero, add_zero, zero_lt_two, sub_zero, Nat.zero_add,
        Nat.cast_one, one_smul]
      have h1 := hRec.2.1
      unfold shefferPoly at h1
      simp only [Nat.factorial_one, Nat.cast_one, one_smul, hc 0, Nat.cast_zero, mul_zero,
        zero_add] at h1
      have hF0 : PowerSeries.coeff 0 F = 1 := by
        have := hRec.1
        unfold shefferPoly at this
        simpa using this
      rw [h1, hF0]; ring
    · have hk1 : k + 1 ≥ 1 := by omega
      have hrec := hRec.2.2 (k + 1) hk1
      unfold shefferPoly at hrec
      rw [hc (k + 1), hlam (k + 1) hk1] at hrec
      have hfac1 : (Nat.factorial (k + 1 + 1) : ℝ) =
          (Nat.factorial (k + 1) : ℝ) * ((k + 1 + 1 : ℕ) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac2 : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac_ne : (Nat.factorial (k + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
      have hQ : ((k + 1 + 1 : ℕ) : ℝ) • PowerSeries.coeff (k + 1 + 1) F =
          (Polynomial.X - Polynomial.C (d * ((k + 1 : ℕ) : ℝ) + f)) *
            PowerSeries.coeff (k + 1) F -
          Polynomial.C (g * ((k + 1 : ℕ) : ℝ) + h) * PowerSeries.coeff k F := by
        apply smul_right_injective (Polynomial ℝ) hfac_ne
        dsimp only
        rw [← mul_smul, ← hfac1, hrec, hfac2]
        dsimp only [F]
        simp only [Nat.add_sub_cancel, Algebra.smul_def, Polynomial.algebraMap_eq, map_mul]
        ring
      rw [hQ]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hterm1 : Polynomial.C d * (((k + 1 : ℕ) : ℝ) • PowerSeries.coeff (k + 1) F) =
          Polynomial.C (d * ((k + 1 : ℕ) : ℝ)) * PowerSeries.coeff (k + 1) F := by
        rw [Algebra.smul_def, Polynomial.algebraMap_eq]
        simp only [map_mul]; ring
      have hterm2 : Polynomial.C g *
          (if k + 1 < 2 then 0 else ((k + 1 - 2 + 1 : ℕ) : ℝ) • PowerSeries.coeff (k + 1 - 2 + 1) F) =
          Polynomial.C (g * (k : ℝ)) * PowerSeries.coeff k F := by
        cases k with
        | zero => simp
        | succ m =>
          rw [if_neg (by omega)]
          have h1 : m + 1 + 1 - 2 + 1 = m + 1 := by omega
          rw [h1, Algebra.smul_def, Polynomial.algebraMap_eq]
          simp only [map_mul]; ring
      rw [hterm1, hterm2]
      have hgn : g * ((k + 1 : ℕ) : ℝ) + h = g * (k : ℝ) + (g + h) := by push_cast; ring
      rw [hgn]
      dsimp only [gh]
      simp only [map_add]
      ring
  rw [derivative_shefferSeries hH0] at hF_ode
  unfold F shefferSeries at hF_ode
  have hcancel : PowerSeries.map Polynomial.C D *
      (PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ A) +
        PowerSeries.C Polynomial.X *
          PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ H * A)) =
      (PowerSeries.C Polynomial.X - PowerSeries.C (Polynomial.C f) -
        PowerSeries.C (Polynomial.C (g + h)) * PowerSeries.X) *
        PowerSeries.map Polynomial.C A := by
    have hE := isUnit_exp_subst hH0
    apply hE.mul_right_cancel
    rw [mul_assoc, hF_ode, mul_assoc]
  have hpoly : PowerSeries.map Polynomial.C (D * PowerSeries.derivative ℝ A) +
      PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C (D * (PowerSeries.derivative ℝ H * A)) =
      PowerSeries.map Polynomial.C ((-PowerSeries.C f - PowerSeries.C (g + h) * PowerSeries.X) * A) +
      PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C A := by
    calc PowerSeries.map Polynomial.C (D * PowerSeries.derivative ℝ A) +
          PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C (D * (PowerSeries.derivative ℝ H * A))
        = PowerSeries.map Polynomial.C D *
            (PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ A) +
              PowerSeries.C Polynomial.X *
                PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ H * A)) := by
          simp only [map_mul]; ring
      _ = (PowerSeries.C Polynomial.X - PowerSeries.C (Polynomial.C f) -
            PowerSeries.C (Polynomial.C (g + h)) * PowerSeries.X) *
            PowerSeries.map Polynomial.C A := hcancel
      _ = PowerSeries.map Polynomial.C ((-PowerSeries.C f - PowerSeries.C (g + h) * PowerSeries.X) * A) +
            PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C A := by
          simp only [map_mul, map_sub, map_neg, PowerSeries.map_C, PowerSeries.map_X]; ring
  constructor
  · have hHA : D * (PowerSeries.derivative ℝ H * A) = A := by
      ext n
      have hn := congr_arg (fun s => (PowerSeries.coeff n s).coeff 1) hpoly
      simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
        Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_mul] at hn
      simpa using hn
    have hA_unit := isUnit_of_constantCoeff_eq_one hA0
    apply hA_unit.mul_right_cancel
    rw [mul_assoc, hHA, one_mul]
  · ext n
    have hn := congr_arg (fun s => (PowerSeries.coeff n s).coeff 0) hpoly
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
      Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_mul_zero] at hn
    simpa using hn

private lemma formulas_of_isThreeTermRec {A H : PowerSeries ℝ} {c lam : ℕ → ℝ}
    (hA0 : PowerSeries.constantCoeff A = 1)
    (hH0 : PowerSeries.constantCoeff H = 0)
    (hH1 : PowerSeries.coeff 1 H = 1)
    (hRec : IsThreeTermRec (shefferPoly A H) c lam) :
    let a₁ := PowerSeries.coeff 1 A
    let a₂ := PowerSeries.coeff 2 A
    let h₂ := PowerSeries.coeff 2 H
    let h₃ := PowerSeries.coeff 3 H
    let d := -2 * h₂
    let f := -a₁
    let g := 4 * h₂ ^ 2 - 3 * h₃
    let h := a₁ ^ 2 + 2 * a₁ * h₂ - 2 * a₂ - 4 * h₂ ^ 2 + 3 * h₃
    (∀ n : ℕ, c n = d * (n : ℝ) + f) ∧
    (∀ n ≥ 1, lam n = (n : ℝ) * (g * (n : ℝ) + h)) := by
  dsimp only
  set F := shefferSeries A H
  set Q : ℕ → Polynomial ℝ := fun n => PowerSeries.coeff n F
  set mu : ℕ → ℝ := fun n => if n = 0 then 0 else lam n / (n : ℝ)
  have hQ0 : Q 0 = 1 := by
    have := hRec.1
    unfold shefferPoly at this
    simpa [Q, F] using this
  have hQrec : ∀ m : ℕ,
      Polynomial.X * Q m =
        ((m + 1 : ℕ) : ℝ) • Q (m + 1) +
        Polynomial.C (c m) * Q m +
        Polynomial.C (mu m) * Q (m - 1) := by
    intro m
    rcases m with _ | k
    · have h1 := hRec.2.1
      unfold shefferPoly at h1
      simp only [Nat.factorial_one, Nat.cast_one, one_smul] at h1
      simp only [mu, ↓reduceIte, map_zero, zero_mul, add_zero, Nat.zero_add, Nat.cast_one,
        one_smul, hQ0, mul_one]
      rw [show Q 1 = Polynomial.X - Polynomial.C (c 0) from h1]
      ring
    · have hrec := hRec.2.2 (k + 1) (by omega)
      unfold shefferPoly at hrec
      have hfac1 : (Nat.factorial (k + 1 + 1) : ℝ) =
          (Nat.factorial (k + 1) : ℝ) * ((k + 1 + 1 : ℕ) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac2 : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac_ne : (Nat.factorial (k + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
      have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hQ1 : ((k + 1 + 1 : ℕ) : ℝ) • Q (k + 1 + 1) =
          (Polynomial.X - Polynomial.C (c (k + 1))) * Q (k + 1) -
          Polynomial.C (lam (k + 1) / ((k + 1 : ℕ) : ℝ)) * Q k := by
        apply smul_right_injective (Polynomial ℝ) hfac_ne
        dsimp only
        rw [← mul_smul, ← hfac1]
        change (Nat.factorial (k + 1 + 1) : ℝ) • Q (k + 1 + 1) = _
        rw [hrec, hfac2]
        dsimp only [Q, F]
        simp only [Nat.add_sub_cancel, Algebra.smul_def, Polynomial.algebraMap_eq, map_mul]
        have hlam_eq : lam (k + 1) = ((k + 1 : ℕ) : ℝ) * (lam (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
          field_simp [hk_ne]
        conv_lhs => rw [hlam_eq, map_mul]
        ring
      simp only [mu, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [hQ1]; ring
  have hA_unit := isUnit_of_constantCoeff_eq_one hA0
  set Ainv : PowerSeries ℝ := ↑(hA_unit.unit⁻¹)
  have hAinv_mul : Ainv * A = 1 := Units.inv_mul hA_unit.unit
  set U : PowerSeries ℝ := PowerSeries.derivative ℝ A * Ainv
  set V : PowerSeries ℝ := PowerSeries.derivative ℝ H
  have hUA : U * A = PowerSeries.derivative ℝ A := by
    dsimp only [U]
    rw [mul_assoc, hAinv_mul, mul_one]
  have hdF : PowerSeries.derivative (Polynomial ℝ) F =
      (PowerSeries.map Polynomial.C U + PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C V) * F := by
    dsimp only [F]
    rw [derivative_shefferSeries hH0]
    unfold shefferSeries
    have h1 : PowerSeries.map Polynomial.C U * PowerSeries.map Polynomial.C A =
        PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ A) := by
      rw [← map_mul, hUA]
    calc (PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ A) +
            PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C (V * A)) *
          ((PowerSeries.exp (Polynomial ℝ)).subst
            (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H))
        = (PowerSeries.map Polynomial.C U * PowerSeries.map Polynomial.C A +
            PowerSeries.C Polynomial.X *
              (PowerSeries.map Polynomial.C V * PowerSeries.map Polynomial.C A)) *
          ((PowerSeries.exp (Polynomial ℝ)).subst
            (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H)) := by
          rw [h1, map_mul]
      _ = (PowerSeries.map Polynomial.C U + PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C V) *
          (PowerSeries.map Polynomial.C A *
            ((PowerSeries.exp (Polynomial ℝ)).subst
              (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H))) := by ring
  set α : ℕ → ℝ := fun k => PowerSeries.coeff k U
  set β : ℕ → ℝ := fun k => PowerSeries.coeff k V
  have hβ0 : β 0 = 1 := by
    simp [β, V, PowerSeries.coeff_derivative, hH1]
  have hβ1 : β 1 = 2 * PowerSeries.coeff 2 H := by
    simp [β, V, PowerSeries.coeff_derivative]; ring
  have hβ2 : β 2 = 3 * PowerSeries.coeff 3 H := by
    simp [β, V, PowerSeries.coeff_derivative]; ring
  have hα0 : α 0 = PowerSeries.coeff 1 A := by
    have h0 := congr_arg (PowerSeries.coeff 0) hUA
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h0
    simp only [Finset.range_one, Finset.sum_singleton, tsub_zero,
      PowerSeries.coeff_zero_eq_constantCoeff, hA0, mul_one,
      PowerSeries.coeff_derivative, Nat.zero_add] at h0
    simpa [α, ← PowerSeries.coeff_zero_eq_constantCoeff] using h0
  have hα1 : α 1 = 2 * PowerSeries.coeff 2 A - (PowerSeries.coeff 1 A) ^ 2 := by
    have h1 := congr_arg (PowerSeries.coeff 1) hUA
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      tsub_zero, tsub_self, PowerSeries.coeff_zero_eq_constantCoeff, hA0, mul_one,
      PowerSeries.coeff_derivative] at h1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff] at h1
    simp only [Nat.cast_one] at h1
    change α 0 * PowerSeries.coeff 1 A + α 1 = PowerSeries.coeff 2 A * (1 + 1) at h1
    rw [hα0] at h1
    linarith
  -- Coefficient identity for each n
  have hkey : ∀ n : ℕ,
      -Polynomial.C (c n) * Q n - Polynomial.C (mu n) * Q (n - 1) =
      (∑ k ∈ Finset.range (n + 1), Polynomial.C (α k) * Q (n - k)) +
      (∑ k ∈ Finset.Ico 1 (n + 1),
        Polynomial.C (β k) *
          (((n - k + 1 : ℕ) : ℝ) • Q (n - k + 1) +
           Polynomial.C (c (n - k)) * Q (n - k) +
           Polynomial.C (mu (n - k)) * Q (n - k - 1))) := by
    intro n
    have hn := congr_arg (PowerSeries.coeff n) hdF
    rw [add_mul, map_add, coeff_derivative_eq, PowerSeries.coeff_mul,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul] at hn
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hn
    simp only [PowerSeries.coeff_map] at hn
    have hLHS : ((n + 1 : ℕ) : ℝ) • Q (n + 1) =
        Polynomial.X * Q n - Polynomial.C (c n) * Q n - Polynomial.C (mu n) * Q (n - 1) := by
      rw [hQrec n]; ring
    have hsum_split :
        Polynomial.X * (∑ k ∈ Finset.range (n + 1), Polynomial.C (β k) * Q (n - k)) =
        Polynomial.X * Q n +
        ∑ k ∈ Finset.Ico 1 (n + 1),
          Polynomial.C (β k) * (Polynomial.X * Q (n - k)) := by
      rw [Finset.mul_sum]
      have h0mem : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ n)
      rw [← Finset.add_sum_erase _ _ h0mem]
      congr 1
      · simp [hβ0]
      · have herase : (Finset.range (n + 1)).erase 0 = Finset.Ico 1 (n + 1) := by
          ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
        rw [herase]
        apply Finset.sum_congr rfl
        intro k _
        ring
    change ((n + 1 : ℕ) : ℝ) • Q (n + 1) =
      (∑ k ∈ Finset.range (n + 1), Polynomial.C (α k) * Q (n - k)) +
      Polynomial.X * (∑ k ∈ Finset.range (n + 1), Polynomial.C (β k) * Q (n - k)) at hn
    rw [hLHS, hsum_split] at hn
    have hcancel : -Polynomial.C (c n) * Q n - Polynomial.C (mu n) * Q (n - 1) =
        (∑ k ∈ Finset.range (n + 1), Polynomial.C (α k) * Q (n - k)) +
        ∑ k ∈ Finset.Ico 1 (n + 1), Polynomial.C (β k) * (Polynomial.X * Q (n - k)) := by
      have : Polynomial.X * Q n + (-Polynomial.C (c n) * Q n - Polynomial.C (mu n) * Q (n - 1)) =
          Polynomial.X * Q n +
          ((∑ k ∈ Finset.range (n + 1), Polynomial.C (α k) * Q (n - k)) +
           ∑ k ∈ Finset.Ico 1 (n + 1), Polynomial.C (β k) * (Polynomial.X * Q (n - k))) := by
        calc Polynomial.X * Q n + (-Polynomial.C (c n) * Q n - Polynomial.C (mu n) * Q (n - 1))
            = Polynomial.X * Q n - Polynomial.C (c n) * Q n - Polynomial.C (mu n) * Q (n - 1) := by ring
          _ = (∑ k ∈ Finset.range (n + 1), Polynomial.C (α k) * Q (n - k)) +
              (Polynomial.X * Q n + ∑ k ∈ Finset.Ico 1 (n + 1), Polynomial.C (β k) * (Polynomial.X * Q (n - k))) := hn
          _ = _ := by ring
      exact add_left_cancel this
    rw [hcancel]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [hQrec (n - k)]
  have hQ_gt : ∀ m r : ℕ, m < r → (Q m).coeff r = 0 :=
    fun m r hr => coeff_shefferSeries_poly_coeff_gt hH0 m r hr
  have hQ_self : ∀ m : ℕ, (Q m).coeff m = (Nat.factorial m : ℝ)⁻¹ :=
    fun m => coeff_shefferSeries_poly_coeff_self hA0 hH0 hH1 m
  -- Step 1: Extract c n = -2 * h₂ * n + (-a₁) by taking coeff n of hkey n
  have hc_eq : ∀ n : ℕ, c n = -2 * PowerSeries.coeff 2 H * (n : ℝ) + -PowerSeries.coeff 1 A := by
    intro n
    have hn := congr_arg (fun p : Polynomial ℝ => p.coeff n) (hkey n)
    simp only [neg_mul, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_neg,
      Polynomial.coeff_C_mul, Polynomial.finset_sum_coeff, Polynomial.coeff_smul,
      smul_eq_mul] at hn
    -- Simplify LHS
    have hmu_term : mu n * (Q (n - 1)).coeff n = 0 := by
      cases n with
      | zero => simp [mu]
      | succ k => rw [Nat.add_sub_cancel, hQ_gt k (k + 1) (Nat.lt_succ_self k), mul_zero]
    rw [hmu_term, sub_zero, hQ_self n] at hn
    -- Simplify first sum on RHS: only k = 0 survives
    have hsum1 : (∑ k ∈ Finset.range (n + 1), α k * (Q (n - k)).coeff n) =
        α 0 * (Nat.factorial n : ℝ)⁻¹ := by
      rw [Finset.sum_eq_single 0]
      · rw [tsub_zero, hQ_self n]
      · intro k hk hne
        rw [Finset.mem_range] at hk
        rw [hQ_gt (n - k) n (by omega), mul_zero]
      · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (Nat.zero_lt_succ n))
    -- Simplify second sum on RHS: only k = 1 (when n >= 1) survives
    have hsum2 : (∑ k ∈ Finset.Ico 1 (n + 1),
        β k * (↑(n - k + 1) * (Q (n - k + 1)).coeff n +
               c (n - k) * (Q (n - k)).coeff n +
               mu (n - k) * (Q (n - k - 1)).coeff n)) =
        β 1 * (n : ℝ) * (Nat.factorial n : ℝ)⁻¹ := by
      rcases n with _ | m
      · simp
      · rw [Finset.sum_eq_single 1]
        · have h1 : m + 1 - 1 + 1 = m + 1 := by omega
          have h2 : m + 1 - 1 = m := by omega
          rw [h1, h2, hQ_self (m + 1), hQ_gt m (m + 1) (by omega),
            hQ_gt (m - 1) (m + 1) (by omega)]
          ring
        · intro k hk hne
          rw [Finset.mem_Ico] at hk
          rw [hQ_gt (m + 1 - k + 1) (m + 1) (by omega),
            hQ_gt (m + 1 - k) (m + 1) (by omega),
            hQ_gt (m + 1 - k - 1) (m + 1) (by omega)]
          ring
        · intro hmem; exfalso; apply hmem; simp [Finset.mem_Ico]
    rw [hsum1, hsum2] at hn
    have hfac_ne : (Nat.factorial n : ℝ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    have hcn : -c n = α 0 + β 1 * (n : ℝ) := by
      apply mul_right_cancel₀ hfac_ne
      linarith
    rw [hα0, hβ1] at hcn
    linarith
  refine ⟨hc_eq, ?_⟩
  -- Step 2: Extract lam n for n >= 1 by cancelling Q n terms in hkey n and taking coeff (n - 1)
  intro n hn
  have hcn_id : -Polynomial.C (c n) = Polynomial.C (α 0) + Polynomial.C (β 1) * Polynomial.C (n : ℝ) := by
    rw [← map_mul, ← map_add, ← map_neg]
    congr 1
    rw [hc_eq n, hα0, hβ1]
    ring
  have hkey_n := hkey n
  -- Pull k = 0 out of first sum and k = 1 out of second sum
  have h0mem : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ n)
  have h1mem : (1 : ℕ) ∈ Finset.Ico 1 (n + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem] at hkey_n
  have herase0 : (Finset.range (n + 1)).erase 0 = Finset.Ico 1 (n + 1) := by
    ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
  have herase1 : (Finset.Ico 1 (n + 1)).erase 1 = Finset.Ico 2 (n + 1) := by
    ext k; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
  rw [herase0, herase1] at hkey_n
  have hsub1 : n - 1 + 1 = n := by omega
  rw [tsub_zero, hsub1] at hkey_n
  -- Cancel the Q n terms from both sides
  have hcancel_Qn :
      -Polynomial.C (mu n) * Q (n - 1) =
      (∑ k ∈ Finset.Ico 1 (n + 1), Polynomial.C (α k) * Q (n - k)) +
      Polynomial.C (β 1) * (Polynomial.C (c (n - 1)) * Q (n - 1) +
        Polynomial.C (mu (n - 1)) * Q (n - 1 - 1)) +
      (∑ k ∈ Finset.Ico 2 (n + 1),
        Polynomial.C (β k) *
          (((n - k + 1 : ℕ) : ℝ) • Q (n - k + 1) +
           Polynomial.C (c (n - k)) * Q (n - k) +
           Polynomial.C (mu (n - k)) * Q (n - k - 1))) := by
    have hQn_eq : -Polynomial.C (c n) * Q n =
        Polynomial.C (α 0) * Q n + Polynomial.C (β 1) * ((n : ℝ) • Q n) := by
      rw [hcn_id, Algebra.smul_def, Polynomial.algebraMap_eq]
      ring
    have : (-Polynomial.C (c n) * Q n) + (-Polynomial.C (mu n) * Q (n - 1)) =
        (-Polynomial.C (c n) * Q n) +
        ((∑ k ∈ Finset.Ico 1 (n + 1), Polynomial.C (α k) * Q (n - k)) +
         Polynomial.C (β 1) * (Polynomial.C (c (n - 1)) * Q (n - 1) +
           Polynomial.C (mu (n - 1)) * Q (n - 1 - 1)) +
         (∑ k ∈ Finset.Ico 2 (n + 1),
           Polynomial.C (β k) *
             (((n - k + 1 : ℕ) : ℝ) • Q (n - k + 1) +
              Polynomial.C (c (n - k)) * Q (n - k) +
              Polynomial.C (mu (n - k)) * Q (n - k - 1)))) := by
      calc (-Polynomial.C (c n) * Q n) + (-Polynomial.C (mu n) * Q (n - 1))
          = -Polynomial.C (c n) * Q n - Polynomial.C (mu n) * Q (n - 1) := by ring
        _ = (Polynomial.C (α 0) * Q n +
              ∑ k ∈ Finset.Ico 1 (n + 1), Polynomial.C (α k) * Q (n - k)) +
            (Polynomial.C (β 1) * ((n : ℝ) • Q n + Polynomial.C (c (n - 1)) * Q (n - 1) +
              Polynomial.C (mu (n - 1)) * Q (n - 1 - 1)) +
             ∑ k ∈ Finset.Ico 2 (n + 1),
               Polynomial.C (β k) *
                 (((n - k + 1 : ℕ) : ℝ) • Q (n - k + 1) +
                  Polynomial.C (c (n - k)) * Q (n - k) +
                  Polynomial.C (mu (n - k)) * Q (n - k - 1))) := hkey_n
        _ = (Polynomial.C (α 0) * Q n + Polynomial.C (β 1) * ((n : ℝ) • Q n)) +
            ((∑ k ∈ Finset.Ico 1 (n + 1), Polynomial.C (α k) * Q (n - k)) +
             Polynomial.C (β 1) * (Polynomial.C (c (n - 1)) * Q (n - 1) +
               Polynomial.C (mu (n - 1)) * Q (n - 1 - 1)) +
             (∑ k ∈ Finset.Ico 2 (n + 1),
               Polynomial.C (β k) *
                 (((n - k + 1 : ℕ) : ℝ) • Q (n - k + 1) +
                  Polynomial.C (c (n - k)) * Q (n - k) +
                  Polynomial.C (mu (n - k)) * Q (n - k - 1)))) := by ring
        _ = _ := by rw [← hQn_eq]
    exact add_left_cancel this
  -- Take coeff (n - 1) of hcancel_Qn
  have hm1 := congr_arg (fun p : Polynomial ℝ => p.coeff (n - 1)) hcancel_Qn
  simp only [neg_mul, Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_C_mul,
    Polynomial.finset_sum_coeff, Polynomial.coeff_smul, smul_eq_mul] at hm1
  rw [hQ_self (n - 1)] at hm1
  have hsum1' : (∑ k ∈ Finset.Ico 1 (n + 1), α k * (Q (n - k)).coeff (n - 1)) =
      α 1 * (Nat.factorial (n - 1) : ℝ)⁻¹ := by
    rw [Finset.sum_eq_single 1]
    · rw [hQ_self (n - 1)]
    · intro k hk hne
      rw [Finset.mem_Ico] at hk
      rw [hQ_gt (n - k) (n - 1) (by omega), mul_zero]
    · intro hmem; exfalso; exact hmem h1mem
  have hmid' : mu (n - 1) * (Q (n - 1 - 1)).coeff (n - 1) = 0 := by
    by_cases h1 : n = 1
    · subst h1; simp [mu]
    · rw [hQ_gt (n - 1 - 1) (n - 1) (by omega), mul_zero]
  have hsum2' : (∑ k ∈ Finset.Ico 2 (n + 1),
      β k * (↑(n - k + 1) * (Q (n - k + 1)).coeff (n - 1) +
             c (n - k) * (Q (n - k)).coeff (n - 1) +
             mu (n - k) * (Q (n - k - 1)).coeff (n - 1))) =
      β 2 * ((n - 1 : ℕ) : ℝ) * (Nat.factorial (n - 1) : ℝ)⁻¹ := by
    by_cases hn2 : n < 2
    · have : n = 1 := by omega
      subst this; simp
    · push_neg at hn2
      rw [Finset.sum_eq_single 2]
      · have h1 : n - 2 + 1 = n - 1 := by omega
        rw [h1, hQ_self (n - 1), hQ_gt (n - 2) (n - 1) (by omega),
          hQ_gt (n - 2 - 1) (n - 1) (by omega)]
        ring
      · intro k hk hne
        rw [Finset.mem_Ico] at hk
        rw [hQ_gt (n - k + 1) (n - 1) (by omega),
          hQ_gt (n - k) (n - 1) (by omega),
          hQ_gt (n - k - 1) (n - 1) (by omega)]
        ring
      · intro hmem; exfalso; apply hmem; simp [Finset.mem_Ico]; omega
  rw [hsum1', hmid', add_zero, hsum2'] at hm1
  have hfac_ne : (Nat.factorial (n - 1) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1)))
  have hmu_eq : -mu n = α 1 + β 1 * c (n - 1) + β 2 * ((n - 1 : ℕ) : ℝ) := by
    apply mul_right_cancel₀ hfac_ne
    linarith
  have hn0 : n ≠ 0 := by omega
  have hmu_def : mu n = lam n / (n : ℝ) := by simp [mu, hn0]
  have hn_cast_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hsub_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hn
  rw [hmu_def, hα1, hβ1, hβ2, hc_eq (n - 1), hsub_cast] at hmu_eq
  have hlam_div : lam n / (n : ℝ) =
      (4 * PowerSeries.coeff 2 H ^ 2 - 3 * PowerSeries.coeff 3 H) * (n : ℝ) +
      (PowerSeries.coeff 1 A ^ 2 + 2 * PowerSeries.coeff 1 A * PowerSeries.coeff 2 H -
        2 * PowerSeries.coeff 2 A - 4 * PowerSeries.coeff 2 H ^ 2 + 3 * PowerSeries.coeff 3 H) := by
    linarith
  rw [div_eq_iff hn_cast_ne] at hlam_div
  linarith

-- ============================================================
-- Part 4: Analytic classification and uniqueness
-- ============================================================

private lemma ode_uniqueness {d f g h r : ℝ} (hr : 0 < r) {H₁ A₁ : ℝ → ℝ}
    (h1 : ∀ t ∈ Set.Ioo (-r) r,
      0 < 1 + d * t + g * t ^ 2 ∧
      0 < A₁ t ∧
      HasDerivAt H₁ (1 / (1 + d * t + g * t ^ 2)) t ∧
      HasDerivAt A₁ (((-f - (g + h) * t) / (1 + d * t + g * t ^ 2)) * A₁ t) t)
    (hH10 : H₁ 0 = 0) (hA10 : A₁ 0 = 1)
    {H₀ A₀ : ℝ → ℝ} (hH00 : H₀ 0 = 0) (hA00 : A₀ 0 = 1)
    (h0 : ∀ t ∈ Set.Ioo (-r) r,
      ∃ H' A', HasDerivAt H₀ H' t ∧ HasDerivAt A₀ A' t ∧
        (1 + d * t + g * t ^ 2) * H' = 1 ∧
        (1 + d * t + g * t ^ 2) * A' = (-f - (g + h) * t) * A₀ t) :
    ∀ t ∈ Set.Ioo (-r) r, H₀ t = H₁ t ∧ A₀ t = A₁ t := by
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr⟩
  have hH_const : ∀ t ∈ Set.Ioo (-r) r, H₀ t - H₁ t = H₀ 0 - H₁ 0 := by
    intro t ht
    refine isOpen_Ioo.is_const_of_deriv_eq_zero (f := fun x => H₀ x - H₁ x)
      isPreconnected_Ioo ?_ ?_ ht h0mem
    · intro x hx
      obtain ⟨H', _, hH', _, _, _⟩ := h0 x hx
      exact (hH'.sub (h1 x hx).2.2.1).differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨H', _, hH', _, hH'eq, _⟩ := h0 x hx
      have hq : 1 + d * x + g * x ^ 2 ≠ 0 := ne_of_gt (h1 x hx).1
      have hH'_val : H' = 1 / (1 + d * x + g * x ^ 2) := by
        rw [eq_div_iff hq]; linarith
      have hd : HasDerivAt (fun y => H₀ y - H₁ y) (H' - 1 / (1 + d * x + g * x ^ 2)) x :=
        hH'.sub (h1 x hx).2.2.1
      rw [hd.deriv, hH'_val, sub_self]
      rfl
  have hA_const : ∀ t ∈ Set.Ioo (-r) r, A₀ t / A₁ t = A₀ 0 / A₁ 0 := by
    intro t ht
    refine isOpen_Ioo.is_const_of_deriv_eq_zero (f := fun x => A₀ x / A₁ x)
      isPreconnected_Ioo ?_ ?_ ht h0mem
    · intro x hx
      obtain ⟨_, A', _, hA', _, _⟩ := h0 x hx
      have hA1ne : A₁ x ≠ 0 := ne_of_gt (h1 x hx).2.1
      exact (hA'.div (h1 x hx).2.2.2 hA1ne).differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨_, A', _, hA', _, hA'eq⟩ := h0 x hx
      have hq : 1 + d * x + g * x ^ 2 ≠ 0 := ne_of_gt (h1 x hx).1
      have hA1ne : A₁ x ≠ 0 := ne_of_gt (h1 x hx).2.1
      have hA'_val : A' = ((-f - (g + h) * x) / (1 + d * x + g * x ^ 2)) * A₀ x := by
        rw [div_mul_eq_mul_div, eq_div_iff hq]; linarith
      have hd : HasDerivAt (fun y => A₀ y / A₁ y)
          ((A' * A₁ x - A₀ x * (((-f - (g + h) * x) / (1 + d * x + g * x ^ 2)) * A₁ x)) /
            A₁ x ^ 2) x :=
        hA'.div (h1 x hx).2.2.2 hA1ne
      rw [hd.deriv, hA'_val]
      simp only [Pi.zero_apply]
      ring
  intro t ht
  constructor
  · have := hH_const t ht
    rw [hH00, hH10, sub_self] at this
    linarith
  · have := hA_const t ht
    rw [hA00, hA10, div_one] at this
    have hA1ne : A₁ t ≠ 0 := ne_of_gt (h1 t ht).2.1
    exact (div_eq_iff hA1ne).mp this |>.trans (one_mul _)

private lemma analytic_case_1 {d f g h : ℝ} (hg : g = 0) (hd : d = 0) :
    ∃ r > (0 : ℝ),
      (∀ t ∈ Set.Ioo (-r) r,
        0 < 1 + d * t + g * t ^ 2 ∧
        0 < shefferExplicitA d f g h t ∧
        HasDerivAt (shefferExplicitH d g) (1 / (1 + d * t + g * t ^ 2)) t ∧
        HasDerivAt (shefferExplicitA d f g h)
          (((-f - (g + h) * t) / (1 + d * t + g * t ^ 2)) * shefferExplicitA d f g h t) t) ∧
      shefferExplicitH d g 0 = 0 ∧
      shefferExplicitA d f g h 0 = 1 := by
  subst hg; subst hd
  refine ⟨1, zero_lt_one, ?_, ?_, ?_⟩
  · intro t _
    have hH_eq : shefferExplicitH 0 0 = fun x => x := by
      ext x; simp [shefferExplicitH]
    have hA_eq : shefferExplicitA 0 f 0 h = fun x => Real.exp (-f * x - h / 2 * x ^ 2) := by
      ext x; simp [shefferExplicitA]
    refine ⟨by norm_num, by rw [hA_eq]; exact Real.exp_pos _, ?_, ?_⟩
    · rw [hH_eq]
      have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
      have hval : (1 : ℝ) = 1 / (1 + 0 * t + 0 * t ^ 2) := by norm_num
      rwa [hval] at h1
    · rw [hA_eq]
      have h1 : HasDerivAt (fun x => -f * x - h / 2 * x ^ 2) (-f - h * t) t := by
        have ha : HasDerivAt (fun x => -f * x) (-f * 1) t := (hasDerivAt_id t).const_mul (-f)
        have hb : HasDerivAt (fun x => h / 2 * x ^ 2) (h / 2 * ((2 : ℕ) * t ^ (2 - 1))) t :=
          (hasDerivAt_pow 2 t).const_mul (h / 2)
        have hab : HasDerivAt (fun x => -f * x - h / 2 * x ^ 2)
            (-f * 1 - h / 2 * ((2 : ℕ) * t ^ (2 - 1))) t := ha.sub hb
        have hval : -f * 1 - h / 2 * ((2 : ℕ) * t ^ (2 - 1)) = -f - h * t := by norm_num; ring
        rwa [hval] at hab
      have hexp : HasDerivAt (fun x => Real.exp (-f * x - h / 2 * x ^ 2))
          (Real.exp (-f * t - h / 2 * t ^ 2) * (-f - h * t)) t := h1.exp
      have hval : Real.exp (-f * t - h / 2 * t ^ 2) * (-f - h * t) =
          (-f - (0 + h) * t) / (1 + 0 * t + 0 * t ^ 2) *
            Real.exp (-f * t - h / 2 * t ^ 2) := by ring
      rwa [hval] at hexp
  · simp [shefferExplicitH]
  · simp [shefferExplicitA]

private lemma analytic_case_2 {d f g h : ℝ} (hg : g = 0) (hd : d ≠ 0) :
    ∃ r > (0 : ℝ),
      (∀ t ∈ Set.Ioo (-r) r,
        0 < 1 + d * t + g * t ^ 2 ∧
        0 < shefferExplicitA d f g h t ∧
        HasDerivAt (shefferExplicitH d g) (1 / (1 + d * t + g * t ^ 2)) t ∧
        HasDerivAt (shefferExplicitA d f g h)
          (((-f - (g + h) * t) / (1 + d * t + g * t ^ 2)) * shefferExplicitA d f g h t) t) ∧
      shefferExplicitH d g 0 = 0 ∧
      shefferExplicitA d f g h 0 = 1 := by
  subst hg
  have hd_abs : 0 < |d| := abs_pos.mpr hd
  refine ⟨1 / (2 * |d|), by positivity, ?_, ?_, ?_⟩
  · intro t ht
    have hdt : |d * t| < 1 / 2 := by
      rw [abs_mul]
      have habs : |t| < 1 / (2 * |d|) := abs_lt.mpr ht
      calc |d| * |t| < |d| * (1 / (2 * |d|)) := mul_lt_mul_of_pos_left habs hd_abs
        _ = 1 / 2 := by field_simp [ne_of_gt hd_abs]
    have hpos : 0 < 1 + d * t := by
      have := neg_abs_le (d * t)
      linarith
    have hH_eq : shefferExplicitH d 0 = fun x => 1 / d * Real.log (1 + d * x) := by
      ext x; simp [shefferExplicitH, hd]
    have hA_eq : shefferExplicitA d f 0 h =
        fun x => Real.exp (-(h / d) * x) * (1 + d * x) ^ ((h - d * f) / d ^ 2) := by
      ext x; simp [shefferExplicitA, hd]
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · rw [hA_eq]
      exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hpos _)
    · rw [hH_eq]
      have hlin : HasDerivAt (fun x => 1 + d * x) d t := by
        simpa using ((hasDerivAt_id t).const_mul d).const_add 1
      have hlog : HasDerivAt (fun x => 1 / d * Real.log (1 + d * x))
          (1 / d * (d / (1 + d * t))) t :=
        (hlin.log (ne_of_gt hpos)).const_mul (1 / d)
      have hval : 1 / d * (d / (1 + d * t)) = 1 / (1 + d * t + 0 * t ^ 2) := by
        field_simp [hd, ne_of_gt hpos]
        ring
      rwa [hval] at hlog
    · rw [hA_eq]
      have hlin : HasDerivAt (fun x => 1 + d * x) d t := by
        simpa using ((hasDerivAt_id t).const_mul d).const_add 1
      have hexp : HasDerivAt (fun x => Real.exp (-(h / d) * x))
          (Real.exp (-(h / d) * t) * (-(h / d))) t := by
        have h1 : HasDerivAt (fun x => -(h / d) * x) (-(h / d)) t := by
          simpa using (hasDerivAt_id t).const_mul (-(h / d))
        exact h1.exp
      set p := (h - d * f) / d ^ 2
      have hrpow : HasDerivAt (fun x => (1 + d * x) ^ p)
          (p * (1 + d * t) ^ (p - 1) * d) t := by
        have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (ne_of_gt hpos))).comp t hlin
        exact h
      have hmul : HasDerivAt (fun x => Real.exp (-(h / d) * x) * (1 + d * x) ^ p)
          (Real.exp (-(h / d) * t) * -(h / d) * (1 + d * t) ^ p +
            Real.exp (-(h / d) * t) * (p * (1 + d * t) ^ (p - 1) * d)) t :=
        hexp.mul hrpow
      have hval :
          Real.exp (-(h / d) * t) * -(h / d) * (1 + d * t) ^ p +
            Real.exp (-(h / d) * t) * (p * (1 + d * t) ^ (p - 1) * d) =
          ((-f - (0 + h) * t) / (1 + d * t + 0 * t ^ 2)) *
            (Real.exp (-(h / d) * t) * (1 + d * t) ^ p) := by
        have hpow_split : (1 + d * t) ^ p = (1 + d * t) ^ (p - 1) * (1 + d * t) := by
          rw [← Real.rpow_add_one (ne_of_gt hpos)]; ring_nf
        rw [hpow_split]
        generalize (1 + d * t) ^ (p - 1) = u
        dsimp only [p]
        field_simp [hd, ne_of_gt hpos]
        ring
      rwa [hval] at hmul
  · simp [shefferExplicitH, hd]
  · simp [shefferExplicitA, hd]

private lemma analytic_case_3 {d f g h : ℝ} (hg : g ≠ 0) (hdisc : d ^ 2 - 4 * g = 0) :
    ∃ r > (0 : ℝ),
      (∀ t ∈ Set.Ioo (-r) r,
        0 < 1 + d * t + g * t ^ 2 ∧
        0 < shefferExplicitA d f g h t ∧
        HasDerivAt (shefferExplicitH d g) (1 / (1 + d * t + g * t ^ 2)) t ∧
        HasDerivAt (shefferExplicitA d f g h)
          (((-f - (g + h) * t) / (1 + d * t + g * t ^ 2)) * shefferExplicitA d f g h t) t) ∧
      shefferExplicitH d g 0 = 0 ∧
      shefferExplicitA d f g h 0 = 1 := by
  have hd : d ≠ 0 := by
    intro h0; rw [h0] at hdisc; apply hg; linarith
  have hg_eq : g = d ^ 2 / 4 := by linarith
  have hd_abs : 0 < |d| := abs_pos.mpr hd
  refine ⟨1 / |d|, by positivity, ?_, ?_, ?_⟩
  · intro t ht
    have hdt : |d / 2 * t| < 1 / 2 := by
      have habs : |t| < 1 / |d| := abs_lt.mpr ht
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc |d| / 2 * |t| < |d| / 2 * (1 / |d|) := by
            exact mul_lt_mul_of_pos_left habs (by positivity)
        _ = 1 / 2 := by field_simp [ne_of_gt hd_abs]
    have hpos : 0 < 1 + d / 2 * t := by
      have := neg_abs_le (d / 2 * t)
      linarith
    have hq_eq : 1 + d * t + g * t ^ 2 = (1 + d / 2 * t) ^ 2 := by
      rw [hg_eq]; ring
    have hH_eq : shefferExplicitH d g = fun x => x / (1 + d / 2 * x) := by
      ext x; simp [shefferExplicitH, hg, hdisc]
    have hA_eq : shefferExplicitA d f g h = fun x =>
        (1 + d / 2 * x) ^ (-(1 + h / g)) *
          Real.exp ((2 * (g + h) / d - f) * (x / (1 + d / 2 * x))) := by
      ext x; simp [shefferExplicitA, hg, hdisc]
    have hH_deriv : HasDerivAt (fun x => x / (1 + d / 2 * x))
        (1 / (1 + d * t + g * t ^ 2)) t := by
      have hlin : HasDerivAt (fun x => 1 + d / 2 * x) (d / 2) t := by
        simpa using ((hasDerivAt_id t).const_mul (d / 2)).const_add 1
      have hdiv : HasDerivAt (fun x => x / (1 + d / 2 * x))
          ((1 * (1 + d / 2 * t) - t * (d / 2)) / (1 + d / 2 * t) ^ 2) t :=
        (hasDerivAt_id t).div hlin (ne_of_gt hpos)
      have hval : (1 * (1 + d / 2 * t) - t * (d / 2)) / (1 + d / 2 * t) ^ 2 =
          1 / (1 + d * t + g * t ^ 2) := by
        rw [hq_eq]
        field_simp [ne_of_gt hpos]
        ring
      rwa [hval] at hdiv
    refine ⟨by rw [hq_eq]; positivity, ?_, ?_, ?_⟩
    · rw [hA_eq]
      exact mul_pos (Real.rpow_pos_of_pos hpos _) (Real.exp_pos _)
    · rw [hH_eq]; exact hH_deriv
    · rw [hA_eq]
      have hlin : HasDerivAt (fun x => 1 + d / 2 * x) (d / 2) t := by
        simpa using ((hasDerivAt_id t).const_mul (d / 2)).const_add 1
      set p := -(1 + h / g)
      have hrpow : HasDerivAt (fun x => (1 + d / 2 * x) ^ p)
          (p * (1 + d / 2 * t) ^ (p - 1) * (d / 2)) t := by
        have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (ne_of_gt hpos))).comp t hlin
        exact h
      have hexp : HasDerivAt
          (fun x => Real.exp ((2 * (g + h) / d - f) * (x / (1 + d / 2 * x))))
          (Real.exp ((2 * (g + h) / d - f) * (t / (1 + d / 2 * t))) *
            ((2 * (g + h) / d - f) * (1 / (1 + d * t + g * t ^ 2)))) t :=
        (hH_deriv.const_mul (2 * (g + h) / d - f)).exp
      have hmul : HasDerivAt
          (fun x => (1 + d / 2 * x) ^ p *
            Real.exp ((2 * (g + h) / d - f) * (x / (1 + d / 2 * x))))
          (p * (1 + d / 2 * t) ^ (p - 1) * (d / 2) *
              Real.exp ((2 * (g + h) / d - f) * (t / (1 + d / 2 * t))) +
            (1 + d / 2 * t) ^ p *
              (Real.exp ((2 * (g + h) / d - f) * (t / (1 + d / 2 * t))) *
                ((2 * (g + h) / d - f) * (1 / (1 + d * t + g * t ^ 2))))) t :=
        hrpow.mul hexp
      have hval :
          p * (1 + d / 2 * t) ^ (p - 1) * (d / 2) *
              Real.exp ((2 * (g + h) / d - f) * (t / (1 + d / 2 * t))) +
            (1 + d / 2 * t) ^ p *
              (Real.exp ((2 * (g + h) / d - f) * (t / (1 + d / 2 * t))) *
                ((2 * (g + h) / d - f) * (1 / (1 + d * t + g * t ^ 2)))) =
          ((-f - (g + h) * t) / (1 + d * t + g * t ^ 2)) *
            ((1 + d / 2 * t) ^ p *
              Real.exp ((2 * (g + h) / d - f) * (t / (1 + d / 2 * t)))) := by
        have hpow_split : (1 + d / 2 * t) ^ p = (1 + d / 2 * t) ^ (p - 1) * (1 + d / 2 * t) := by
          rw [← Real.rpow_add_one (ne_of_gt hpos)]; ring_nf
        rw [hpow_split, hq_eq]
        generalize (1 + d / 2 * t) ^ (p - 1) = u
        dsimp only [p]
        rw [hg_eq]
        have h2_ne : 2 + d * t ≠ 0 := by linarith
        field_simp [hd, ne_of_gt hpos, h2_ne]
        ring
      rwa [hval] at hmul
  · simp [shefferExplicitH, hg, hdisc]
  · simp [shefferExplicitA, hg, hdisc]

private lemma analytic_case_4 {d f g h : ℝ} (hg : g ≠ 0) (hdisc : 0 < d ^ 2 - 4 * g) :
    ∃ r > (0 : ℝ),
      (∀ t ∈ Set.Ioo (-r) r,
        0 < 1 + d * t + g * t ^ 2 ∧
        0 < shefferExplicitA d f g h t ∧
        HasDerivAt (shefferExplicitH d g) (1 / (1 + d * t + g * t ^ 2)) t ∧
        HasDerivAt (shefferExplicitA d f g h)
          (((-f - (g + h) * t) / (1 + d * t + g * t ^ 2)) * shefferExplicitA d f g h t) t) ∧
      shefferExplicitH d g 0 = 0 ∧
      shefferExplicitA d f g h 0 = 1 := by
  set delta := Real.sqrt (d ^ 2 - 4 * g)
  set r1 := (-d + delta) / 2
  set r2 := (-d - delta) / 2
  have hdelta_pos : 0 < delta := Real.sqrt_pos.mpr hdisc
  have hdelta_sq : delta ^ 2 = d ^ 2 - 4 * g := Real.sq_sqrt (le_of_lt hdisc)
  have hsum : r1 + r2 = -d := by dsimp only [r1, r2]; ring
  have hprod : r1 * r2 = g := by
    dsimp only [r1, r2]
    nlinarith [hdelta_sq]
  have hdiff : r1 - r2 = delta := by dsimp only [r1, r2]; ring
  have hdiff_ne : r1 - r2 ≠ 0 := by rw [hdiff]; exact ne_of_gt hdelta_pos
  have hr1_ne : r1 ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod; exact hg hprod.symm
  have hr2_ne : r2 ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod; exact hg hprod.symm
  have habs_pos : 0 < |r1| + |r2| := by positivity
  have hdisc_ne : d ^ 2 - 4 * g ≠ 0 := ne_of_gt hdisc
  refine ⟨1 / (2 * (|r1| + |r2|)), by positivity, ?_, ?_, ?_⟩
  · intro t ht
    have habs_t : |t| < 1 / (2 * (|r1| + |r2|)) := abs_lt.mpr ht
    have h1_pos : 0 < 1 - r1 * t := by
      have hlt : |r1 * t| < 1 / 2 := by
        rw [abs_mul]
        calc |r1| * |t| < |r1| * (1 / (2 * (|r1| + |r2|))) :=
              mul_lt_mul_of_pos_left habs_t (abs_pos.mpr hr1_ne)
          _ ≤ (|r1| + |r2|) * (1 / (2 * (|r1| + |r2|))) := by
              gcongr; linarith [abs_nonneg r2]
          _ = 1 / 2 := by field_simp [ne_of_gt habs_pos]
      have := le_abs_self (r1 * t)
      linarith
    have h2_pos : 0 < 1 - r2 * t := by
      have hlt : |r2 * t| < 1 / 2 := by
        rw [abs_mul]
        calc |r2| * |t| < |r2| * (1 / (2 * (|r1| + |r2|))) :=
              mul_lt_mul_of_pos_left habs_t (abs_pos.mpr hr2_ne)
          _ ≤ (|r1| + |r2|) * (1 / (2 * (|r1| + |r2|))) := by
              gcongr; linarith [abs_nonneg r1]
          _ = 1 / 2 := by field_simp [ne_of_gt habs_pos]
      have := le_abs_self (r2 * t)
      linarith
    have hq_eq : 1 + d * t + g * t ^ 2 = (1 - r1 * t) * (1 - r2 * t) := by
      rw [← hprod]
      have hd_eq : d = -(r1 + r2) := by linarith
      rw [hd_eq]; ring
    have hH_eq : shefferExplicitH d g =
        fun x => (Real.log (1 - r2 * x) - Real.log (1 - r1 * x)) / (r1 - r2) := by
      ext x; simp [shefferExplicitH, hg, hdisc_ne, hdisc, delta, r1, r2]
    set c1 := (f * r1 + g + h) / (r1 * (r1 - r2))
    set c2 := -(f * r2 + g + h) / (r2 * (r1 - r2))
    have hA_eq : shefferExplicitA d f g h =
        fun x => (1 - r1 * x) ^ c1 * (1 - r2 * x) ^ c2 := by
      ext x; simp [shefferExplicitA, hg, hdisc_ne, hdisc, delta, r1, r2, c1, c2]
    refine ⟨by rw [hq_eq]; exact mul_pos h1_pos h2_pos, ?_, ?_, ?_⟩
    · rw [hA_eq]
      exact mul_pos (Real.rpow_pos_of_pos h1_pos _) (Real.rpow_pos_of_pos h2_pos _)
    · rw [hH_eq]
      have hlin1 : HasDerivAt (fun x => 1 - r1 * x) (-r1) t := by
        simpa using ((hasDerivAt_id t).const_mul r1).const_sub 1
      have hlin2 : HasDerivAt (fun x => 1 - r2 * x) (-r2) t := by
        simpa using ((hasDerivAt_id t).const_mul r2).const_sub 1
      have hsub : HasDerivAt (fun x => Real.log (1 - r2 * x) - Real.log (1 - r1 * x))
          (-r2 / (1 - r2 * t) - -r1 / (1 - r1 * t)) t :=
        (hlin2.log (ne_of_gt h2_pos)).sub (hlin1.log (ne_of_gt h1_pos))
      have hdiv : HasDerivAt
          (fun x => (Real.log (1 - r2 * x) - Real.log (1 - r1 * x)) / (r1 - r2))
          ((-r2 / (1 - r2 * t) - -r1 / (1 - r1 * t)) / (r1 - r2)) t :=
        hsub.div_const (r1 - r2)
      have hval : (-r2 / (1 - r2 * t) - -r1 / (1 - r1 * t)) / (r1 - r2) =
          1 / (1 + d * t + g * t ^ 2) := by
        rw [hq_eq]
        have h1_ne : 1 - t * r1 ≠ 0 := by linarith
        field_simp [hdiff_ne, ne_of_gt h1_pos, ne_of_gt h2_pos, h1_ne]
        ring
      rwa [hval] at hdiv
    · rw [hA_eq]
      have hlin1 : HasDerivAt (fun x => 1 - r1 * x) (-r1) t := by
        simpa using ((hasDerivAt_id t).const_mul r1).const_sub 1
      have hlin2 : HasDerivAt (fun x => 1 - r2 * x) (-r2) t := by
        simpa using ((hasDerivAt_id t).const_mul r2).const_sub 1
      have hrpow1 : HasDerivAt (fun x => (1 - r1 * x) ^ c1)
          (c1 * (1 - r1 * t) ^ (c1 - 1) * (-r1)) t := by
        have h := (Real.hasDerivAt_rpow_const (p := c1) (Or.inl (ne_of_gt h1_pos))).comp t hlin1
        exact h
      have hrpow2 : HasDerivAt (fun x => (1 - r2 * x) ^ c2)
          (c2 * (1 - r2 * t) ^ (c2 - 1) * (-r2)) t := by
        have h := (Real.hasDerivAt_rpow_const (p := c2) (Or.inl (ne_of_gt h2_pos))).comp t hlin2
        exact h
      have hmul : HasDerivAt (fun x => (1 - r1 * x) ^ c1 * (1 - r2 * x) ^ c2)
          (c1 * (1 - r1 * t) ^ (c1 - 1) * (-r1) * (1 - r2 * t) ^ c2 +
            (1 - r1 * t) ^ c1 * (c2 * (1 - r2 * t) ^ (c2 - 1) * (-r2))) t :=
        hrpow1.mul hrpow2
      have hval : c1 * (1 - r1 * t) ^ (c1 - 1) * (-r1) * (1 - r2 * t) ^ c2 +
            (1 - r1 * t) ^ c1 * (c2 * (1 - r2 * t) ^ (c2 - 1) * (-r2)) =
          ((-f - (g + h) * t) / (1 + d * t + g * t ^ 2)) *
            ((1 - r1 * t) ^ c1 * (1 - r2 * t) ^ c2) := by
        have hpow1 : (1 - r1 * t) ^ c1 = (1 - r1 * t) ^ (c1 - 1) * (1 - r1 * t) := by
          rw [← Real.rpow_add_one (ne_of_gt h1_pos)]; ring_nf
        have hpow2 : (1 - r2 * t) ^ c2 = (1 - r2 * t) ^ (c2 - 1) * (1 - r2 * t) := by
          rw [← Real.rpow_add_one (ne_of_gt h2_pos)]; ring_nf
        rw [hpow1, hpow2, hq_eq]
        dsimp only [c1, c2]
        field_simp [hr1_ne, hr2_ne, hdiff_ne, ne_of_gt h1_pos, ne_of_gt h2_pos]
        ring
      rwa [hval] at hmul
  · simp [shefferExplicitH, hg, hdisc_ne, hdisc]
  · simp [shefferExplicitA, hg, hdisc_ne, hdisc]

private lemma analytic_case_5 {d f g h : ℝ} (hg : g ≠ 0) (hdisc : d ^ 2 - 4 * g < 0) :
    ∃ r > (0 : ℝ),
      (∀ t ∈ Set.Ioo (-r) r,
        0 < 1 + d * t + g * t ^ 2 ∧
        0 < shefferExplicitA d f g h t ∧
        HasDerivAt (shefferExplicitH d g) (1 / (1 + d * t + g * t ^ 2)) t ∧
        HasDerivAt (shefferExplicitA d f g h)
          (((-f - (g + h) * t) / (1 + d * t + g * t ^ 2)) * shefferExplicitA d f g h t) t) ∧
      shefferExplicitH d g 0 = 0 ∧
      shefferExplicitA d f g h 0 = 1 := by
  have hg_pos : 0 < g := by nlinarith [sq_nonneg d]
  have hdisc_ne : d ^ 2 - 4 * g ≠ 0 := ne_of_lt hdisc
  have hnot_pos : ¬ (0 < d ^ 2 - 4 * g) := not_lt.mpr (le_of_lt hdisc)
  set delta := Real.sqrt (4 * g - d ^ 2)
  have hdelta_pos : 0 < delta := Real.sqrt_pos.mpr (by linarith)
  have hdelta_sq : delta ^ 2 = 4 * g - d ^ 2 := Real.sq_sqrt (by linarith)
  refine ⟨1, zero_lt_one, ?_, ?_, ?_⟩
  · intro t _
    have hq_pos : 0 < 1 + d * t + g * t ^ 2 := by
      have h1 : 4 * g * (1 + d * t + g * t ^ 2) = (4 * g - d ^ 2) + (2 * g * t + d) ^ 2 := by ring
      have h2 : 0 < 4 * g * (1 + d * t + g * t ^ 2) := by
        rw [h1]; nlinarith [sq_nonneg (2 * g * t + d)]
      nlinarith
    have hH_eq : shefferExplicitH d g =
        fun x => 2 / delta * (Real.arctan ((2 * g * x + d) / delta) - Real.arctan (d / delta)) := by
      ext x; simp [shefferExplicitH, hg, hdisc_ne, hnot_pos, delta]
    have hA_eq : shefferExplicitA d f g h =
        fun x => (1 + d * x + g * x ^ 2) ^ (-(g + h) / (2 * g)) *
          Real.exp (((d * (g + h) - 2 * g * f) / (2 * g)) * shefferExplicitH d g x) := by
      ext x; simp [shefferExplicitA, shefferExplicitH, hg, hdisc_ne, hnot_pos, delta]
    have hH_deriv : HasDerivAt (shefferExplicitH d g) (1 / (1 + d * t + g * t ^ 2)) t := by
      rw [hH_eq]
      have hlin : HasDerivAt (fun x => (2 * g * x + d) / delta) (2 * g / delta) t := by
        have h1 : HasDerivAt (fun x => 2 * g * x + d) (2 * g) t := by
          simpa using ((hasDerivAt_id t).const_mul (2 * g)).add_const d
        exact h1.div_const delta
      have hatan : HasDerivAt
          (fun x => Real.arctan ((2 * g * x + d) / delta) - Real.arctan (d / delta))
          (1 / (1 + ((2 * g * t + d) / delta) ^ 2) * (2 * g / delta)) t :=
        ((Real.hasDerivAt_arctan _).comp t hlin).sub_const (Real.arctan (d / delta))
      have hmul : HasDerivAt
          (fun x => 2 / delta * (Real.arctan ((2 * g * x + d) / delta) - Real.arctan (d / delta)))
          (2 / delta * (1 / (1 + ((2 * g * t + d) / delta) ^ 2) * (2 * g / delta))) t :=
        hatan.const_mul (2 / delta)
      have hval : 2 / delta * (1 / (1 + ((2 * g * t + d) / delta) ^ 2) * (2 * g / delta)) =
          1 / (1 + d * t + g * t ^ 2) := by
        have hden : 1 + ((2 * g * t + d) / delta) ^ 2 =
            4 * g * (1 + d * t + g * t ^ 2) / delta ^ 2 := by
          field_simp [ne_of_gt hdelta_pos]
          nlinarith [hdelta_sq]
        rw [hden]
        field_simp [ne_of_gt hdelta_pos, ne_of_gt hg_pos, ne_of_gt hq_pos]
        norm_num
      rwa [hval] at hmul
    refine ⟨hq_pos, ?_, hH_deriv, ?_⟩
    · rw [hA_eq]
      exact mul_pos (Real.rpow_pos_of_pos hq_pos _) (Real.exp_pos _)
    · rw [hA_eq]
      have hq_deriv : HasDerivAt (fun x => 1 + d * x + g * x ^ 2) (d + 2 * g * t) t := by
        have h1 : HasDerivAt (fun x => 1 + d * x) d t := by
          simpa using ((hasDerivAt_id t).const_mul d).const_add 1
        have h2 : HasDerivAt (fun x => g * x ^ 2) (g * ((2 : ℕ) * t ^ (2 - 1))) t :=
          (hasDerivAt_pow 2 t).const_mul g
        have h12 : HasDerivAt (fun x => 1 + d * x + g * x ^ 2)
            (d + g * ((2 : ℕ) * t ^ (2 - 1))) t := h1.add h2
        have hval : d + g * ((2 : ℕ) * t ^ (2 - 1)) = d + 2 * g * t := by norm_num; ring
        rwa [hval] at h12
      set p := -(g + h) / (2 * g)
      have hrpow : HasDerivAt (fun x => (1 + d * x + g * x ^ 2) ^ p)
          (p * (1 + d * t + g * t ^ 2) ^ (p - 1) * (d + 2 * g * t)) t := by
        have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (ne_of_gt hq_pos))).comp t hq_deriv
        exact h
      have hexp : HasDerivAt
          (fun x => Real.exp (((d * (g + h) - 2 * g * f) / (2 * g)) * shefferExplicitH d g x))
          (Real.exp (((d * (g + h) - 2 * g * f) / (2 * g)) * shefferExplicitH d g t) *
            (((d * (g + h) - 2 * g * f) / (2 * g)) * (1 / (1 + d * t + g * t ^ 2)))) t :=
        (hH_deriv.const_mul ((d * (g + h) - 2 * g * f) / (2 * g))).exp
      have hmul : HasDerivAt
          (fun x => (1 + d * x + g * x ^ 2) ^ p *
            Real.exp (((d * (g + h) - 2 * g * f) / (2 * g)) * shefferExplicitH d g x))
          (p * (1 + d * t + g * t ^ 2) ^ (p - 1) * (d + 2 * g * t) *
              Real.exp (((d * (g + h) - 2 * g * f) / (2 * g)) * shefferExplicitH d g t) +
            (1 + d * t + g * t ^ 2) ^ p *
              (Real.exp (((d * (g + h) - 2 * g * f) / (2 * g)) * shefferExplicitH d g t) *
                (((d * (g + h) - 2 * g * f) / (2 * g)) * (1 / (1 + d * t + g * t ^ 2))))) t :=
        hrpow.mul hexp
      have hval :
          p * (1 + d * t + g * t ^ 2) ^ (p - 1) * (d + 2 * g * t) *
              Real.exp (((d * (g + h) - 2 * g * f) / (2 * g)) * shefferExplicitH d g t) +
            (1 + d * t + g * t ^ 2) ^ p *
              (Real.exp (((d * (g + h) - 2 * g * f) / (2 * g)) * shefferExplicitH d g t) *
                (((d * (g + h) - 2 * g * f) / (2 * g)) * (1 / (1 + d * t + g * t ^ 2)))) =
          ((-f - (g + h) * t) / (1 + d * t + g * t ^ 2)) *
            ((1 + d * t + g * t ^ 2) ^ p *
              Real.exp (((d * (g + h) - 2 * g * f) / (2 * g)) * shefferExplicitH d g t)) := by
        have hpow_split : (1 + d * t + g * t ^ 2) ^ p =
            (1 + d * t + g * t ^ 2) ^ (p - 1) * (1 + d * t + g * t ^ 2) := by
          rw [← Real.rpow_add_one (ne_of_gt hq_pos)]; ring_nf
        rw [hpow_split]
        dsimp only [p]
        field_simp [ne_of_gt hg_pos, ne_of_gt hq_pos]
        ring
      rwa [hval] at hmul
  · simp [shefferExplicitH, hg, hdisc_ne, hnot_pos]
  · simp [shefferExplicitA, hg, hdisc_ne, hnot_pos]

private lemma analytic_classification (d f g h : ℝ) :
    ∃ r > (0 : ℝ),
      (∀ t ∈ Set.Ioo (-r) r,
        0 < 1 + d * t + g * t ^ 2 ∧
        0 < shefferExplicitA d f g h t ∧
        HasDerivAt (shefferExplicitH d g) (1 / (1 + d * t + g * t ^ 2)) t ∧
        HasDerivAt (shefferExplicitA d f g h)
          (((-f - (g + h) * t) / (1 + d * t + g * t ^ 2)) * shefferExplicitA d f g h t) t) ∧
      shefferExplicitH d g 0 = 0 ∧
      shefferExplicitA d f g h 0 = 1 ∧
      (∀ H₀ A₀ : ℝ → ℝ,
        H₀ 0 = 0 → A₀ 0 = 1 →
        (∀ t ∈ Set.Ioo (-r) r,
          ∃ H' A', HasDerivAt H₀ H' t ∧ HasDerivAt A₀ A' t ∧
            (1 + d * t + g * t ^ 2) * H' = 1 ∧
            (1 + d * t + g * t ^ 2) * A' = (-f - (g + h) * t) * A₀ t) →
        ∀ t ∈ Set.Ioo (-r) r,
          H₀ t = shefferExplicitH d g t ∧ A₀ t = shefferExplicitA d f g h t) := by
  have hex : ∃ r > (0 : ℝ),
      (∀ t ∈ Set.Ioo (-r) r,
        0 < 1 + d * t + g * t ^ 2 ∧
        0 < shefferExplicitA d f g h t ∧
        HasDerivAt (shefferExplicitH d g) (1 / (1 + d * t + g * t ^ 2)) t ∧
        HasDerivAt (shefferExplicitA d f g h)
          (((-f - (g + h) * t) / (1 + d * t + g * t ^ 2)) * shefferExplicitA d f g h t) t) ∧
      shefferExplicitH d g 0 = 0 ∧
      shefferExplicitA d f g h 0 = 1 := by
    by_cases hg : g = 0
    · by_cases hd : d = 0
      · exact analytic_case_1 hg hd
      · exact analytic_case_2 hg hd
    · rcases lt_trichotomy (d ^ 2 - 4 * g) 0 with hlt | heq | hgt
      · exact analytic_case_5 hg hlt
      · exact analytic_case_3 hg heq
      · exact analytic_case_4 hg hgt
  obtain ⟨r, hr, hode, hH0, hA0⟩ := hex
  refine ⟨r, hr, hode, hH0, hA0, fun H₀ A₀ hH00 hA00 h0 =>
    ode_uniqueness hr hode hH0 hA0 hH00 hA00 h0⟩

end OMA.P_mo_389815

theorem OMA.solution : type_of% @OMA.S_mo_389815.main := by
  constructor
  · intro A H hA0 hH0 hH1
    refine ⟨⟨OMA.P_mo_389815.shefferPoly_zero hA0 hH0,
      OMA.P_mo_389815.shefferPoly_monic_and_natDegree hA0 hH0 hH1⟩, ?_⟩
    intro c lam
    constructor
    · intro hRec
      have ⟨hc, hlam⟩ := OMA.P_mo_389815.formulas_of_isThreeTermRec hA0 hH0 hH1 hRec
      exact ⟨hc, hlam, OMA.P_mo_389815.ode_of_isThreeTermRec_formulas hA0 hH0 hRec hc hlam⟩
    · rintro ⟨hc, hlam, hODE⟩
      exact OMA.P_mo_389815.isThreeTermRec_of_ode hA0 hH0 hc hlam hODE
  · exact OMA.P_mo_389815.analytic_classification
