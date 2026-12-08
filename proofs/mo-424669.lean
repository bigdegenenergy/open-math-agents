import OMAStatements.S_mo_424669

open OMA.S_mo_424669

namespace OMA.P_mo_424669

open MeasureTheory

noncomputable def w (lam x : ℝ) : ℝ :=
  Real.sqrt (4 - (x - lam) ^ 2) / (2 * Real.pi * (1 + lam * x))

noncomputable def f (lam : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  Real.sin ((n + 1 : ℕ) * θ) + lam * Real.sin ((n : ℕ) * θ)

noncomputable def H (lam : ℝ) (n m : ℕ) (θ : ℝ) : ℝ :=
  f lam n θ * f lam m θ / (1 + lam ^ 2 + 2 * lam * Real.cos θ)

lemma denom_pos {lam x : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hx : x ∈ Set.Icc (lam - 2) (lam + 2)) : 0 < 1 + lam * x := by
  nlinarith [hx.1, hx.2]

lemma trig_denom_pos {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (θ : ℝ) :
    0 < 1 + lam ^ 2 + 2 * lam * Real.cos θ := by
  have hc : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  nlinarith

lemma w_eq_zero_of_not_mem {lam x : ℝ} (hx : x ∉ Set.Icc (lam - 2) (lam + 2)) :
    w lam x = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  have hle : 4 - (x - lam) ^ 2 ≤ 0 := by
    rcases hx with h | h <;> nlinarith
  simp [w, Real.sqrt_eq_zero_of_nonpos hle]

lemma w_nonneg {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (x : ℝ) : 0 ≤ w lam x := by
  by_cases hx : x ∈ Set.Icc (lam - 2) (lam + 2)
  · apply div_nonneg (Real.sqrt_nonneg _)
    have hd : 0 < 1 + lam * x := denom_pos h0 h1 hx
    positivity
  · rw [w_eq_zero_of_not_mem hx]

lemma w_continuousOn {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ContinuousOn (w lam) (Set.Icc (lam - 2) (lam + 2)) := by
  unfold w
  refine ContinuousOn.div ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · intro x hx
    have hd : 0 < 1 + lam * x := denom_pos h0 h1 hx
    positivity

lemma w_measurable (lam : ℝ) : Measurable (w lam) := by
  unfold w
  fun_prop

lemma p_continuous {lam : ℝ} {p : ℕ → ℝ → ℝ}
    (hp0 : ∀ x, p 0 x = 1) (hp1 : ∀ x, p 1 x = x)
    (hrec : ∀ n x, x * p (n + 1) x = p (n + 2) x + lam * p (n + 1) x + p n x) :
    ∀ n, Continuous (p n) := by
  have hpair : ∀ n, Continuous (p n) ∧ Continuous (p (n + 1)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · have : p 0 = fun _ => 1 := funext hp0
        rw [this]
        exact continuous_const
      · have : p 1 = fun x => x := funext hp1
        rw [this]
        exact continuous_id
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h2 : p (n + 2) = fun x => x * p (n + 1) x - lam * p (n + 1) x - p n x := by
        funext x
        linarith [hrec n x]
      rw [h2]
      have h1 := ih.1
      have h2' := ih.2
      fun_prop
  exact fun n => (hpair n).1

lemma p_mul_sin {lam : ℝ} {p : ℕ → ℝ → ℝ}
    (hp0 : ∀ x, p 0 x = 1) (hp1 : ∀ x, p 1 x = x)
    (hrec : ∀ n x, x * p (n + 1) x = p (n + 2) x + lam * p (n + 1) x + p n x)
    (n : ℕ) (θ : ℝ) :
    p n (lam + 2 * Real.cos θ) * Real.sin θ = f lam n θ := by
  have hpair : ∀ k,
      p k (lam + 2 * Real.cos θ) * Real.sin θ = f lam k θ ∧
      p (k + 1) (lam + 2 * Real.cos θ) * Real.sin θ = f lam (k + 1) θ := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [hp0, f]
      · simp only [hp1, f, Nat.cast_zero, Nat.cast_one, Nat.cast_add, zero_add]
        have h2 : (1 + 1 : ℝ) * θ = θ + θ := by ring
        rw [h2, Real.sin_add]
        ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hstep : p (k + 2) (lam + 2 * Real.cos θ) =
          2 * Real.cos θ * p (k + 1) (lam + 2 * Real.cos θ) - p k (lam + 2 * Real.cos θ) := by
        linarith [hrec k (lam + 2 * Real.cos θ)]
      rw [hstep, sub_mul, mul_assoc, ih.2, ih.1]
      unfold f
      have hadd1 : Real.sin (((k + 2 : ℕ) : ℝ) * θ + θ) =
          Real.sin (((k + 2 : ℕ) : ℝ) * θ) * Real.cos θ +
          Real.cos (((k + 2 : ℕ) : ℝ) * θ) * Real.sin θ := Real.sin_add _ _
      have hsub1 : Real.sin (((k + 2 : ℕ) : ℝ) * θ - θ) =
          Real.sin (((k + 2 : ℕ) : ℝ) * θ) * Real.cos θ -
          Real.cos (((k + 2 : ℕ) : ℝ) * θ) * Real.sin θ := Real.sin_sub _ _
      have hadd2 : Real.sin (((k + 1 : ℕ) : ℝ) * θ + θ) =
          Real.sin (((k + 1 : ℕ) : ℝ) * θ) * Real.cos θ +
          Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ := Real.sin_add _ _
      have hsub2 : Real.sin (((k + 1 : ℕ) : ℝ) * θ - θ) =
          Real.sin (((k + 1 : ℕ) : ℝ) * θ) * Real.cos θ -
          Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ := Real.sin_sub _ _
      have heq1 : ((k + 2 : ℕ) : ℝ) * θ + θ = ((k + 2 + 1 : ℕ) : ℝ) * θ := by push_cast; ring
      have heq2 : ((k + 2 : ℕ) : ℝ) * θ - θ = ((k + 1 : ℕ) : ℝ) * θ := by push_cast; ring
      have heq3 : ((k + 1 : ℕ) : ℝ) * θ + θ = ((k + 2 : ℕ) : ℝ) * θ := by push_cast; ring
      have heq4 : ((k + 1 : ℕ) : ℝ) * θ - θ = ((k : ℕ) : ℝ) * θ := by push_cast; ring
      rw [heq1] at hadd1
      rw [heq2] at hsub1
      rw [heq3] at hadd2
      rw [heq4] at hsub2
      have h21 : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
      have h31 : ((k + 1 + 1 + 1 : ℕ) : ℝ) = ((k + 2 + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h21, h31]
      linear_combination -(hadd1 + hsub1) - lam * (hadd2 + hsub2)
  exact (hpair n).1

lemma integral_exp_I_int_mul (k : ℤ) (hk : k ≠ 0) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * θ) = 0 := by
  have hc : Complex.I * (k : ℂ) ≠ 0 := by
    apply mul_ne_zero Complex.I_ne_zero
    exact Int.cast_ne_zero.mpr hk
  rw [integral_exp_mul_complex hc]
  have hdiff : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * (-Real.pi : ℝ)) := by
    have h1 : Complex.I * (k : ℂ) * (Real.pi : ℂ) =
        Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hdiff, sub_self, zero_div]

lemma integral_z_pow_pos (r : ℕ) (hr : 0 < r) :
    ∫ θ in (-Real.pi)..Real.pi, (Complex.exp (Complex.I * θ)) ^ r = 0 := by
  have heq : (fun θ : ℝ => (Complex.exp (Complex.I * θ)) ^ r) =
      fun θ : ℝ => Complex.exp (Complex.I * ((r : ℤ) : ℂ) * θ) := by
    funext θ
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [heq]
  exact integral_exp_I_int_mul (r : ℤ) (Int.natCast_ne_zero.mpr hr.ne')

lemma integral_tail_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (n m : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi,
      (Complex.exp (Complex.I * θ)) ^ (n + m + 1) *
        (Complex.exp (Complex.I * θ) + (lam : ℂ)) /
        (1 + (lam : ℂ) * Complex.exp (Complex.I * θ)) = 0 := by
  set z : ℝ → ℂ := fun θ => Complex.exp (Complex.I * θ)
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hle]
  let F : ℕ → ℝ → ℂ := fun k θ =>
    (-(lam : ℂ)) ^ k * (z θ ^ (n + m + k + 2) + (lam : ℂ) * z θ ^ (n + m + k + 1))
  have hsum_pt : ∀ θ : ℝ,
      z θ ^ (n + m + 1) * (z θ + (lam : ℂ)) / (1 + (lam : ℂ) * z θ) = ∑' k : ℕ, F k θ := by
    intro θ
    have hzn : ‖z θ‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
    have hnorm : ‖-(lam : ℂ) * z θ‖ < 1 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg h0.le, hzn, mul_one]
      exact h1
    have hgeom : ∑' k : ℕ, (-(lam : ℂ) * z θ) ^ k = (1 - (-(lam : ℂ) * z θ))⁻¹ :=
      tsum_geometric_of_norm_lt_one hnorm
    have h1eq : 1 - (-(lam : ℂ) * z θ) = 1 + (lam : ℂ) * z θ := by ring
    rw [h1eq] at hgeom
    rw [div_eq_mul_inv, ← hgeom, ← tsum_mul_left]
    congr 1
    funext k
    simp only [F, mul_pow]
    have hp1 : z θ ^ (n + m + k + 2) = z θ ^ (n + m + 1) * z θ * z θ ^ k := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    have hp2 : z θ ^ (n + m + k + 1) = z θ ^ (n + m + 1) * z θ ^ k := by
      rw [← pow_add]
      congr 1
      omega
    rw [hp1, hp2]
    ring
  have hfun : (fun θ : ℝ =>
      z θ ^ (n + m + 1) * (z θ + (lam : ℂ)) / (1 + (lam : ℂ) * z θ)) =
      fun θ : ℝ => ∑' k : ℕ, F k θ := funext hsum_pt
  rw [hfun]
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    intro k
    have hcont : Continuous (F k) := by
      unfold F z
      fun_prop
    exact hcont.integrableOn_Ioc
  have hF_norm_le : ∀ k : ℕ, ∀ θ : ℝ, ‖F k θ‖ ≤ lam ^ k * (1 + lam) := by
    intro k θ
    have hzn : ‖z θ‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
    have h1' : ‖(-(lam : ℂ)) ^ k‖ = lam ^ k := by
      rw [norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg h0.le]
    have h2' : ‖z θ ^ (n + m + k + 2) + (lam : ℂ) * z θ ^ (n + m + k + 1)‖ ≤ 1 + lam := by
      calc ‖z θ ^ (n + m + k + 2) + (lam : ℂ) * z θ ^ (n + m + k + 1)‖
          ≤ ‖z θ ^ (n + m + k + 2)‖ + ‖(lam : ℂ) * z θ ^ (n + m + k + 1)‖ := norm_add_le _ _
        _ = 1 + lam := by
          rw [norm_pow, norm_mul, norm_pow, hzn, one_pow, one_pow, mul_one,
            Complex.norm_real, Real.norm_of_nonneg h0.le]
    calc ‖F k θ‖
        = ‖(-(lam : ℂ)) ^ k‖ * ‖z θ ^ (n + m + k + 2) + (lam : ℂ) * z θ ^ (n + m + k + 1)‖ :=
          norm_mul _ _
      _ ≤ lam ^ k * (1 + lam) := by
          rw [h1']
          exact mul_le_mul_of_nonneg_left h2' (pow_nonneg h0.le k)
  have hF_sum : Summable (fun k => ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖F k θ‖) := by
    refine Summable.of_nonneg_of_le
      (fun k => integral_nonneg (fun θ => norm_nonneg _))
      (fun k => ?_)
      ((summable_geometric_of_lt_one h0.le h1).mul_right ((1 + lam) * (2 * Real.pi)))
    have hle_int : ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖F k θ‖ ≤
        ∫ _ in Set.Ioc (-Real.pi) Real.pi, (lam ^ k * (1 + lam)) := by
      refine integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _))
        (integrableOn_const (by simp)) (ae_of_all _ (hF_norm_le k))
    calc ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖F k θ‖
        ≤ ∫ _ in Set.Ioc (-Real.pi) Real.pi, (lam ^ k * (1 + lam)) := hle_int
      _ = (volume (Set.Ioc (-Real.pi) Real.pi)).toReal * (lam ^ k * (1 + lam)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ = lam ^ k * ((1 + lam) * (2 * Real.pi)) := by
          rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
          ring
  have hhasSum : HasSum (fun k => ∫ θ in Set.Ioc (-Real.pi) Real.pi, F k θ)
      (∫ θ in Set.Ioc (-Real.pi) Real.pi, ∑' k, F k θ) :=
    hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hterm_zero : ∀ k : ℕ, ∫ θ in Set.Ioc (-Real.pi) Real.pi, F k θ = 0 := by
    intro k
    rw [← intervalIntegral.integral_of_le hle]
    have hcont1 : Continuous (fun θ : ℝ => z θ ^ (n + m + k + 2)) := by unfold z; fun_prop
    have hcont2 : Continuous (fun θ : ℝ => (lam : ℂ) * z θ ^ (n + m + k + 1)) := by
      unfold z; fun_prop
    simp only [F]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      integral_z_pow_pos (n + m + k + 2) (by omega),
      integral_z_pow_pos (n + m + k + 1) (by omega)]
    ring
  simp_rw [hterm_zero] at hhasSum
  exact hhasSum.unique hasSum_zero

lemma integral_H_neg_pi_pi {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (n m : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, H lam n m θ = if n = m then Real.pi else 0 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  set z : ℝ → ℂ := fun θ => Complex.exp (Complex.I * θ)
  let T1 : ℝ → ℂ := fun θ =>
    (z θ ^ n * (z θ)⁻¹ ^ m + (z θ)⁻¹ ^ n * z θ ^ m) / 4
  let T2 : ℝ → ℂ := fun θ =>
    (z θ ^ (n + m + 1) * (z θ + (lam : ℂ)) / (1 + (lam : ℂ) * z θ)) / 4
  let T3 : ℝ → ℂ := fun θ => T2 (-θ)
  have hdecomp : ∀ θ : ℝ, (H lam n m θ : ℂ) = T1 θ - T2 θ - T3 θ := by
    intro θ
    have hz_ne : z θ ≠ 0 := Complex.exp_ne_zero _
    have hz_neg : z (-θ) = (z θ)⁻¹ := by
      simp only [z, Complex.ofReal_neg, mul_neg, Complex.exp_neg]
    have hcos : (Real.cos θ : ℂ) = (z θ + (z θ)⁻¹) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      simp only [z]
      have h1' : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := mul_comm _ _
      have h2' : -(θ : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) := by ring
      rw [h1', h2', Complex.exp_neg]
    have hsin : ∀ k : ℕ, (Real.sin ((k : ℕ) * θ) : ℂ) =
        (z θ ^ k - (z θ)⁻¹ ^ k) / (2 * Complex.I) := by
      intro k
      rw [Complex.ofReal_sin, Complex.sin]
      simp only [z, Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.exp_nat_mul,
        ← Complex.exp_neg]
      have ha : ((k : ℂ) * (θ : ℂ)) * Complex.I = (k : ℂ) * (Complex.I * (θ : ℂ)) := by ring
      have hb : -((k : ℂ) * (θ : ℂ)) * Complex.I = -((k : ℂ) * (Complex.I * (θ : ℂ))) := by ring
      have hc' : (k : ℂ) * -(Complex.I * (θ : ℂ)) = -((k : ℂ) * (Complex.I * (θ : ℂ))) := by ring
      rw [ha, hb, hc', Complex.exp_neg]
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
      apply mul_left_cancel₀ h2I
      rw [mul_div_cancel₀ _ h2I]
      linear_combination -(Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))) -
        (Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))))⁻¹) * hI
    have hfn : ∀ k : ℕ, 2 * Complex.I * (f lam k θ : ℂ) =
        z θ ^ k * (z θ + (lam : ℂ)) - (z θ)⁻¹ ^ k * ((z θ)⁻¹ + (lam : ℂ)) := by
      intro k
      simp only [f, Complex.ofReal_add, Complex.ofReal_mul, hsin]
      have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
      rw [mul_add, mul_div_cancel₀ _ h2I, mul_left_comm (2 * Complex.I) (lam : ℂ),
        mul_div_cancel₀ _ h2I, pow_succ, pow_succ]
      ring
    have hD_pos : 0 < 1 + lam ^ 2 + 2 * lam * Real.cos θ := trig_denom_pos h0 h1 θ
    have hD_ne : ((1 + lam ^ 2 + 2 * lam * Real.cos θ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hD_pos.ne'
    have hD_eq : ((1 + lam ^ 2 + 2 * lam * Real.cos θ : ℝ) : ℂ) =
        (z θ + (lam : ℂ)) * ((z θ)⁻¹ + (lam : ℂ)) := by
      push_cast
      rw [← Complex.ofReal_cos, hcos]
      have hzz : z θ * (z θ)⁻¹ = 1 := mul_inv_cancel₀ hz_ne
      linear_combination -hzz
    have h1z_ne : 1 + (lam : ℂ) * z θ ≠ 0 := by
      intro hc
      have hzero : (z θ)⁻¹ + (lam : ℂ) = 0 := by
        have h1' := congrArg (fun u => (z θ)⁻¹ * u) hc
        simp only [mul_zero] at h1'
        have hmul : (z θ)⁻¹ * (1 + (lam : ℂ) * z θ) = (z θ)⁻¹ + (lam : ℂ) := by
          rw [mul_add, mul_one, mul_left_comm, inv_mul_cancel₀ hz_ne, mul_one]
        rw [← hmul, h1']
      rw [hzero, mul_zero] at hD_eq
      exact hD_ne hD_eq
    have h1zinv_ne : 1 + (lam : ℂ) * (z θ)⁻¹ ≠ 0 := by
      intro hc
      have hzero : z θ + (lam : ℂ) = 0 := by
        have h1' := congrArg (fun u => z θ * u) hc
        simp only [mul_zero] at h1'
        have hmul : z θ * (1 + (lam : ℂ) * (z θ)⁻¹) = z θ + (lam : ℂ) := by
          rw [mul_add, mul_one, mul_left_comm, mul_inv_cancel₀ hz_ne, mul_one]
        rw [← hmul, h1']
      rw [hzero, zero_mul] at hD_eq
      exact hD_ne hD_eq
    have hfn_n := hfn n
    have hfn_m := hfn m
    have hfn_prod : -4 * ((f lam n θ : ℂ) * (f lam m θ : ℂ)) =
        (z θ ^ n * (z θ + (lam : ℂ)) - (z θ)⁻¹ ^ n * ((z θ)⁻¹ + (lam : ℂ))) *
        (z θ ^ m * (z θ + (lam : ℂ)) - (z θ)⁻¹ ^ m * ((z θ)⁻¹ + (lam : ℂ))) := by
      have hmul := congrArg₂ (· * ·) hfn_n hfn_m
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination hmul - 4 * (f lam n θ : ℂ) * (f lam m θ : ℂ) * hI
    simp only [H, Complex.ofReal_div, Complex.ofReal_mul, T1, T2, T3, hz_neg]
    rw [hD_eq]
    have hzl_ne : z θ + (lam : ℂ) ≠ 0 := by
      intro hc
      rw [hc, zero_mul] at hD_eq
      exact hD_ne hD_eq
    have hzinvl_ne : (z θ)⁻¹ + (lam : ℂ) ≠ 0 := by
      intro hc
      rw [hc, mul_zero] at hD_eq
      exact hD_ne hD_eq
    have hpow1 : z θ ^ (n + m + 1) = z θ ^ n * z θ ^ m * z θ := by
      rw [pow_succ, pow_add]
    have hpow2 : (z θ)⁻¹ ^ (n + m + 1) = (z θ)⁻¹ ^ n * (z θ)⁻¹ ^ m * (z θ)⁻¹ := by
      rw [pow_succ, pow_add]
    have h_mul1 : z θ * ((z θ)⁻¹ + (lam : ℂ)) = 1 + (lam : ℂ) * z θ := by
      rw [mul_add, mul_inv_cancel₀ hz_ne, mul_comm (z θ) (lam : ℂ)]
    have h_mul2 : (z θ)⁻¹ * (z θ + (lam : ℂ)) = 1 + (lam : ℂ) * (z θ)⁻¹ := by
      rw [mul_add, inv_mul_cancel₀ hz_ne, mul_comm (z θ)⁻¹ (lam : ℂ)]
    have hT2_eq : z θ ^ (n + m + 1) * (z θ + (lam : ℂ)) / (1 + (lam : ℂ) * z θ) =
        z θ ^ n * z θ ^ m * (z θ + (lam : ℂ)) / ((z θ)⁻¹ + (lam : ℂ)) := by
      rw [hpow1, div_eq_div_iff h1z_ne hzinvl_ne]
      linear_combination z θ ^ n * z θ ^ m * (z θ + (lam : ℂ)) * h_mul1
    have hT3_eq : (z θ)⁻¹ ^ (n + m + 1) * ((z θ)⁻¹ + (lam : ℂ)) / (1 + (lam : ℂ) * (z θ)⁻¹) =
        (z θ)⁻¹ ^ n * (z θ)⁻¹ ^ m * ((z θ)⁻¹ + (lam : ℂ)) / (z θ + (lam : ℂ)) := by
      rw [hpow2, div_eq_div_iff h1zinv_ne hzl_ne]
      linear_combination (z θ)⁻¹ ^ n * (z θ)⁻¹ ^ m * ((z θ)⁻¹ + (lam : ℂ)) * h_mul2
    rw [hT2_eq, hT3_eq]
    have hAB : (z θ + (lam : ℂ)) * ((z θ)⁻¹ + (lam : ℂ)) ≠ 0 := mul_ne_zero hzl_ne hzinvl_ne
    apply mul_left_cancel₀ (show (4 : ℂ) * ((z θ + (lam : ℂ)) * ((z θ)⁻¹ + (lam : ℂ))) ≠ 0 from
      mul_ne_zero (by norm_num) hAB)
    have hL : 4 * ((z θ + (lam : ℂ)) * ((z θ)⁻¹ + (lam : ℂ))) *
        ((f lam n θ : ℂ) * (f lam m θ : ℂ) / ((z θ + (lam : ℂ)) * ((z θ)⁻¹ + (lam : ℂ)))) =
        4 * ((f lam n θ : ℂ) * (f lam m θ : ℂ)) := by
      rw [mul_assoc, mul_div_cancel₀ _ hAB]
    have hR1 : 4 * ((z θ + (lam : ℂ)) * ((z θ)⁻¹ + (lam : ℂ))) *
        ((z θ ^ n * (z θ)⁻¹ ^ m + (z θ)⁻¹ ^ n * z θ ^ m) / 4) =
        (z θ + (lam : ℂ)) * ((z θ)⁻¹ + (lam : ℂ)) *
          (z θ ^ n * (z θ)⁻¹ ^ m + (z θ)⁻¹ ^ n * z θ ^ m) := by ring
    have hR2 : 4 * ((z θ + (lam : ℂ)) * ((z θ)⁻¹ + (lam : ℂ))) *
        (z θ ^ n * z θ ^ m * (z θ + (lam : ℂ)) / ((z θ)⁻¹ + (lam : ℂ)) / 4) =
        z θ ^ n * z θ ^ m * (z θ + (lam : ℂ)) ^ 2 := by
      have hdiv : ((z θ)⁻¹ + (lam : ℂ)) *
          (z θ ^ n * z θ ^ m * (z θ + (lam : ℂ)) / ((z θ)⁻¹ + (lam : ℂ))) =
          z θ ^ n * z θ ^ m * (z θ + (lam : ℂ)) := mul_div_cancel₀ _ hzinvl_ne
      linear_combination (z θ + (lam : ℂ)) * hdiv
    have hR3 : 4 * ((z θ + (lam : ℂ)) * ((z θ)⁻¹ + (lam : ℂ))) *
        ((z θ)⁻¹ ^ n * (z θ)⁻¹ ^ m * ((z θ)⁻¹ + (lam : ℂ)) / (z θ + (lam : ℂ)) / 4) =
        (z θ)⁻¹ ^ n * (z θ)⁻¹ ^ m * ((z θ)⁻¹ + (lam : ℂ)) ^ 2 := by
      have hdiv : (z θ + (lam : ℂ)) *
          ((z θ)⁻¹ ^ n * (z θ)⁻¹ ^ m * ((z θ)⁻¹ + (lam : ℂ)) / (z θ + (lam : ℂ))) =
          (z θ)⁻¹ ^ n * (z θ)⁻¹ ^ m * ((z θ)⁻¹ + (lam : ℂ)) := mul_div_cancel₀ _ hzl_ne
      linear_combination ((z θ)⁻¹ + (lam : ℂ)) * hdiv
    rw [hL, mul_sub, mul_sub, hR1, hR2, hR3]
    linear_combination -hfn_prod
  simp_rw [hdecomp]
  have hz_cont : Continuous z := by unfold z; fun_prop
  have hz_inv_cont : Continuous (fun θ : ℝ => (z θ)⁻¹) :=
    hz_cont.inv₀ (fun θ => Complex.exp_ne_zero _)
  have hT1_cont : Continuous T1 := by
    unfold T1
    exact (((hz_cont.pow n).mul (hz_inv_cont.pow m)).add
      ((hz_inv_cont.pow n).mul (hz_cont.pow m))).div_const 4
  have hT2_cont : Continuous T2 := by
    unfold T2 z
    refine Continuous.div_const (Continuous.div (by fun_prop) (by fun_prop) ?_) 4
    intro θ
    have hzn : ‖Complex.exp (Complex.I * θ)‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
    intro hc
    have h1' : (lam : ℂ) * Complex.exp (Complex.I * θ) = -1 := eq_neg_of_add_eq_zero_right hc
    have h2' := congrArg norm h1'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le, hzn, mul_one, norm_neg,
      norm_one] at h2'
    linarith
  have hT3_cont : Continuous T3 := hT2_cont.comp continuous_neg
  have hT12_cont : Continuous (fun θ => T1 θ - T2 θ) := hT1_cont.sub hT2_cont
  rw [intervalIntegral.integral_sub
      (hT12_cont.intervalIntegrable _ _) (hT3_cont.intervalIntegrable _ _),
    intervalIntegral.integral_sub
      (hT1_cont.intervalIntegrable _ _) (hT2_cont.intervalIntegrable _ _)]
  have hT2_zero : ∫ θ in (-Real.pi)..Real.pi, T2 θ = 0 := by
    unfold T2
    rw [intervalIntegral.integral_div, integral_tail_zero h0 h1 n m, zero_div]
  have hT3_zero : ∫ θ in (-Real.pi)..Real.pi, T3 θ = 0 := by
    unfold T3
    rw [intervalIntegral.integral_comp_neg, neg_neg]
    exact hT2_zero
  rw [hT2_zero, hT3_zero, sub_zero, sub_zero]
  have hT1_eval : ∫ θ in (-Real.pi)..Real.pi, T1 θ = if n = m then (Real.pi : ℂ) else 0 := by
    unfold T1
    rw [intervalIntegral.integral_div]
    have hterm : ∀ a b : ℕ,
        ∫ θ in (-Real.pi)..Real.pi, z θ ^ a * (z θ)⁻¹ ^ b =
          if a = b then (2 * Real.pi : ℂ) else 0 := by
      intro a b
      have heq : (fun θ : ℝ => z θ ^ a * (z θ)⁻¹ ^ b) =
          fun θ : ℝ => Complex.exp (Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) * θ) := by
        funext θ
        simp only [z, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [heq]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, sub_self, mul_zero, zero_mul, Complex.exp_zero,
          intervalIntegral.integral_const, Complex.real_smul, mul_one]
        push_cast
        ring
      · simp only [hab, ↓reduceIte]
        simpa using integral_exp_I_int_mul ((a : ℤ) - (b : ℤ)) (by omega)
    have hc1 : Continuous (fun θ : ℝ => z θ ^ n * (z θ)⁻¹ ^ m) :=
      (hz_cont.pow n).mul (hz_inv_cont.pow m)
    have hc2 : Continuous (fun θ : ℝ => (z θ)⁻¹ ^ n * z θ ^ m) :=
      (hz_inv_cont.pow n).mul (hz_cont.pow m)
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    have hcomm : (fun θ : ℝ => (z θ)⁻¹ ^ n * z θ ^ m) = fun θ : ℝ => z θ ^ m * (z θ)⁻¹ ^ n := by
      funext θ; ring
    rw [hcomm, hterm n m, hterm m n]
    by_cases hnm : n = m
    · subst hnm
      simp only [↓reduceIte]
      ring
    · have hmn : m ≠ n := Ne.symm hnm
      simp only [hnm, hmn, ↓reduceIte, add_zero, zero_div]
  rw [hT1_eval]
  split_ifs <;> simp

lemma integral_H_zero_pi {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (n m : ℕ) :
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, H lam n m θ = if n = m then 1 else 0 := by
  have hH_cont : Continuous (H lam n m) := by
    unfold H f
    refine Continuous.div (by fun_prop) (by fun_prop) ?_
    intro θ
    exact (trig_denom_pos h0 h1 θ).ne'
  have hH_even : ∀ θ : ℝ, H lam n m (-θ) = H lam n m θ := by
    intro θ
    unfold H f
    simp only [mul_neg, Real.sin_neg, Real.cos_neg]
    ring
  have hsplit : ∫ θ in (-Real.pi)..Real.pi, H lam n m θ =
      2 * ∫ θ in (0 : ℝ)..Real.pi, H lam n m θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hH_cont.intervalIntegrable (-Real.pi) 0) (hH_cont.intervalIntegrable 0 Real.pi)]
    have hneg : ∫ θ in (-Real.pi)..0, H lam n m θ = ∫ θ in (0 : ℝ)..Real.pi, H lam n m θ := by
      have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) (f := H lam n m)
      simp only [neg_zero, hH_even] at this
      exact this.symm
    rw [hneg]
    ring
  have htot := integral_H_neg_pi_pi h0 h1 n m
  rw [hsplit] at htot
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases hnm : n = m
  · simp only [hnm, ↓reduceIte] at htot ⊢
    field_simp [hpi]
    linarith
  · simp only [hnm, ↓reduceIte] at htot ⊢
    have h0' : ∫ θ in (0 : ℝ)..Real.pi, H lam n m θ = 0 := by linarith
    rw [h0', mul_zero]

lemma integral_poly_w {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {p : ℕ → ℝ → ℝ}
    (hp0 : ∀ x, p 0 x = 1) (hp1 : ∀ x, p 1 x = x)
    (hrec : ∀ n x, x * p (n + 1) x = p (n + 2) x + lam * p (n + 1) x + p n x)
    (n m : ℕ) :
    ∫ x, (p n x * p m x) * w lam x ∂volume = if n = m then 1 else 0 := by
  let g : ℝ → ℝ := fun x => (p n x * p m x) * w lam x
  have h_ind : g = (Set.Icc (lam - 2) (lam + 2)).indicator g := by
    funext x
    by_cases hx : x ∈ Set.Icc (lam - 2) (lam + 2)
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, g, w_eq_zero_of_not_mem hx]
  have h_eq1 : ∫ x, g x ∂volume = ∫ x in (lam - 2)..(lam + 2), g x := by
    calc ∫ x, g x ∂volume
        = ∫ x, (Set.Icc (lam - 2) (lam + 2)).indicator g x ∂volume := by
          conv_lhs => rw [h_ind]
      _ = ∫ x in Set.Icc (lam - 2) (lam + 2), g x ∂volume :=
          integral_indicator measurableSet_Icc
      _ = ∫ x in Set.Ioc (lam - 2) (lam + 2), g x ∂volume :=
          integral_Icc_eq_integral_Ioc
      _ = ∫ x in (lam - 2)..(lam + 2), g x :=
          (intervalIntegral.integral_of_le (by linarith)).symm
  rw [h_eq1]
  let φ : ℝ → ℝ := fun θ => lam + 2 * Real.cos θ
  let φ' : ℝ → ℝ := fun θ => -2 * Real.sin θ
  have hφ_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt φ (φ' θ) θ := by
    intro θ _
    have h1' : HasDerivAt (fun t : ℝ => lam + 2 * Real.cos t) (0 + 2 * (-Real.sin θ)) θ :=
      (hasDerivAt_const θ lam).add ((Real.hasDerivAt_cos θ).const_mul 2)
    convert h1' using 1
    simp [φ']
  have hφ'_cont : ContinuousOn φ' (Set.uIcc (0 : ℝ) Real.pi) := by
    unfold φ'; fun_prop
  have hg_cont : ContinuousOn g (Set.Icc (lam - 2) (lam + 2)) := by
    have hpn := p_continuous hp0 hp1 hrec n
    have hpm := p_continuous hp0 hp1 hrec m
    exact (hpn.continuousOn.mul hpm.continuousOn).mul (w_continuousOn h0 h1)
  have himg : φ '' Set.uIcc (0 : ℝ) Real.pi ⊆ Set.Icc (lam - 2) (lam + 2) := by
    rintro x ⟨θ, _, rfl⟩
    have hc1 := Real.neg_one_le_cos θ
    have hc2 := Real.cos_le_one θ
    exact ⟨by linarith, by linarith⟩
  have hcov := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont (hg_cont.mono himg)
  have hφ0 : φ 0 = lam + 2 := by simp [φ]
  have hφpi : φ Real.pi = lam - 2 := by simp [φ]; ring
  rw [hφ0, hφpi, intervalIntegral.integral_symm (lam - 2) (lam + 2)] at hcov
  have h_eq2 : ∫ x in (lam - 2)..(lam + 2), g x =
      ∫ θ in (0 : ℝ)..Real.pi, g (φ θ) * (2 * Real.sin θ) := by
    have hneg : ∫ θ in (0 : ℝ)..Real.pi, g (φ θ) * (2 * Real.sin θ) =
        -(∫ θ in (0 : ℝ)..Real.pi, (g ∘ φ) θ * φ' θ) := by
      rw [← intervalIntegral.integral_neg]
      congr 1
      funext θ
      simp only [Function.comp_apply, φ']
      ring
    rw [hneg, hcov, neg_neg]
  rw [h_eq2]
  have h_integrand : Set.EqOn (fun θ => g (φ θ) * (2 * Real.sin θ))
      (fun θ => (2 / Real.pi) * H lam n m θ) (Set.uIcc (0 : ℝ) Real.pi) := by
    intro θ hθ
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hsqrt : Real.sqrt (4 - (φ θ - lam) ^ 2) = 2 * Real.sin θ := by
      have hsq : 4 - (φ θ - lam) ^ 2 = (2 * Real.sin θ) ^ 2 := by
        simp only [φ]
        have hsc := Real.sin_sq_add_cos_sq θ
        nlinarith
      rw [hsq, Real.sqrt_sq (by linarith)]
    have hpn_sin : p n (φ θ) * Real.sin θ = f lam n θ := p_mul_sin hp0 hp1 hrec n θ
    have hpm_sin : p m (φ θ) * Real.sin θ = f lam m θ := p_mul_sin hp0 hp1 hrec m θ
    have hden_eq : 1 + lam * φ θ = 1 + lam ^ 2 + 2 * lam * Real.cos θ := by
      simp only [φ]; ring
    simp only [g, w, H, hsqrt, hden_eq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hd : 1 + lam ^ 2 + 2 * lam * Real.cos θ ≠ 0 := (trig_denom_pos h0 h1 θ).ne'
    field_simp [hpi, hd]
    calc p n (φ θ) * p m (φ θ) * Real.sin θ ^ 2
        = (p n (φ θ) * Real.sin θ) * (p m (φ θ) * Real.sin θ) := by ring
      _ = f lam n θ * f lam m θ := by rw [hpn_sin, hpm_sin]
  rw [intervalIntegral.integral_congr h_integrand, intervalIntegral.integral_const_mul]
  exact integral_H_zero_pi h0 h1 n m

lemma integrable_continuous_mul_w {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x => g x * w lam x) volume := by
  have h_on : IntegrableOn (fun x => g x * w lam x) (Set.Icc (lam - 2) (lam + 2)) volume :=
    (hg.continuousOn.mul (w_continuousOn h0 h1)).integrableOn_Icc
  have h_ind : (fun x => g x * w lam x) =
      (Set.Icc (lam - 2) (lam + 2)).indicator (fun x => g x * w lam x) := by
    funext x
    by_cases hx : x ∈ Set.Icc (lam - 2) (lam + 2)
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, w_eq_zero_of_not_mem hx]
  rw [h_ind, integrable_indicator_iff measurableSet_Icc]
  exact h_on

end OMA.P_mo_424669

theorem OMA.solution : type_of% @OMA.S_mo_424669.main := by
  intro lam h0 h1 p hp0 hp1 hrec
  let wf : ℝ → ENNReal := fun x => ENNReal.ofReal (OMA.P_mo_424669.w lam x)
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.withDensity wf
  have hwf_meas : Measurable wf := (OMA.P_mo_424669.w_measurable lam).ennreal_ofReal
  have hwf_lt : ∀ᵐ x ∂MeasureTheory.volume, wf x < ⊤ :=
    MeasureTheory.ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have hwf_toReal : ∀ x, (wf x).toReal = OMA.P_mo_424669.w lam x :=
    fun x => ENNReal.toReal_ofReal (OMA.P_mo_424669.w_nonneg h0 h1 x)
  have h_int_w : MeasureTheory.Integrable (OMA.P_mo_424669.w lam) MeasureTheory.volume := by
    have := OMA.P_mo_424669.integrable_continuous_mul_w h0 h1 continuous_const (g := fun _ => 1)
    simpa using this
  have h_val_w : ∫ x, OMA.P_mo_424669.w lam x ∂MeasureTheory.volume = 1 := by
    have := OMA.P_mo_424669.integral_poly_w h0 h1 hp0 hp1 hrec 0 0
    simpa [hp0] using this
  have h_prob : MeasureTheory.IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    change (MeasureTheory.volume.withDensity wf) Set.univ = 1
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.Measure.restrict_univ]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_int_w
      (MeasureTheory.ae_of_all _ (OMA.P_mo_424669.w_nonneg h0 h1))]
    rw [h_val_w, ENNReal.ofReal_one]
  refine ⟨μ, h_prob, rfl, ?_, ?_, ?_⟩
  · intro x
    change (MeasureTheory.volume.withDensity wf) {x} = 0
    rw [MeasureTheory.withDensity_apply _ (measurableSet_singleton x)]
    exact MeasureTheory.setLIntegral_measure_zero {x} wf (by simp)
  · intro n m
    rw [MeasureTheory.integrable_withDensity_iff hwf_meas hwf_lt]
    simp_rw [hwf_toReal]
    have hpn := OMA.P_mo_424669.p_continuous hp0 hp1 hrec n
    have hpm := OMA.P_mo_424669.p_continuous hp0 hp1 hrec m
    exact OMA.P_mo_424669.integrable_continuous_mul_w h0 h1 (hpn.mul hpm)
  · intro n m
    rw [integral_withDensity_eq_integral_toReal_smul hwf_meas hwf_lt]
    simp_rw [hwf_toReal, smul_eq_mul, mul_comm (OMA.P_mo_424669.w lam _)]
    exact OMA.P_mo_424669.integral_poly_w h0 h1 hp0 hp1 hrec n m
