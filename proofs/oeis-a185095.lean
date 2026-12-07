import OMAStatements.S_oeis_a185095

open OMA.S_oeis_a185095

namespace OMA.P_oeis_a185095

lemma root_of_unity_sum (N : ℕ) (hN : 0 < N) (d : ℤ) :
    ∑ r ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (r : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ d then (N : ℂ) else 0 := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ)) with hz_def
  have hterm : ∀ r : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (r : ℂ) / (N : ℂ)) = z ^ r := by
    intro r
    rw [hz_def, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have h2piI_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hz_eq_one : z = 1 ↔ (N : ℤ) ∣ d := by
    rw [hz_def, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      have h1 : (d : ℂ) / (N : ℂ) = (k : ℂ) := by
        have h2 : (2 * Real.pi * Complex.I) * ((d : ℂ) / (N : ℂ)) =
            (2 * Real.pi * Complex.I) * (k : ℂ) := by
          calc (2 * Real.pi * Complex.I) * ((d : ℂ) / (N : ℂ))
              = 2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ) := by ring
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
            _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
        exact mul_left_cancel₀ h2piI_ne h2
      have h3 : (d : ℂ) = ((N : ℤ) * k : ℤ) := by
        push_cast
        rw [div_eq_iff hN_ne] at h1
        rw [h1]
        ring
      exact ⟨k, Int.cast_injective h3⟩
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hd : (d : ℂ) = (N : ℂ) * (k : ℂ) := by
        have := congrArg (Int.cast (R := ℂ)) hk
        simpa using this
      rw [hd]
      field_simp [hN_ne]
  split_ifs with hdiv
  · have hz1 : z = 1 := hz_eq_one.mpr hdiv
    simp [hz1]
  · have hz_ne : z ≠ 1 := fun h => hdiv (hz_eq_one.mp h)
    rw [geom_sum_eq hz_ne]
    have hzN : z ^ N = 1 := by
      rw [hz_def, ← Complex.exp_nat_mul]
      have : (N : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ)) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN_ne]
      rw [this, Complex.exp_eq_one_iff]
      exact ⟨d, rfl⟩
    rw [hzN, sub_self, zero_div]

noncomputable def chebPoly (n : ℕ) : Polynomial ℝ :=
  ∑ s ∈ Finset.range (n / 2 + 1),
    Polynomial.C ((-1 : ℝ) ^ s * (Nat.choose (n - s) s : ℝ)) *
      (2 * Polynomial.X) ^ (n - 2 * s)

lemma chebPoly_zero : chebPoly 0 = 1 := by
  simp [chebPoly]

lemma chebPoly_one : chebPoly 1 = 2 * Polynomial.X := by
  simp [chebPoly]

lemma chebPoly_add_two (n : ℕ) :
    chebPoly (n + 2) = 2 * Polynomial.X * chebPoly (n + 1) - chebPoly n := by
  unfold chebPoly
  have h1 : (n + 2) / 2 + 1 = (n / 2 + 1) + 1 := by omega
  rw [h1, Finset.sum_range_succ']
  have hzero : Polynomial.C ((-1 : ℝ) ^ 0 * (Nat.choose (n + 2 - 0) 0 : ℝ)) *
      (2 * Polynomial.X) ^ (n + 2 - 2 * 0) = (2 * Polynomial.X) ^ (n + 2) := by
    simp
  rw [hzero]
  have hsplit : ∑ t ∈ Finset.range (n / 2 + 1),
      Polynomial.C ((-1 : ℝ) ^ (t + 1) * (Nat.choose (n + 2 - (t + 1)) (t + 1) : ℝ)) *
        (2 * Polynomial.X) ^ (n + 2 - 2 * (t + 1)) =
      (∑ t ∈ Finset.range (n / 2 + 1),
        Polynomial.C ((-1 : ℝ) ^ (t + 1) * (Nat.choose (n - t) (t + 1) : ℝ)) *
          (2 * Polynomial.X) ^ (n - 2 * t)) -
      (∑ t ∈ Finset.range (n / 2 + 1),
        Polynomial.C ((-1 : ℝ) ^ t * (Nat.choose (n - t) t : ℝ)) *
          (2 * Polynomial.X) ^ (n - 2 * t)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hsub1 : n + 2 - (t + 1) = (n - t) + 1 := by omega
    have hsub2 : n + 2 - 2 * (t + 1) = n - 2 * t := by omega
    rw [hsub1, hsub2, Nat.choose_succ_succ]
    push_cast
    simp only [pow_succ, map_mul, map_add, map_neg, map_one]
    ring
  rw [hsplit]
  have hmul : 2 * Polynomial.X *
      ∑ s ∈ Finset.range ((n + 1) / 2 + 1),
        Polynomial.C ((-1 : ℝ) ^ s * (Nat.choose (n + 1 - s) s : ℝ)) *
          (2 * Polynomial.X) ^ (n + 1 - 2 * s) =
      (∑ t ∈ Finset.range (n / 2 + 1),
        Polynomial.C ((-1 : ℝ) ^ (t + 1) * (Nat.choose (n - t) (t + 1) : ℝ)) *
          (2 * Polynomial.X) ^ (n - 2 * t)) +
      (2 * Polynomial.X) ^ (n + 2) := by
    rw [Finset.mul_sum]
    have hterm_mul : ∀ s ∈ Finset.range ((n + 1) / 2 + 1),
        2 * Polynomial.X *
          (Polynomial.C ((-1 : ℝ) ^ s * (Nat.choose (n + 1 - s) s : ℝ)) *
            (2 * Polynomial.X) ^ (n + 1 - 2 * s)) =
        Polynomial.C ((-1 : ℝ) ^ s * (Nat.choose (n + 1 - s) s : ℝ)) *
          (2 * Polynomial.X) ^ (n + 2 - 2 * s) := by
      intro s hs
      have hs' : s ≤ (n + 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hpow : n + 2 - 2 * s = (n + 1 - 2 * s) + 1 := by omega
      rw [hpow, pow_succ]
      ring
    rw [Finset.sum_congr rfl hterm_mul]
    have hrhs : (∑ t ∈ Finset.range (n / 2 + 1),
        Polynomial.C ((-1 : ℝ) ^ (t + 1) * (Nat.choose (n - t) (t + 1) : ℝ)) *
          (2 * Polynomial.X) ^ (n - 2 * t)) +
        (2 * Polynomial.X) ^ (n + 2) =
      ∑ s ∈ Finset.range (n / 2 + 2),
        Polynomial.C ((-1 : ℝ) ^ s * (Nat.choose (n + 1 - s) s : ℝ)) *
          (2 * Polynomial.X) ^ (n + 2 - 2 * s) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        map_one, mul_zero]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have ha : n + 1 - (t + 1) = n - t := by omega
      have hb : n + 2 - 2 * (t + 1) = n - 2 * t := by omega
      rw [ha, hb]
    rw [hrhs]
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      have hA : (k + k + 1) / 2 + 1 = k + 1 := by omega
      have hB : (k + k) / 2 + 2 = (k + 1) + 1 := by omega
      rw [hA, hB]
      symm
      rw [Finset.sum_range_succ]
      have hlast : Nat.choose (k + k + 1 - (k + 1)) (k + 1) = 0 := by
        apply Nat.choose_eq_zero_of_lt
        omega
      rw [hlast]
      simp
    · subst hk
      have hA : (2 * k + 1 + 1) / 2 + 1 = (2 * k + 1) / 2 + 2 := by omega
      rw [hA]
  rw [hmul]
  ring

lemma chebPoly_eval_cos (n : ℕ) (θ : ℝ) :
    (chebPoly n).eval (Real.cos θ) * Real.sin θ = Real.sin ((n + 1 : ℕ) * θ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp [chebPoly_zero]
    | 1 =>
      simp only [chebPoly_one, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      have h2 : ((1 + 1 : ℕ) : ℝ) * θ = 2 * θ := by norm_num
      rw [h2, Real.sin_two_mul]
      ring
    | m + 2 =>
      rw [chebPoly_add_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      have hstep : 2 * Real.cos θ * (chebPoly (m + 1)).eval (Real.cos θ) * Real.sin θ -
          (chebPoly m).eval (Real.cos θ) * Real.sin θ =
          2 * Real.cos θ * Real.sin ((m + 2 : ℕ) * θ) - Real.sin ((m + 1 : ℕ) * θ) := by
        calc 2 * Real.cos θ * (chebPoly (m + 1)).eval (Real.cos θ) * Real.sin θ -
              (chebPoly m).eval (Real.cos θ) * Real.sin θ
            = 2 * Real.cos θ * ((chebPoly (m + 1)).eval (Real.cos θ) * Real.sin θ) -
              ((chebPoly m).eval (Real.cos θ) * Real.sin θ) := by ring
          _ = 2 * Real.cos θ * Real.sin ((m + 2 : ℕ) * θ) - Real.sin ((m + 1 : ℕ) * θ) := by
              rw [ih1, ih0]
      have htrig : Real.sin ((m + 3 : ℕ) * θ) + Real.sin ((m + 1 : ℕ) * θ) =
          2 * Real.sin ((m + 2 : ℕ) * θ) * Real.cos θ := by
        have h1 : ((m + 3 : ℕ) : ℝ) * θ = ((m + 2 : ℕ) : ℝ) * θ + θ := by push_cast; ring
        have h2 : ((m + 1 : ℕ) : ℝ) * θ = ((m + 2 : ℕ) : ℝ) * θ - θ := by push_cast; ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]
        ring
      linarith

noncomputable def alpha (q j : ℕ) : ℝ :=
  4 * (Real.cos ((j : ℝ) * Real.pi / (2 * (q : ℝ) + 1))) ^ 2

noncomputable def recipDenPoly (q : ℕ) : Polynomial ℝ :=
  ∑ s ∈ Finset.range (q + 1),
    Polynomial.C ((-1 : ℝ) ^ s * (Nat.choose (2 * q - s) s : ℝ)) *
      Polynomial.X ^ (q - s)

lemma recipDenPoly_eval_four_cos_sq (q : ℕ) (θ : ℝ) :
    (recipDenPoly q).eval (4 * (Real.cos θ) ^ 2) = (chebPoly (2 * q)).eval (Real.cos θ) := by
  unfold recipDenPoly chebPoly
  have hdiv : 2 * q / 2 + 1 = q + 1 := by omega
  rw [hdiv]
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  congr 1
  have h2 : 2 * q - 2 * s = 2 * (q - s) := by omega
  rw [h2, pow_mul]
  congr 1
  ring

lemma recipDenPoly_eval_alpha (q j : ℕ) (hq : 1 ≤ q) (hj : j ∈ Finset.Icc 1 q) :
    (recipDenPoly q).eval (alpha q j) = 0 := by
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjq : j ≤ q := (Finset.mem_Icc.mp hj).2
  set θ : ℝ := (j : ℝ) * Real.pi / (2 * (q : ℝ) + 1)
  have hpos : 0 < 2 * (q : ℝ) + 1 := by positivity
  have hθ_pos : 0 < θ := by
    apply div_pos
    · exact mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos
    · exact hpos
  have hθ_lt : θ < Real.pi := by
    rw [div_lt_iff₀ hpos]
    have hlt : (j : ℝ) < 2 * (q : ℝ) + 1 := by
      have : (j : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hjq
      linarith
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hprod : (recipDenPoly q).eval (alpha q j) * Real.sin θ = 0 := by
    rw [alpha, recipDenPoly_eval_four_cos_sq, chebPoly_eval_cos]
    have harg : ((2 * q + 1 : ℕ) : ℝ) * θ = (j : ℝ) * Real.pi := by
      simp only [θ]
      push_cast
      field_simp [ne_of_gt hpos]
    rw [harg, Real.sin_nat_mul_pi]
  exact (mul_eq_zero.mp hprod).resolve_right hsin_ne

lemma alpha_injOn (q : ℕ) : Set.InjOn (alpha q) (Finset.Icc 1 q : Set ℕ) := by
  intro j₁ hj₁ j₂ hj₂ heq
  have hj₁' := Finset.mem_Icc.mp (Finset.mem_coe.mp hj₁)
  have hj₂' := Finset.mem_Icc.mp (Finset.mem_coe.mp hj₂)
  have hpos : 0 < 2 * (q : ℝ) + 1 := by positivity
  have hmem : ∀ j, 1 ≤ j → j ≤ q →
      (j : ℝ) * Real.pi / (2 * (q : ℝ) + 1) ∈ Set.Ioo 0 (Real.pi / 2) := by
    intro j h1 h2
    constructor
    · exact div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos) hpos
    · rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
      have : (j : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr h2
      nlinarith [Real.pi_pos]
  have h1 := hmem j₁ hj₁'.1 hj₁'.2
  have h2 := hmem j₂ hj₂'.1 hj₂'.2
  have hc1 : 0 < Real.cos ((j₁ : ℝ) * Real.pi / (2 * (q : ℝ) + 1)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [h1.1, Real.pi_pos], h1.2⟩
  have hc2 : 0 < Real.cos ((j₂ : ℝ) * Real.pi / (2 * (q : ℝ) + 1)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [h2.1, Real.pi_pos], h2.2⟩
  have hsq : (Real.cos ((j₁ : ℝ) * Real.pi / (2 * (q : ℝ) + 1))) ^ 2 =
      (Real.cos ((j₂ : ℝ) * Real.pi / (2 * (q : ℝ) + 1))) ^ 2 := by
    unfold alpha at heq
    linarith
  have hcos_eq : Real.cos ((j₁ : ℝ) * Real.pi / (2 * (q : ℝ) + 1)) =
      Real.cos ((j₂ : ℝ) * Real.pi / (2 * (q : ℝ) + 1)) := by
    nlinarith
  have hIcc1 : (j₁ : ℝ) * Real.pi / (2 * (q : ℝ) + 1) ∈ Set.Icc 0 Real.pi :=
    ⟨le_of_lt h1.1, by linarith [h1.2, Real.pi_pos]⟩
  have hIcc2 : (j₂ : ℝ) * Real.pi / (2 * (q : ℝ) + 1) ∈ Set.Icc 0 Real.pi :=
    ⟨le_of_lt h2.1, by linarith [h2.2, Real.pi_pos]⟩
  have harg_eq := Real.injOn_cos hIcc1 hIcc2 hcos_eq
  have hcast : (j₁ : ℝ) = (j₂ : ℝ) := by
    have hmul := congrArg (fun x => x * (2 * (q : ℝ) + 1)) harg_eq
    have hdiv1 : (j₁ : ℝ) * Real.pi / (2 * (q : ℝ) + 1) * (2 * (q : ℝ) + 1) = (j₁ : ℝ) * Real.pi :=
      div_mul_cancel₀ _ (ne_of_gt hpos)
    have hdiv2 : (j₂ : ℝ) * Real.pi / (2 * (q : ℝ) + 1) * (2 * (q : ℝ) + 1) = (j₂ : ℝ) * Real.pi :=
      div_mul_cancel₀ _ (ne_of_gt hpos)
    rw [hdiv1, hdiv2] at hmul
    exact mul_right_cancel₀ Real.pi_ne_zero hmul
  exact Nat.cast_injective hcast

lemma recipDenPoly_monic_and_natDegree (q : ℕ) :
    (recipDenPoly q).Monic ∧ (recipDenPoly q).natDegree = q := by
  unfold recipDenPoly
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, map_one]
  set R : Polynomial ℝ :=
    ∑ s ∈ Finset.range q,
      Polynomial.C ((-1 : ℝ) ^ (s + 1) * (Nat.choose (2 * q - (s + 1)) (s + 1) : ℝ)) *
        Polynomial.X ^ (q - (s + 1))
  have hdegR : R.degree < (Polynomial.X ^ q : Polynomial ℝ).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe q)).mpr fun s hs => ?_
    have hs' : s < q := Finset.mem_range.mp hs
    calc (Polynomial.C ((-1 : ℝ) ^ (s + 1) * (Nat.choose (2 * q - (s + 1)) (s + 1) : ℝ)) *
            Polynomial.X ^ (q - (s + 1))).degree
        ≤ (Polynomial.C ((-1 : ℝ) ^ (s + 1) * (Nat.choose (2 * q - (s + 1)) (s + 1) : ℝ))).degree +
          (Polynomial.X ^ (q - (s + 1)) : Polynomial ℝ).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + (q - (s + 1) : ℕ) := by
          gcongr
          · exact Polynomial.degree_C_le
          · rw [Polynomial.degree_X_pow]
      _ < (q : WithBot ℕ) := by
          rw [zero_add]
          exact_mod_cast (by omega : q - (s + 1) < q)
  have hmonicX : (Polynomial.X ^ q : Polynomial ℝ).Monic := Polynomial.monic_X_pow q
  constructor
  · rw [add_comm]
    exact hmonicX.add_of_left hdegR
  · rw [add_comm]
    have hdeg_eq : (Polynomial.X ^ q + R).degree = (q : WithBot ℕ) := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt hdegR, Polynomial.degree_X_pow]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq

lemma recipDenPoly_eq_prod (q : ℕ) (hq : 1 ≤ q) :
    recipDenPoly q = ∏ j ∈ Finset.Icc 1 q, (Polynomial.X - Polynomial.C (alpha q j)) := by
  set P : Polynomial ℝ := ∏ j ∈ Finset.Icc 1 q, (Polynomial.X - Polynomial.C (alpha q j))
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)
  have hP_deg : P.natDegree = q := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
    simp [Nat.card_Icc]
  have hdvd : P ∣ recipDenPoly q := by
    apply Finset.prod_dvd_of_coprime
    · intro j₁ hj₁ j₂ hj₂ hne
      have hne_a : alpha q j₁ ≠ alpha q j₂ := fun h =>
        hne (alpha_injOn q (Finset.mem_coe.mpr hj₁) (Finset.mem_coe.mpr hj₂) h)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne_a))
    · intro j hj
      exact Polynomial.dvd_iff_isRoot.mpr (recipDenPoly_eval_alpha q j hq hj)
  rcases hdvd with ⟨R, hR⟩
  have ⟨hQ_monic, hQ_deg⟩ := recipDenPoly_monic_and_natDegree q
  have hR_ne : R ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hR
    exact hQ_monic.ne_zero hR
  have hR_deg : R.natDegree = 0 := by
    have h := congrArg Polynomial.natDegree hR
    rw [hQ_deg, Polynomial.natDegree_mul hP_monic.ne_zero hR_ne, hP_deg] at h
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg] at hR
  have hlc := congrArg Polynomial.leadingCoeff hR
  rw [hQ_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff,
    Polynomial.leadingCoeff_C, one_mul] at hlc
  rw [← hlc, map_one, mul_one] at hR
  exact hR

lemma rowDenPoly_map_eq_prod (q : ℕ) (hq : 1 ≤ q) :
    (rowDenPoly q).map (Int.castRingHom ℝ) =
      ∏ j ∈ Finset.Icc 1 q, (1 - Polynomial.C (alpha q j) * Polynomial.X) := by
  set L : Polynomial ℝ := (rowDenPoly q).map (Int.castRingHom ℝ)
  set R : Polynomial ℝ := ∏ j ∈ Finset.Icc 1 q, (1 - Polynomial.C (alpha q j) * Polynomial.X)
  have heval : ∀ x : ℝ, x ≠ 0 → L.eval x = R.eval x := by
    intro x hx
    have hL : L.eval x = ∑ s ∈ Finset.range (q + 1),
        (-1 : ℝ) ^ s * (Nat.choose (2 * q - s) s : ℝ) * x ^ s := by
      simp [L, rowDenPoly, Polynomial.eval_map, Polynomial.eval₂_finset_sum,
        Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_one]
    have hR : R.eval x = ∏ j ∈ Finset.Icc 1 q, (1 - alpha q j * x) := by
      simp [R, Polynomial.eval_prod]
    rw [hL, hR]
    have hfactor : ∑ s ∈ Finset.range (q + 1),
        (-1 : ℝ) ^ s * (Nat.choose (2 * q - s) s : ℝ) * x ^ s =
        x ^ q * (recipDenPoly q).eval x⁻¹ := by
      simp only [recipDenPoly, Polynomial.eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' : s ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hpow : x ^ q * (x⁻¹) ^ (q - s) = x ^ s := by
        rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hx), ← pow_add]
        congr 1
        omega
      calc (-1 : ℝ) ^ s * (Nat.choose (2 * q - s) s : ℝ) * x ^ s
          = (-1 : ℝ) ^ s * (Nat.choose (2 * q - s) s : ℝ) * (x ^ q * (x⁻¹) ^ (q - s)) := by
            rw [hpow]
        _ = x ^ q * ((-1 : ℝ) ^ s * (Nat.choose (2 * q - s) s : ℝ) * (x⁻¹) ^ (q - s)) := by
            ring
    rw [hfactor, recipDenPoly_eq_prod q hq]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hcard : (Finset.Icc 1 q).card = q := by simp
    have hxq : x ^ q = ∏ _j ∈ Finset.Icc 1 q, x := by rw [Finset.prod_const, hcard]
    rw [hxq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    field_simp [hx]
  by_contra hne
  have hsub : L - R ≠ 0 := sub_ne_zero.mpr hne
  set k : ℕ := (L - R).roots.toFinset.card + 1
  set S : Finset ℝ := (Finset.range k).image (fun n : ℕ => ((n + 1 : ℕ) : ℝ))
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range k
    · intro a b hab
      have : a + 1 = b + 1 := Nat.cast_injective hab
      omega
  have hSsub : S ⊆ (L - R).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub]
    have hnpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [heval _ hnpos, sub_self]
  have hle := Finset.card_le_card hSsub
  rw [hScard] at hle
  omega

lemma rowNumPoly_eq_deriv (q : ℕ) :
    rowNumPoly q =
      Polynomial.C (q : ℤ) * rowDenPoly q - Polynomial.X * (rowDenPoly q).derivative := by
  unfold rowNumPoly rowDenPoly
  rw [Polynomial.derivative_sum]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ]
  have hlast : Polynomial.C (q : ℤ) *
        (Polynomial.C ((-1 : ℤ) ^ q * (Nat.choose (2 * q - q) q : ℤ)) * Polynomial.X ^ q) -
      Polynomial.X *
        (Polynomial.C ((-1 : ℤ) ^ q * (Nat.choose (2 * q - q) q : ℤ)) * Polynomial.X ^ q).derivative = 0 := by
    rw [Polynomial.derivative_C_mul_X_pow]
    rcases q with _ | q'
    · simp
    · simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Polynomial.C_mul, Polynomial.C_eq_natCast]
      ring
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r < q := Finset.mem_range.mp hr
  rw [Polynomial.derivative_C_mul_X_pow]
  rcases r with _ | r'
  · simp
  · have hcast : (((q - (r' + 1) : ℕ) : ℤ)) = (q : ℤ) - ((r' + 1 : ℕ) : ℤ) := by omega
    rw [hcast]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, map_sub, map_mul, map_natCast]
    have hX : Polynomial.X * (Polynomial.X ^ r' : Polynomial ℤ) = Polynomial.X ^ (r' + 1) := by
      rw [pow_succ']
    calc (Polynomial.C (q : ℤ) - Polynomial.C ((r' + 1 : ℕ) : ℤ)) *
            Polynomial.C ((-1 : ℤ) ^ (r' + 1)) * Polynomial.C (Nat.choose (2 * q - (r' + 1)) (r' + 1) : ℤ) *
            Polynomial.X ^ (r' + 1)
        = Polynomial.C (q : ℤ) *
            (Polynomial.C ((-1 : ℤ) ^ (r' + 1)) * Polynomial.C (Nat.choose (2 * q - (r' + 1)) (r' + 1) : ℤ) *
              Polynomial.X ^ (r' + 1)) -
          Polynomial.C ((r' + 1 : ℕ) : ℤ) *
            Polynomial.C ((-1 : ℤ) ^ (r' + 1)) * Polynomial.C (Nat.choose (2 * q - (r' + 1)) (r' + 1) : ℤ) *
            (Polynomial.X * Polynomial.X ^ r') := by rw [hX]; ring
      _ = _ := by
          simp only [Polynomial.C_mul, Polynomial.C_eq_natCast]
          ring

lemma prod_deriv_identity (S : Finset ℕ) (f : ℕ → ℝ) :
    Polynomial.C (S.card : ℝ) * (∏ j ∈ S, (1 - Polynomial.C (f j) * Polynomial.X)) -
      Polynomial.X * (∏ j ∈ S, (1 - Polynomial.C (f j) * Polynomial.X)).derivative =
    ∑ j ∈ S, ∏ k ∈ S.erase j, (1 - Polynomial.C (f k) * Polynomial.X) := by
  rw [Polynomial.derivative_prod_finset]
  have h1 : Polynomial.C (S.card : ℝ) * (∏ j ∈ S, (1 - Polynomial.C (f j) * Polynomial.X)) =
      ∑ j ∈ S, (∏ k ∈ S.erase j, (1 - Polynomial.C (f k) * Polynomial.X)) *
        (1 - Polynomial.C (f j) * Polynomial.X) := by
    have hcard : Polynomial.C (S.card : ℝ) * (∏ j ∈ S, (1 - Polynomial.C (f j) * Polynomial.X)) =
        ∑ _j ∈ S, (∏ k ∈ S, (1 - Polynomial.C (f k) * Polynomial.X)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hcard]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_comm]
    exact (Finset.mul_prod_erase S (fun k => 1 - Polynomial.C (f k) * Polynomial.X) hj).symm
  rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hder : (1 - Polynomial.C (f j) * Polynomial.X).derivative = - Polynomial.C (f j) := by
    simp
  rw [hder]
  ring

lemma geom_powerSeries_mul (a : ℝ) :
    (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun n => a ^ n) = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases n with
  | zero =>
    simp
  | succ m =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    simp [pow_succ']

lemma rowDenPoly_constantCoeff (q : ℕ) :
    PowerSeries.constantCoeff (rowDenPoly q : PowerSeries ℤ) = 1 := by
  rw [Polynomial.constantCoeff_coe]
  simp only [rowDenPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro s _ hs
    simp [Ne.symm hs]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos q)) h

lemma part1b (q : ℕ) (hq : 1 ≤ q) (n : ℕ) :
    (rowEntry q n : ℝ) =
      (2 : ℝ) ^ (2 * n) * ∑ j ∈ Finset.Icc 1 q,
        (Real.cos ((j : ℝ) * Real.pi / (2 * (q : ℝ) + 1))) ^ (2 * n) := by
  let φ : ℤ →+* ℝ := Int.castRingHom ℝ
  have hinv_int : (rowDenPoly q : PowerSeries ℤ) * rowDenInv q = 1 :=
    PowerSeries.mul_invOfUnit (rowDenPoly q : PowerSeries ℤ) 1 (by simpa using rowDenPoly_constantCoeff q)
  have hinv_real : ((rowDenPoly q).map φ : PowerSeries ℝ) * (rowDenInv q).map φ = 1 := by
    have h := congrArg (PowerSeries.map φ) hinv_int
    simp only [map_mul, map_one, Polynomial.coe_mapRingHom] at h
    simpa [Polynomial.coe_mapRingHom] using h
  set D_poly : Polynomial ℝ := (rowDenPoly q).map φ
  set N_poly : Polynomial ℝ := (rowNumPoly q).map φ
  have hD_prod : D_poly = ∏ j ∈ Finset.Icc 1 q, (1 - Polynomial.C (alpha q j) * Polynomial.X) :=
    rowDenPoly_map_eq_prod q hq
  have hN_sum : N_poly = ∑ j ∈ Finset.Icc 1 q,
      ∏ k ∈ (Finset.Icc 1 q).erase j, (1 - Polynomial.C (alpha q k) * Polynomial.X) := by
    have h1 := congrArg (Polynomial.map φ) (rowNumPoly_eq_deriv q)
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      ← Polynomial.derivative_map] at h1
    have hcard : ((Finset.Icc 1 q).card : ℝ) = φ (q : ℤ) := by simp [φ]
    rw [show N_poly = (rowNumPoly q).map φ from rfl, h1, ← hcard]
    change Polynomial.C ((Finset.Icc 1 q).card : ℝ) * D_poly - Polynomial.X * D_poly.derivative = _
    rw [hD_prod]
    exact prod_deriv_identity (Finset.Icc 1 q) (alpha q)
  set S_ps : PowerSeries ℝ := ∑ j ∈ Finset.Icc 1 q, PowerSeries.mk (fun k => (alpha q j) ^ k)
  have hcoe_sum : ∀ (S : Finset ℕ) (f : ℕ → Polynomial ℝ),
      ((∑ j ∈ S, f j : Polynomial ℝ) : PowerSeries ℝ) = ∑ j ∈ S, (f j : PowerSeries ℝ) := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hcoe_prod : ∀ (S : Finset ℕ) (f : ℕ → Polynomial ℝ),
      ((∏ j ∈ S, f j : Polynomial ℝ) : PowerSeries ℝ) = ∏ j ∈ S, (f j : PowerSeries ℝ) := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.prod_insert ha, ih]
  have hSD : S_ps * (D_poly : PowerSeries ℝ) = (N_poly : PowerSeries ℝ) := by
    rw [Finset.sum_mul, hD_prod, hN_sum, hcoe_prod, hcoe_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hcoe_prod]
    simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X]
    rw [← Finset.mul_prod_erase _ _ hj, ← mul_assoc, mul_comm (PowerSeries.mk _),
      geom_powerSeries_mul (alpha q j), one_mul]
  have hS_eq : S_ps = ((rowNumPoly q : PowerSeries ℤ) * rowDenInv q).map φ := by
    calc S_ps
        = S_ps * ((D_poly : PowerSeries ℝ) * (rowDenInv q).map φ) := by rw [hinv_real, mul_one]
      _ = (S_ps * (D_poly : PowerSeries ℝ)) * (rowDenInv q).map φ := by rw [mul_assoc]
      _ = (N_poly : PowerSeries ℝ) * (rowDenInv q).map φ := by rw [hSD]
      _ = ((rowNumPoly q : PowerSeries ℤ) * rowDenInv q).map φ := by
          simp [N_poly, map_mul, Polynomial.coe_mapRingHom]
  have hcoeff := congrArg (PowerSeries.coeff n) hS_eq
  rw [PowerSeries.coeff_map] at hcoeff
  simp only [S_ps, map_sum, PowerSeries.coeff_mk, φ, Int.coe_castRingHom] at hcoeff
  change ∑ j ∈ Finset.Icc 1 q, (alpha q j) ^ n = (rowEntry q n : ℝ) at hcoeff
  rw [← hcoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold alpha
  rw [mul_pow, ← pow_mul]
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
    rw [pow_mul]
    norm_num
  rw [h4]

lemma part1a :
    ¬ ∀ q ≥ 1, ∀ n : ℕ,
      (rowEntry q n : ℝ) =
        (2 : ℝ) ^ (2 * n) * ∑ j ∈ Finset.Icc 1 (n + 1),
          (Real.cos ((j : ℝ) * Real.pi / (2 * (q : ℝ) + 1))) ^ (2 * n) := by
  intro h
  have h1 := h 1 le_rfl 1
  have h2 := part1b 1 le_rfl 1
  rw [h2] at h1
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  simp only [hIcc1, hIcc2, Finset.sum_singleton, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    Nat.cast_one, Nat.cast_ofNat] at h1
  have hcos1 : Real.cos (1 * Real.pi / (2 * 1 + 1)) = 1 / 2 := by
    have : (1 : ℝ) * Real.pi / (2 * 1 + 1) = Real.pi / 3 := by ring
    rw [this, Real.cos_pi_div_three]
  have hcos2 : Real.cos (2 * Real.pi / (2 * 1 + 1)) = -(1 / 2) := by
    have : (2 : ℝ) * Real.pi / (2 * 1 + 1) = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [hcos1, hcos2] at h1
  norm_num at h1

lemma rowEntry_linear_for_large_q (q n : ℕ) (hq : 1 ≤ q) (hbig : n < 2 * q + 1) :
    (2 : ℤ) ^ (2 * n) + 2 * rowEntry q n = (Nat.choose (2 * n) n : ℤ) * (2 * q + 1) := by
  have hreal : ((2 : ℤ) ^ (2 * n) + 2 * rowEntry q n : ℝ) =
      ((Nat.choose (2 * n) n : ℤ) * (2 * q + 1) : ℝ) := by
    have h1b := part1b q hq n
    set N : ℕ := 2 * q + 1
    have hN_pos : 0 < N := by omega
    have hsum_symm : ((2 : ℝ) ^ (2 * n) + 2 * (rowEntry q n : ℝ)) =
        ∑ j ∈ Finset.range N, (2 * Real.cos ((j : ℝ) * Real.pi / (N : ℝ))) ^ (2 * n) := by
      have hsplit : Finset.range N = insert 0 (Finset.Icc 1 q ∪ Finset.Icc (q + 1) (2 * q)) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      rw [Finset.sum_union (Finset.disjoint_left.mpr (by intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega))]
      have h0 : (2 * Real.cos ((0 : ℕ) * Real.pi / (N : ℝ))) ^ (2 * n) = (2 : ℝ) ^ (2 * n) := by
        simp
      rw [h0]
      have hbij : ∑ j ∈ Finset.Icc (q + 1) (2 * q),
            (2 * Real.cos ((j : ℝ) * Real.pi / (N : ℝ))) ^ (2 * n) =
          ∑ j ∈ Finset.Icc 1 q,
            (2 * Real.cos ((j : ℝ) * Real.pi / (N : ℝ))) ^ (2 * n) := by
        refine Finset.sum_bij (fun j _ => N - j) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_Icc] at hj ⊢
          omega
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_Icc] at hj₁ hj₂
          omega
        · intro k hk
          refine ⟨N - k, ?_, ?_⟩
          · simp only [Finset.mem_Icc] at hk ⊢
            omega
          · simp only [Finset.mem_Icc] at hk
            omega
        · intro j hj
          have hj_le : j ≤ N := by
            simp only [Finset.mem_Icc] at hj
            omega
          have harg : ((N - j : ℕ) : ℝ) * Real.pi / (N : ℝ) =
              Real.pi - (j : ℝ) * Real.pi / (N : ℝ) := by
            rw [Nat.cast_sub hj_le]
            have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
            field_simp [hN_ne]
          rw [harg, Real.cos_pi_sub]
          have heven : Even (2 * n) := even_two_mul n
          rw [mul_neg, heven.neg_pow]
      rw [hbij]
      have h1b' : (rowEntry q n : ℝ) =
          ∑ j ∈ Finset.Icc 1 q, (2 * Real.cos ((j : ℝ) * Real.pi / (N : ℝ))) ^ (2 * n) := by
        rw [h1b, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow]
        have hNcast : (N : ℝ) = 2 * (q : ℝ) + 1 := by simp [N]
        rw [hNcast]
      rw [h1b']
      ring
    have hcomplex : (∑ j ∈ Finset.range N,
        ((2 * Real.cos ((j : ℝ) * Real.pi / (N : ℝ))) ^ (2 * n) : ℂ)) =
        ((Nat.choose (2 * n) n : ℂ) * (N : ℂ)) := by
      have hterm : ∀ j : ℕ,
          ((2 * Real.cos ((j : ℝ) * Real.pi / (N : ℝ))) ^ (2 * n) : ℂ) =
          ∑ k ∈ Finset.range (2 * n + 1),
            (Nat.choose (2 * n) k : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (j : ℂ) / (N : ℂ)) := by
        intro j
        set θ : ℂ := (j : ℂ) * Real.pi / (N : ℂ)
        have h2cos : (2 * Real.cos ((j : ℝ) * Real.pi / (N : ℝ)) : ℂ) =
            Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I)) := by
          have hcos := Complex.cos_ofReal_re ((j : ℝ) * Real.pi / (N : ℝ))
          rw [show ((Real.cos ((j : ℝ) * Real.pi / (N : ℝ))) : ℂ) = Complex.cos θ by
            simp [θ, Complex.ofReal_cos]]
          rw [Complex.cos]
          ring
        rw [h2cos, add_pow]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
        rw [mul_comm (Complex.exp _)]
        congr 1
        congr 1
        simp only [θ, Int.cast_sub, Int.cast_natCast]
        have hsub : ((2 * n - k : ℕ) : ℂ) = 2 * (n : ℂ) - (k : ℂ) := by
          rw [Nat.cast_sub hk']
          push_cast
          ring
        rw [hsub]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hinner : ∀ k ∈ Finset.range (2 * n + 1),
          (∑ j ∈ Finset.range N,
            (Nat.choose (2 * n) k : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (j : ℂ) / (N : ℂ))) =
          if k = n then (Nat.choose (2 * n) n : ℂ) * (N : ℂ) else 0 := by
        intro k hk
        rw [← Finset.mul_sum, root_of_unity_sum N hN_pos ((k : ℤ) - (n : ℤ))]
        have hk' : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hiff : (N : ℤ) ∣ ((k : ℤ) - (n : ℤ)) ↔ k = n := by
          constructor
          · rintro ⟨m, hm⟩
            have h1 : -((N : ℤ)) < (k : ℤ) - (n : ℤ) := by omega
            have h2 : (k : ℤ) - (n : ℤ) < (N : ℤ) := by omega
            have hm0 : m = 0 := by nlinarith
            subst hm0
            omega
          · rintro rfl
            simp
        by_cases hkn : k = n
        · subst hkn
          simp
        · have hndiv : ¬ ((N : ℤ) ∣ ((k : ℤ) - (n : ℤ))) := fun h => hkn (hiff.mp h)
          simp [hkn, hndiv]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      have hn_mem : n ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
      simp [hn_mem]
    have hre := congrArg Complex.re hcomplex
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, mul_zero, sub_zero] at hre
    have hre' : ∑ j ∈ Finset.range N, (2 * Real.cos ((j : ℝ) * Real.pi / (N : ℝ))) ^ (2 * n) =
        (Nat.choose (2 * n) n : ℝ) * (N : ℝ) := by
      have hcast : ∀ j : ℕ,
          (((2 * Real.cos ((j : ℝ) * Real.pi / (N : ℝ))) ^ (2 * n) : ℂ)).re =
            (2 * Real.cos ((j : ℝ) * Real.pi / (N : ℝ))) ^ (2 * n) := by
        intro j
        exact_mod_cast Complex.ofReal_re ((2 * Real.cos ((j : ℝ) * Real.pi / (N : ℝ))) ^ (2 * n))
      simp_rw [hcast] at hre
      exact hre
    push_cast
    rw [hsum_symm, hre']
    simp [N]
  exact_mod_cast hreal

lemma part2 (n : ℕ) :
    ∃ H : Polynomial ℤ,
      ((1 - PowerSeries.X : PowerSeries ℤ) ^ 2) * colGF n = (H : PowerSeries ℤ) := by
  set F : PowerSeries ℤ := ((1 - PowerSeries.X : PowerSeries ℤ) ^ 2) * colGF n
  have hzero : ∀ k : ℕ, n + 2 ≤ k → PowerSeries.coeff k F = 0 := by
    intro k hk
    have hF_eq : F = colGF n - PowerSeries.C 2 * (PowerSeries.X * colGF n) +
        PowerSeries.X * (PowerSeries.X * colGF n) := by
      simp only [F]
      have h2 : (PowerSeries.C (2 : ℤ) : PowerSeries ℤ) = 2 := map_ofNat _ 2
      rw [h2]
      ring
    rw [hF_eq, map_add, map_sub, PowerSeries.coeff_C_mul]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    simp only [colGF, PowerSeries.coeff_mk]
    have h1 := rowEntry_linear_for_large_q (m + 3) n (by omega) (by omega)
    have h2 := rowEntry_linear_for_large_q (m + 2) n (by omega) (by omega)
    have h3 := rowEntry_linear_for_large_q (m + 1) n (by omega) (by omega)
    push_cast at h1 h2 h3
    have hr1 : rowEntry (m + 2 + 1) n = rowEntry (m + 3) n := rfl
    have hr2 : rowEntry (m + 1 + 1) n = rowEntry (m + 2) n := rfl
    rw [hr1, hr2]
    linarith
  refine ⟨∑ k ∈ Finset.range (n + 2), Polynomial.C (PowerSeries.coeff k F) * Polynomial.X ^ k, ?_⟩
  ext k
  rw [Polynomial.coeff_coe]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < n + 2
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [Ne.symm hjk]
    · intro h
      exact absurd (Finset.mem_range.mpr hk) h
  · rw [hzero k (by omega)]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j < n + 2 := Finset.mem_range.mp hj
    have hne : k ≠ j := by omega
    simp [hne]

def pathAdj (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if Int.natAbs ((i : ℤ) - (j : ℤ)) = 1 then 1 else 0

def pathWalks (m L : ℕ) (u v : Fin m) : Type :=
  { w : Fin (L + 1) → Fin m //
    w 0 = u ∧ w ⟨L, Nat.lt_succ_self L⟩ = v ∧
    ∀ t : Fin L, Int.natAbs ((w t.castSucc : ℤ) - (w t.succ : ℤ)) = 1 }

noncomputable instance (m L : ℕ) (u v : Fin m) : Fintype (pathWalks m L u v) := by
  classical
  unfold pathWalks
  infer_instance

lemma pathAdj_pow_eq_card_walks (m L : ℕ) (u v : Fin m) :
    ((pathAdj m) ^ L) u v = (Fintype.card (pathWalks m L u v) : ℝ) := by
  classical
  induction L generalizing v with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      simp only [ite_true]
      have hcard : Fintype.card (pathWalks m 0 u u) = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨fun _ => u, rfl, rfl, fun t => Fin.elim0 t⟩, ?_⟩
        rintro ⟨w, hw0, _, _⟩
        apply Subtype.ext
        funext i
        have hi : i = 0 := Fin.eq_zero i
        simpa [hi] using hw0
      simp [hcard]
    · simp only [huv, ite_false]
      have hcard : Fintype.card (pathWalks m 0 u v) = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨w, hw0, hw1, _⟩ => huv (hw0.symm.trans hw1)⟩
      simp [hcard]
  | succ L ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    have hstep : ∀ x : Fin m,
        (Fintype.card (pathWalks m L u x) : ℝ) * pathAdj m x v =
          if Int.natAbs ((x : ℤ) - (v : ℤ)) = 1 then (Fintype.card (pathWalks m L u x) : ℝ) else 0 := by
      intro x
      simp [pathAdj]
    simp_rw [hstep]
    rw [← Finset.sum_filter]
    have hcard_eq : Fintype.card (pathWalks m (L + 1) u v) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin m => Int.natAbs ((x : ℤ) - (v : ℤ)) = 1),
          Fintype.card (pathWalks m L u x) := by
      have hequiv : pathWalks m (L + 1) u v ≃
          Σ x : { x : Fin m // Int.natAbs ((x : ℤ) - (v : ℤ)) = 1 }, pathWalks m L u x.1 :=
        { toFun := fun ⟨w, hw0, hwL, hstep⟩ =>
            ⟨⟨w ⟨L, by omega⟩, by
              have h := hstep ⟨L, Nat.lt_succ_self L⟩
              simpa [hwL] using h⟩,
             ⟨fun i => w i.castSucc, hw0, rfl, fun t => hstep t.castSucc⟩⟩
          invFun := fun ⟨⟨x, hx⟩, ⟨w, hw0, hwL, hstep⟩⟩ =>
            ⟨fun i => if h : (i : ℕ) < L + 1 then w ⟨i, h⟩ else v,
             by simp [hw0],
             by simp,
             fun t => by
               by_cases ht : (t : ℕ) < L
               · have h1 : (t.castSucc : ℕ) < L + 1 := by simp; omega
                 have h2 : (t.succ : ℕ) < L + 1 := by simp; omega
                 simp only [h1, h2, ↓reduceDIte]
                 exact hstep ⟨t, ht⟩
               · have ht_eq : (t : ℕ) = L := by omega
                 have h1 : (t.castSucc : ℕ) < L + 1 := by simp; omega
                 have h2 : ¬ ((t.succ : ℕ) < L + 1) := by simp; omega
                 simp only [h1, h2, ↓reduceDIte]
                 have hw_eq : w ⟨(t.castSucc : ℕ), h1⟩ = x := by
                   have hidx : (⟨(t.castSucc : ℕ), h1⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ := by
                     ext; simp [ht_eq]
                   rw [hidx, hwL]
                 rw [hw_eq]
                 exact hx⟩
          left_inv := fun ⟨w, hw0, hwL, hstep⟩ => by
            apply Subtype.ext
            funext i
            by_cases hi : (i : ℕ) < L + 1
            · simp [hi]
            · have hi_eq : i = ⟨L + 1, Nat.lt_succ_self (L + 1)⟩ := by ext; simp; omega
              simp [hi, hi_eq, hwL]
          right_inv := fun ⟨⟨x, hx⟩, ⟨w, hw0, hwL, hstep⟩⟩ => by
            have hsigma_eq : ∀ {a b : { x : Fin m // Int.natAbs ((x : ℤ) - (v : ℤ)) = 1 }}
                {p : pathWalks m L u a.1} {q : pathWalks m L u b.1},
                a.1 = b.1 → p.1 = q.1 →
                (⟨a, p⟩ : Σ x : { x : Fin m // Int.natAbs ((x : ℤ) - (v : ℤ)) = 1 }, pathWalks m L u x.1) = ⟨b, q⟩ := by
              rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨p, hp⟩ ⟨q, hq⟩ hab hpq
              subst hab
              subst hpq
              rfl
            apply hsigma_eq
            · simpa using hwL
            · funext i
              simp [i.isLt] }
      rw [Fintype.card_congr hequiv, Fintype.card_sigma]
      exact (Finset.sum_subtype
        (Finset.univ.filter (fun x : Fin m => Int.natAbs ((x : ℤ) - (v : ℤ)) = 1))
        (fun x => by simp) (fun x => Fintype.card (pathWalks m L u x))).symm
    rw [hcard_eq, Nat.cast_sum]

lemma closedEvenWalksPath_eq_trace (m n : ℕ) :
    (closedEvenWalksPath m n : ℝ) = Matrix.trace ((pathAdj m) ^ (2 * n)) := by
  classical
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, pathAdj_pow_eq_card_walks]
  rw [← Nat.cast_sum]
  congr 1
  unfold closedEvenWalksPath
  have hequiv : { w : Fin (2 * n + 1) → Fin m //
      w 0 = w ⟨2 * n, Nat.lt_succ_self _⟩ ∧
      ∀ t : Fin (2 * n), Int.natAbs ((w t.castSucc : ℤ) - (w t.succ : ℤ)) = 1 } ≃
      Σ u : Fin m, pathWalks m (2 * n) u u :=
    { toFun := fun ⟨w, hclosed, hstep⟩ => ⟨w 0, ⟨w, rfl, hclosed.symm, hstep⟩⟩
      invFun := fun ⟨_, ⟨w, hw0, hwL, hstep⟩⟩ => ⟨w, hw0.trans hwL.symm, hstep⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨u, ⟨w, hw0, hwL, hstep⟩⟩ => by
        subst hw0
        rfl }
  rw [Fintype.card_congr hequiv, Fintype.card_sigma]

noncomputable def pathEigVec (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i k =>
    Real.sqrt (2 / ((m : ℝ) + 1)) *
      Real.sin (((k : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1))

noncomputable def pathEigVal (m : ℕ) (k : Fin m) : ℝ :=
  2 * Real.cos (((k : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1))

lemma pathAdj_mul_eigVec (m : ℕ) :
    pathAdj m * pathEigVec m = pathEigVec m * Matrix.diagonal (pathEigVal m) := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  set c : ℝ := Real.sqrt (2 / ((m : ℝ) + 1))
  set θ : ℝ := ((k : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)
  have hsin_sum : ∑ j : Fin m,
      (if Int.natAbs ((i : ℤ) - (j : ℤ)) = 1 then (1 : ℝ) else 0) *
        Real.sin (((j : ℕ) + 1 : ℝ) * θ) =
      Real.sin ((i : ℝ) * θ) + Real.sin (((i : ℕ) + 2 : ℝ) * θ) := by
    have hsplit : ∀ j : Fin m,
        (if Int.natAbs ((i : ℤ) - (j : ℤ)) = 1 then (1 : ℝ) else 0) *
          Real.sin (((j : ℕ) + 1 : ℝ) * θ) =
        (if (j : ℕ) + 1 = (i : ℕ) then Real.sin (((j : ℕ) + 1 : ℝ) * θ) else 0) +
        (if (i : ℕ) + 1 = (j : ℕ) then Real.sin (((j : ℕ) + 1 : ℝ) * θ) else 0) := by
      intro j
      have hiff : Int.natAbs ((i : ℤ) - (j : ℤ)) = 1 ↔
          (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) := by omega
      by_cases h1 : (j : ℕ) + 1 = (i : ℕ)
      · have h2 : ¬ ((i : ℕ) + 1 = (j : ℕ)) := by omega
        have h3 : Int.natAbs ((i : ℤ) - (j : ℤ)) = 1 := hiff.mpr (Or.inl h1)
        simp [h1, h2, h3]
      · by_cases h2 : (i : ℕ) + 1 = (j : ℕ)
        · have h3 : Int.natAbs ((i : ℤ) - (j : ℤ)) = 1 := hiff.mpr (Or.inr h2)
          simp [h1, h2, h3]
        · have h3 : ¬ (Int.natAbs ((i : ℤ) - (j : ℤ)) = 1) := by
            intro h; rcases hiff.mp h with ha | hb <;> contradiction
          simp [h1, h2, h3]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    congr 1
    · by_cases hi : 0 < (i : ℕ)
      · rw [Finset.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin m)]
        · have h1 : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
          simp only [h1, ↓reduceIte]
          congr 1
          have h2 : (((i : ℕ) - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ (i : ℕ))]
            push_cast
            ring
          rw [h2]
        · intro j _ hne
          have h1 : ¬ ((j : ℕ) + 1 = (i : ℕ)) := by
            intro h; exact hne (Fin.ext (by simp; omega))
          simp [h1]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hi0 : (i : ℕ) = 0 := by omega
        rw [Finset.sum_eq_zero]
        · simp [hi0]
        · intro j _; simp [hi0]
    · by_cases hi : (i : ℕ) + 1 < m
      · rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, hi⟩ : Fin m)]
        · simp only [↓reduceIte]
          congr 1
          push_cast
          ring
        · intro j _ hne
          have h1 : ¬ ((i : ℕ) + 1 = (j : ℕ)) := by
            intro h; exact hne (Fin.ext (by simp; omega))
          simp [h1]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have him : (i : ℕ) + 1 = m := by omega
        rw [Finset.sum_eq_zero]
        · have harg : (((i : ℕ) + 2 : ℝ) * θ) = (((k : ℕ) + 1 : ℕ) : ℝ) * Real.pi := by
            simp only [θ]
            have h1 : ((i : ℕ) + 2 : ℝ) = (m : ℝ) + 1 := by
              exact_mod_cast (by omega : (i : ℕ) + 2 = m + 1)
            rw [h1]
            have hne : (m : ℝ) + 1 ≠ 0 := by positivity
            push_cast
            field_simp [hne]
          rw [harg, Real.sin_nat_mul_pi]
        · intro j _
          have h1 : ¬ ((i : ℕ) + 1 = (j : ℕ)) := by omega
          simp [h1]
  have hLHS : ∑ j : Fin m, pathAdj m i j * pathEigVec m j k =
      c * (Real.sin ((i : ℝ) * θ) + Real.sin (((i : ℕ) + 2 : ℝ) * θ)) := by
    rw [← hsin_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [pathAdj, pathEigVec, Matrix.of_apply, c, θ]
    have harg : ((k : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1) =
        ((j : ℕ) + 1 : ℝ) * (((k : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) := by ring
    rw [harg]
    ring
  rw [hLHS]
  simp only [pathEigVec, pathEigVal, Matrix.of_apply]
  have harg : ((k : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1) =
      ((i : ℕ) + 1 : ℝ) * θ := by
    simp only [θ]; ring
  rw [harg]
  have htrig : Real.sin ((i : ℝ) * θ) + Real.sin (((i : ℕ) + 2 : ℝ) * θ) =
      2 * Real.cos θ * Real.sin (((i : ℕ) + 1 : ℝ) * θ) := by
    have ha : ((i : ℝ) * θ) = ((i : ℕ) + 1 : ℝ) * θ - θ := by ring
    have hb : (((i : ℕ) + 2 : ℝ) * θ) = ((i : ℕ) + 1 : ℝ) * θ + θ := by ring
    rw [ha, hb, Real.sin_sub, Real.sin_add]
    ring
  rw [htrig]
  simp only [c, θ]
  ring

lemma cos_root_sum_even (M : ℕ) (hM : 0 < M) (d : ℤ) (hd_lt : Int.natAbs d < 2 * M) :
    ∑ r ∈ Finset.range (2 * M), Real.cos ((d : ℝ) * (r : ℝ) * Real.pi / (M : ℝ)) =
      if d = 0 then (2 * M : ℝ) else 0 := by
  have h2M_pos : 0 < 2 * M := by omega
  have hcomplex := root_of_unity_sum (2 * M) h2M_pos d
  have hre := congrArg Complex.re hcomplex
  have hterm : ∀ r : ℕ,
      (Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (r : ℂ) / ((2 * M : ℕ) : ℂ))).re =
      Real.cos ((d : ℝ) * (r : ℝ) * Real.pi / (M : ℝ)) := by
    intro r
    have harg : (2 * Real.pi * Complex.I * (d : ℂ) * (r : ℂ) / ((2 * M : ℕ) : ℂ)) =
        (((d : ℝ) * (r : ℝ) * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
      field_simp [hM_ne]
    rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [Complex.re_sum] at hre
  simp_rw [hterm] at hre
  rw [hre]
  have hdiv : ((2 * M : ℕ) : ℤ) ∣ d ↔ d = 0 := by
    constructor
    · rintro ⟨t, ht⟩
      have h1 : -((2 * M : ℕ) : ℤ) < d := by omega
      have h2 : d < ((2 * M : ℕ) : ℤ) := by omega
      have ht0 : t = 0 := by nlinarith
      subst ht0
      omega
    · rintro rfl
      simp
  by_cases hd0 : d = 0
  · subst hd0
    simp
  · have hndiv : ¬ (((2 * M : ℕ) : ℤ) ∣ d) := fun h => hd0 (hdiv.mp h)
    push_cast at hndiv
    simp [hd0, hndiv]

lemma pathEigVec_transpose_mul (m : ℕ) :
    (pathEigVec m).transpose * pathEigVec m = 1 := by
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  set M : ℕ := m + 1
  have hM_pos : 0 < M := Nat.succ_pos m
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hsqrt : Real.sqrt (2 / (M : ℝ)) * Real.sqrt (2 / (M : ℝ)) = 2 / (M : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hLHS : ∑ i : Fin m, (pathEigVec m).transpose k i * pathEigVec m i l =
      (1 / (M : ℝ)) * ∑ i : Fin m,
        (Real.cos ((((k : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℝ) * ((i : ℕ) + 1 : ℝ) * Real.pi / (M : ℝ)) -
         Real.cos ((((k : ℕ) + (l : ℕ) + 2 : ℤ) : ℝ) * ((i : ℕ) + 1 : ℝ) * Real.pi / (M : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.transpose_apply, pathEigVec, Matrix.of_apply]
    have hMcast : (m : ℝ) + 1 = (M : ℝ) := by simp [M]
    rw [hMcast]
    have hmul : Real.sqrt (2 / (M : ℝ)) *
          Real.sin (((k : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ) * Real.pi / (M : ℝ)) *
        (Real.sqrt (2 / (M : ℝ)) *
          Real.sin (((l : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ) * Real.pi / (M : ℝ))) =
        (1 / (M : ℝ)) *
          (2 * Real.sin (((k : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ) * Real.pi / (M : ℝ)) *
               Real.sin (((l : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ) * Real.pi / (M : ℝ))) := by
      calc _ = (Real.sqrt (2 / (M : ℝ)) * Real.sqrt (2 / (M : ℝ))) *
              (Real.sin (((k : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ) * Real.pi / (M : ℝ)) *
               Real.sin (((l : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ) * Real.pi / (M : ℝ))) := by ring
        _ = (2 / (M : ℝ)) * _ := by rw [hsqrt]
        _ = _ := by ring
    rw [hmul]
    congr 1
    set A : ℝ := ((k : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ) * Real.pi / (M : ℝ)
    set B : ℝ := ((l : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ) * Real.pi / (M : ℝ)
    have hsub : A - B = (((k : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℝ) * ((i : ℕ) + 1 : ℝ) * Real.pi / (M : ℝ) := by
      simp only [A, B]; push_cast; ring
    have hadd : A + B = (((k : ℕ) + (l : ℕ) + 2 : ℤ) : ℝ) * ((i : ℕ) + 1 : ℝ) * Real.pi / (M : ℝ) := by
      simp only [A, B]; push_cast; ring
    rw [← hsub, ← hadd, Real.cos_sub, Real.cos_add]
    ring
  rw [hLHS]
  set d₁ : ℤ := (k : ℕ) - (l : ℕ)
  set d₂ : ℤ := (k : ℕ) + (l : ℕ) + 2
  set g : ℕ → ℝ := fun r =>
    Real.cos ((d₁ : ℝ) * (r : ℝ) * Real.pi / (M : ℝ)) -
    Real.cos ((d₂ : ℝ) * (r : ℝ) * Real.pi / (M : ℝ))
  have hsum_fin : ∑ i : Fin m, g ((i : ℕ) + 1) = ∑ r ∈ Finset.Icc 1 m, g r := by
    refine Finset.sum_bij (fun (i : Fin m) _ => (i : ℕ) + 1) ?_ ?_ ?_ ?_
    · intro i _; simp only [Finset.mem_Icc]; omega
    · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      exact ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
    · intro i _; rfl
  have hsum_eq : (∑ i : Fin m,
      (Real.cos ((((k : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℝ) * ((i : ℕ) + 1 : ℝ) * Real.pi / (M : ℝ)) -
       Real.cos ((((k : ℕ) + (l : ℕ) + 2 : ℤ) : ℝ) * ((i : ℕ) + 1 : ℝ) * Real.pi / (M : ℝ)))) =
      ∑ r ∈ Finset.Icc 1 m, g r := by
    rw [← hsum_fin]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [g, d₁, d₂]
  rw [hsum_eq]
  have hdouble : 2 * ∑ r ∈ Finset.Icc 1 m, g r = ∑ r ∈ Finset.range (2 * M), g r := by
    have hsplit : Finset.range (2 * M) =
        insert 0 (insert M (Finset.Icc 1 m ∪ Finset.Icc (M + 1) (2 * M - 1))) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
      omega
    rw [hsplit]
    rw [Finset.sum_insert (by intro h; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc] at h; omega)]
    rw [Finset.sum_insert (by intro h; simp only [Finset.mem_union, Finset.mem_Icc] at h; omega)]
    rw [Finset.sum_union (Finset.disjoint_left.mpr (by intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega))]
    have hg0 : g 0 = 0 := by simp [g]
    have hgM : g M = 0 := by
      simp only [g]
      have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos_real
      have h1 : (d₁ : ℝ) * (M : ℝ) * Real.pi / (M : ℝ) = (d₁ : ℝ) * Real.pi := by field_simp [hM_ne]
      have h2 : (d₂ : ℝ) * (M : ℝ) * Real.pi / (M : ℝ) = (d₂ : ℝ) * Real.pi := by field_simp [hM_ne]
      rw [h1, h2, Real.cos_int_mul_pi, Real.cos_int_mul_pi]
      have hdiff : d₂ = d₁ + 2 * ((l : ℕ) + 1 : ℤ) := by simp [d₁, d₂]; ring
      rw [hdiff, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      have heven : (-1 : ℝ) ^ (2 * ((l : ℕ) + 1 : ℤ)) = 1 := by
        rw [zpow_mul]
        norm_num
      rw [heven, mul_one, sub_self]
    have hsymm : ∑ r ∈ Finset.Icc (M + 1) (2 * M - 1), g r = ∑ r ∈ Finset.Icc 1 m, g r := by
      refine Finset.sum_bij (fun r _ => 2 * M - r) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ heq; simp only [Finset.mem_Icc] at hr₁ hr₂; omega
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        exact ⟨2 * M - r, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        have hle : r ≤ 2 * M := by omega
        have hcos_symm : ∀ d : ℤ,
            Real.cos ((d : ℝ) * ((2 * M - r : ℕ) : ℝ) * Real.pi / (M : ℝ)) =
            Real.cos ((d : ℝ) * (r : ℝ) * Real.pi / (M : ℝ)) := by
          intro d
          have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos_real
          have harg : (d : ℝ) * ((2 * M - r : ℕ) : ℝ) * Real.pi / (M : ℝ) =
              (d : ℝ) * (2 * Real.pi) - (d : ℝ) * (r : ℝ) * Real.pi / (M : ℝ) := by
            rw [Nat.cast_sub hle]
            push_cast
            field_simp [hM_ne]
          have hsin0 : Real.sin ((d : ℝ) * (2 * Real.pi)) = 0 := by
            have : (d : ℝ) * (2 * Real.pi) = ((2 * d : ℤ) : ℝ) * Real.pi := by push_cast; ring
            rw [this, Real.sin_int_mul_pi]
          rw [harg, Real.cos_sub, Real.cos_int_mul_two_pi, hsin0]
          ring
        simp only [g, hcos_symm]
    rw [hg0, hgM, hsymm]
    ring
  have hfull : ∑ r ∈ Finset.range (2 * M), g r = if k = l then (2 * M : ℝ) else 0 := by
    simp only [g, Finset.sum_sub_distrib]
    have hd1 : Int.natAbs d₁ < 2 * M := by simp [d₁, M]; omega
    have hd2 : Int.natAbs d₂ < 2 * M := by simp [d₂, M]; omega
    rw [cos_root_sum_even M hM_pos d₁ hd1, cos_root_sum_even M hM_pos d₂ hd2]
    have hd2_ne : d₂ ≠ 0 := by simp [d₂]; omega
    rw [if_neg hd2_ne, sub_zero]
    have hd1_iff : d₁ = 0 ↔ k = l := by
      simp only [d₁, sub_eq_zero, Nat.cast_inj, Fin.ext_iff]
    by_cases hkl : k = l
    · simp [hkl, hd1_iff.mpr hkl]
    · have hd1_ne : d₁ ≠ 0 := fun h => hkl (hd1_iff.mp h)
      simp [hkl, hd1_ne]
  have hsum_val : ∑ r ∈ Finset.Icc 1 m, g r = if k = l then (M : ℝ) else 0 := by
    rw [hfull] at hdouble
    split_ifs at hdouble ⊢ <;> linarith
  rw [hsum_val]
  split_ifs
  · field_simp [ne_of_gt hM_pos_real]
  · simp

lemma pathAdj_pow_trace (m L : ℕ) :
    Matrix.trace ((pathAdj m) ^ L) = ∑ k : Fin m, (pathEigVal m k) ^ L := by
  have hU_orth : (pathEigVec m).transpose * pathEigVec m = 1 := pathEigVec_transpose_mul m
  have hU_orth' : pathEigVec m * (pathEigVec m).transpose = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin m))).mp hU_orth
  have hA : pathAdj m = pathEigVec m * Matrix.diagonal (pathEigVal m) * (pathEigVec m).transpose := by
    rw [← pathAdj_mul_eigVec m, Matrix.mul_assoc, hU_orth', Matrix.mul_one]
  have hpow : (pathAdj m) ^ L =
      pathEigVec m * (Matrix.diagonal (pathEigVal m)) ^ L * (pathEigVec m).transpose := by
    induction L with
    | zero =>
      simp [hU_orth']
    | succ L ih =>
      rw [pow_succ, ih, hA]
      calc pathEigVec m * (Matrix.diagonal (pathEigVal m)) ^ L * (pathEigVec m).transpose *
            (pathEigVec m * Matrix.diagonal (pathEigVal m) * (pathEigVec m).transpose)
          = pathEigVec m * (Matrix.diagonal (pathEigVal m)) ^ L *
            ((pathEigVec m).transpose * pathEigVec m) * Matrix.diagonal (pathEigVal m) * (pathEigVec m).transpose := by
            simp only [Matrix.mul_assoc]
        _ = pathEigVec m * ((Matrix.diagonal (pathEigVal m)) ^ L * Matrix.diagonal (pathEigVal m)) *
            (pathEigVec m).transpose := by
            rw [hU_orth, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = pathEigVec m * (Matrix.diagonal (pathEigVal m)) ^ (L + 1) * (pathEigVec m).transpose := by
            rw [pow_succ]
  rw [hpow, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_orth, Matrix.one_mul,
    Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp [Pi.pow_apply]

lemma part3 (q : ℕ) (hq : 1 ≤ q) (n : ℕ) :
    2 * rowEntry q n = (closedEvenWalksPath (2 * q) n : ℤ) := by
  have hreal : ((2 * rowEntry q n : ℤ) : ℝ) = ((closedEvenWalksPath (2 * q) n : ℤ) : ℝ) := by
    push_cast
    rw [closedEvenWalksPath_eq_trace, pathAdj_pow_trace, part1b q hq n]
    have hsum_fin : ∑ k : Fin (2 * q), (pathEigVal (2 * q) k) ^ (2 * n) =
        ∑ j ∈ Finset.Icc 1 (2 * q),
          (2 * Real.cos ((j : ℝ) * Real.pi / (2 * (q : ℝ) + 1))) ^ (2 * n) := by
      refine Finset.sum_bij (fun (k : Fin (2 * q)) _ => (k : ℕ) + 1) ?_ ?_ ?_ ?_
      · intro k _; simp only [Finset.mem_Icc]; omega
      · intro k₁ _ k₂ _ h; exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
      · intro k _
        simp only [pathEigVal]
        congr 2
        push_cast
        ring
    rw [hsum_fin]
    have hsplit : Finset.Icc 1 (2 * q) = Finset.Icc 1 q ∪ Finset.Icc (q + 1) (2 * q) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr (by intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega))]
    have hbij : ∑ j ∈ Finset.Icc (q + 1) (2 * q),
          (2 * Real.cos ((j : ℝ) * Real.pi / (2 * (q : ℝ) + 1))) ^ (2 * n) =
        ∑ j ∈ Finset.Icc 1 q,
          (2 * Real.cos ((j : ℝ) * Real.pi / (2 * (q : ℝ) + 1))) ^ (2 * n) := by
      refine Finset.sum_bij (fun j _ => 2 * q + 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        exact ⟨2 * q + 1 - k, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        have hle : j ≤ 2 * q + 1 := by omega
        have hpos : (2 * (q : ℝ) + 1) ≠ 0 := by positivity
        have harg : ((2 * q + 1 - j : ℕ) : ℝ) * Real.pi / (2 * (q : ℝ) + 1) =
            Real.pi - (j : ℝ) * Real.pi / (2 * (q : ℝ) + 1) := by
          rw [Nat.cast_sub hle]
          push_cast
          field_simp [hpos]
        rw [harg, Real.cos_pi_sub, mul_neg, (even_two_mul n).neg_pow]
    rw [hbij, ← two_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]
  exact_mod_cast hreal

end OMA.P_oeis_a185095

theorem OMA.solution : type_of% @OMA.S_oeis_a185095.main :=
  ⟨OMA.P_oeis_a185095.part1a,
   OMA.P_oeis_a185095.part1b,
   OMA.P_oeis_a185095.part2,
   OMA.P_oeis_a185095.part3⟩
