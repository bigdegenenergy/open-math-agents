import OMAStatements.S_mo_339373

open OMA.S_mo_339373

namespace OMA.P_mo_339373

noncomputable def term (i : ℕ) : ℝ := Real.sin (((i - 1).factorial : ℝ) * (Real.pi / 2) / i) ^ 2

lemma pair_dvd {a b k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hak : a ≤ k) (hbk : b ≤ k) : a * b ∣ k.factorial := by
  wlog h : a < b generalizing a b
  · rw [Nat.mul_comm]
    exact this hb ha hab.symm hbk hak (by omega)
  have hx : a ∣ (b-1).factorial := Nat.dvd_factorial ha (by omega)
  have hy : a * b ∣ b.factorial := by
    obtain ⟨c,hc⟩ := hx
    have he : b.factorial = b * (b-1).factorial := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      simp [Nat.factorial_succ]
    rw [he,hc]
    exact ⟨c, by ring⟩
  exact hy.trans (Nat.factorial_dvd_factorial hbk)

lemma composite_dvd {i : ℕ} (hi : 4 < i) (hp : ¬ i.Prime) :
    2 * i ∣ (i-1).factorial := by
  obtain ⟨a,b,ha,hb,he⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
  have ha2 : 2 ≤ a := by
    by_contra h
    interval_cases a <;> simp_all
  have hb2 : 2 ≤ b := by
    by_contra h
    interval_cases b <;> simp_all
  wlog hab : a ≤ b generalizing a b
  · exact this b a hb ha (by rwa [Nat.mul_comm]) hb2 ha2 (by omega)
  by_cases hb3 : b = 2
  · have : a = 2 := by omega
    subst a
    subst b
    omega
  by_cases hneq : 2*a = b
  · by_cases ha3 : a = 2
    · have : i = 8 := by subst a; subst b; omega
      rw [this]
      decide
    · have hlt : 2*b < i := by
        rw [← he]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have hne : a ≠ 2*b := by omega
      have hd := pair_dvd (a := a) (b := 2*b) (k := i-1) (by omega) (by omega) hne (by omega) (by omega)
      convert hd using 1 <;> nlinarith
  · have hlt : 2*a < i := by
      rw [← he, Nat.mul_comm 2 a]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hd := pair_dvd (a := 2*a) (b := b) (k := i-1) (by omega) (by omega) hneq (by omega) (by omega)
    convert hd using 1 <;> nlinarith

lemma term_composite {i : ℕ} (hi : 4 < i) (hp : ¬ i.Prime) : term i = 0 := by
  obtain ⟨k,hk⟩ := composite_dvd hi hp
  have h : ((i - 1).factorial : ℝ) = 2 * (i : ℝ) * k := by exact_mod_cast hk
  have hi0 : (i : ℝ) ≠ 0 := by positivity
  unfold term
  rw [h]
  have hx : 2 * (i : ℝ) * k * (Real.pi / 2) / i = k * Real.pi := by field_simp
  rw [hx, Real.sin_nat_mul_pi]
  norm_num

lemma term_prime {i : ℕ} (hi : 2 < i) (hp : i.Prime) :
    term i = Real.cos (Real.pi / 2 / i) ^ 2 := by
  have h := (Nat.prime_iff_fac_equiv_neg_one (by omega : i ≠ 1)).mp hp
  have hd : i ∣ (i-1).factorial + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, h]
    simp
  obtain ⟨k,hk⟩ := hd
  have h2 := Nat.dvd_factorial (m := 2) (n := i-1) (by decide) (by omega)
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have hodd : k % 2 = 1 := by
    have hh := congrArg (· % 2) hk
    have hz := Nat.mod_eq_zero_of_dvd h2
    rw [Nat.add_mod, hz, Nat.mul_mod, ho] at hh
    simpa using hh.symm
  have he : k = 2 * (k / 2) + 1 := by omega
  have hR : ((i-1).factorial : ℝ) + 1 = i * k := by exact_mod_cast hk
  have hkR : (k : ℝ) = 2 * (↑(k/2) : ℝ) + 1 := by exact_mod_cast he
  have hi0 : (i : ℝ) ≠ 0 := by positivity
  have hx : ((i-1).factorial : ℝ) * (Real.pi / 2) / i =
      (Real.pi / 2 - Real.pi / 2 / i) + (↑(k/2) : ℝ) * Real.pi := by
    rw [hkR] at hR
    rw [show ((i-1).factorial : ℝ) = i * (2 * (↑(k/2) : ℝ) + 1) - 1 by linarith]
    field_simp
    ring
  unfold term
  rw [hx, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two_sub, mul_pow, ← pow_mul]
  rw [Nat.mul_comm (k/2) 2, pow_mul]
  norm_num

lemma term_lower {i : ℕ} (hi : 2 < i) :
    term i - (if i.Prime then 1 else 0 : ℝ) ≥ -4 / (i : ℝ)^2 := by
  by_cases hp : i.Prime
  · rw [if_pos hp, term_prime hi hp]
    have hs := Real.sin_sq_le_sq (x := Real.pi / 2 / i)
    have hsum := Real.sin_sq_add_cos_sq (Real.pi / 2 / i)
    have hp0 := Real.pi_pos
    have hp4 := Real.pi_le_four
    have hi0 : 0 < (i : ℝ) := by positivity
    have hx : (Real.pi / 2 / i)^2 ≤ (2 / (i : ℝ))^2 := by
      gcongr
      linarith
    have hy : (2 / (i : ℝ))^2 = 4 / (i : ℝ)^2 := by ring
    rw [hy] at hx
    have hz := hs.trans hx
    rw [neg_div]
    linarith only [hz, hsum]
  · simp only [if_neg hp, sub_zero]
    exact le_trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)

lemma step (n : ℕ) : S (n+1) (Real.pi/2) = S n (Real.pi/2) + term (n+1) := by
  unfold S term
  have hs : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hs, Finset.sum_insert (by simp)]
  ring

lemma count_step (n : ℕ) : (Nat.primeCounting (n+1) : ℝ) =
    (Nat.primeCounting n : ℝ) + (if (n+1).Prime then 1 else 0) := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ]
  split <;> simp

lemma upper (n : ℕ) : S n (Real.pi/2) - (Nat.primeCounting n : ℝ) ≤
    (if n < 4 then 1 else 2 : ℝ) := by
  induction n with
  | zero => simp [S, Nat.primeCounting_zero]
  | succ n ih =>
    rw [step, count_step]
    have hn : term (n+1) ≤ 1 := Real.sin_sq_le_one _
    by_cases hp : (n+1).Prime
    · rw [if_pos hp]
      by_cases h : n+1 < 4
      · rw [if_pos h, if_pos (by omega : n < 4)] at *
        linarith
      · rw [if_neg h]
        split at ih <;> linarith
    · rw [if_neg hp]
      by_cases h : 4 < n+1
      · rw [term_composite h hp, if_neg (by omega : ¬n+1 < 4)]
        split at ih <;> linarith
      · have hn' : n = 0 ∨ n = 3 := by
          have hn4 : n ≤ 3 := by omega
          interval_cases n <;> norm_num [Nat.prime_two, Nat.prime_three] at *
        rcases hn' with rfl | rfl
        · simp [S, Nat.primeCounting_zero] at *
          linarith
        · norm_num at ih ⊢
          linarith

lemma lower (n : ℕ) (hn : 2 ≤ n) : -2 + 4 / (n : ℝ) ≤
    S n (Real.pi/2) - (Nat.primeCounting n : ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 1
    · subst n
      have hs : S 1 (Real.pi/2) = 1 := by simp [S]
      have hc : Nat.primeCounting 1 = 0 := Nat.primeCounting_eq_zero_iff.mpr (by decide)
      rw [step, hs, count_step, hc]
      norm_num [Nat.prime_two]
      exact sq_nonneg _
    · have hn2 : 2 ≤ n := by omega
      have hh := ih hn2
      have hl := term_lower (i := n+1) (by omega)
      rw [step, count_step, Nat.cast_succ]
      rw [Nat.cast_succ] at hl
      have hn0 : 0 < (n : ℝ) := by positivity
      have hden : 0 < (n : ℝ) + 1 := by positivity
      have hfrac : 4 / ((n : ℝ)+1) ≤ 4 / (n : ℝ) - 4 / ((n : ℝ)+1)^2 := by
        field_simp
        nlinarith
      rw [neg_div] at hl
      linarith only [hh, hl, hfrac]

end OMA.P_mo_339373

open OMA.P_mo_339373

theorem OMA.solution : type_of% @OMA.S_mo_339373.main := by
  intro n hn
  apply abs_le.mpr
  constructor
  · by_cases h : 2 ≤ n
    · have hh := lower n h
      have : 0 ≤ 4 / (n : ℝ) := by positivity
      linarith
    · have : n = 1 := by omega
      subst n
      norm_num [S, Nat.primeCounting_eq_zero_iff.mpr (by decide : 1 ≤ 1)]
  · have hh := upper n
    split at hh <;> linarith
