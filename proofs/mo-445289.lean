import OMAStatements.S_mo_445289

open OMA.S_mo_445289
open Finset Filter Asymptotics

namespace OMA.P_mo_445289

lemma prefix_bound (b : ℕ → ℂ) (p : ℕ) (hp : 0 < p)
    (hper : ∀ i, b (p + i) = b i)
    (hz : ∑ i ∈ range p, b i = 0) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ∀ n, ‖∑ i ∈ range n, b i‖ ≤ (p : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < p
    · calc
        ‖∑ i ∈ range n, b i‖ ≤ ∑ i ∈ range n, ‖b i‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ range n, (1 : ℝ) := sum_le_sum fun i _ => hb i
        _ ≤ p := by simpa using (show (n : ℝ) ≤ p by exact_mod_cast h.le)
    · have hn : p + (n - p) = n := by omega
      have e : (∑ i ∈ range n, b i) = ∑ i ∈ range (n-p), b i := by
        conv_lhs => rw [← hn, sum_range_add]
        simp [hz, hper, Nat.add_comm]
      rw [e]
      exact ih (n-p) (by omega)

lemma char_prefix {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    ∀ n, ‖∑ j ∈ range n, (-1 : ℂ)^j * star (χ (↑(j+1)))‖ ≤ (q+q : ℝ) := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  let b : ℕ → ℂ := fun j => (-1 : ℂ)^j * star (χ (↑(j+1)))
  have hs : ∀ j, b (q+j) = (-1 : ℂ)^q * b j := by
    intro j
    simp [b, pow_add, Nat.cast_add, ZMod.natCast_self, mul_assoc]
  have hp : ∀ j, b (q+q+j) = b j := by
    intro j
    rw [add_assoc, hs, hs, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have hb : ∀ j, ‖b j‖ ≤ 1 := by
    intro j
    simpa [b, norm_mul, norm_pow] using χ.norm_le_one (↑(j+1))
  have hz : ∑ j ∈ range (q+q), b j = 0 := by
    rw [sum_range_add]
    by_cases he : Even q
    · have hq1 : q ≠ 1 := by
        intro e
        subst q
        norm_num at he
      have hne : χ ≠ 1 := by
        intro e
        exact hq1 (hχ.symm.trans ((DirichletCharacter.eq_one_iff_conductor_eq_one).mp e))
      have hzχ : ∑ a : ZMod q, χ a = 0 := MulChar.sum_eq_zero_of_ne_one hne
      have hr : (∑ j ∈ range q, χ (↑(j+1))) = ∑ a : ZMod q, χ a := by
        refine sum_nbij' (fun j : ℕ => (j : ZMod q)+1)
          (fun a : ZMod q => (a-1).val) ?_ ?_ ?_ ?_ ?_
        · simp
        · intro a _
          exact mem_range.mpr (ZMod.val_lt _)
        · intro j hj
          simpa [ZMod.val_natCast_of_lt (mem_range.mp hj)]
        · intro a _
          simp [ZMod.natCast_zmod_val]
        · intro j _
          simp [Nat.cast_add]
      have hbe : ∀ j, b j = star (χ (↑(j+1))) := by
        intro j
        by_cases hj : Even j
        · simp [b, hj.neg_one_pow]
        · have h₂ : 2 ∣ j+1 := by
            rw [← even_iff_two_dvd]
            exact (Nat.even_add_one.mpr hj)
          have hzero : χ (↑(j+1)) = 0 := by
            apply χ.map_nonunit
            rw [ZMod.isUnit_iff_coprime]
            intro h
            have hc := h.of_dvd h₂ (even_iff_two_dvd.mp he)
            norm_num at hc
          simp only [b, hzero, star_zero, mul_zero]
      simp_rw [hs, he.neg_one_pow, one_mul, hbe, ← star_sum, hr, hzχ, star_zero, zero_add]
    · have ho : Odd q := Nat.not_even_iff_odd.mp he
      simp_rw [hs, ho.neg_one_pow, neg_one_mul, sum_neg_distrib, add_neg_cancel]
  simpa [b] using prefix_bound b (q+q) (by omega) hp hz hb

end OMA.P_mo_445289

open OMA.P_mo_445289

theorem OMA.solution : type_of% @OMA.S_mo_445289.main := by
  intro q hq χ hχ δ hδ
  let a : ℕ → ℂ := fun j => (ArithmeticFunction.moebius (j+1) : ℂ) * χ (↑(j+1))
  let g : ℕ → ℂ := fun j => twistedMertens χ (j+1) / (↑(j+1) : ℂ)
  let b : ℕ → ℂ := fun j => (-1 : ℂ)^j * star (χ (↑(j+1)))
  let P : ℝ := q+q
  have ha : ∀ j, ‖a j‖ ≤ 1 := by
    intro j
    dsimp only [a]
    rw [norm_mul, Complex.norm_intCast]
    have hm : |((ArithmeticFunction.moebius (j+1) : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := j+1)
    exact mul_le_one₀ hm (norm_nonneg _) (χ.norm_le_one _)
  have hm : ∀ n, ‖twistedMertens χ n‖ ≤ (n : ℝ) := by
    intro n
    calc
      ‖twistedMertens χ n‖ ≤ ∑ j ∈ range n, ‖a j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ range n, (1 : ℝ) := sum_le_sum fun j _ => ha j
      _ = n := by simp
  have hg : ∀ j, ‖g j‖ ≤ 1 := by
    intro j
    dsimp only [g]
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
    simpa using hm (j+1)
  have hd : ∀ j, ‖g (j+1)-g j‖ ≤ 2 * ((j+1 : ℕ) : ℝ)⁻¹ := by
    intro j
    have hstep : twistedMertens χ (j+1+1) = twistedMertens χ (j+1) + a (j+1) := by
      exact sum_range_succ _ _
    have e : g (j+1)-g j = (a (j+1)-g j) / (↑(j+1+1) : ℂ) := by
      simp only [g, hstep, Nat.cast_add, Nat.cast_one]
      have h1 : (j : ℂ) + 1 ≠ 0 := by
        exact_mod_cast (show j+1 ≠ 0 by omega)
      have h2 : (j : ℂ) + 1 + 1 ≠ 0 := by
        exact_mod_cast (show j+1+1 ≠ 0 by omega)
      field_simp [h1, h2]
      <;> ring
    rw [e, norm_div, Complex.norm_natCast]
    have hnorm := (norm_sub_le (a (j+1)) (g j)).trans (add_le_add (ha _) (hg _))
    calc
      _ ≤ 2 / (↑(j+1+1) : ℝ) := by gcongr; linarith
      _ ≤ 2 * ((j+1 : ℕ) : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv]
        gcongr <;> norm_cast <;> omega
  have hb : ∀ n, ‖∑ j ∈ range n, b j‖ ≤ P := char_prefix hq χ hχ
  have hbound : ∀ n, ‖∑ j ∈ range n, g j * b j‖ ≤ P + 2*P*(harmonic n : ℝ) := by
    intro n
    rw [show (∑ j ∈ range n, g j * b j) = ∑ j ∈ range n, g j • b j from rfl,
      sum_range_by_parts]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [smul_eq_mul, norm_mul]
      simpa using mul_le_mul (hg (n-1)) (hb n) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    · refine (norm_sum_le _ _).trans ?_
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum]
      apply (sum_le_sum (fun j _ => ?_)).trans
        (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le n 1)) (fun j _ _ => by positivity))
      rw [smul_eq_mul, norm_mul]
      calc
        _ ≤ (2 * ((j+1 : ℕ) : ℝ)⁻¹) * P := mul_le_mul (hd j) (hb _) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have hO : alternatingSum χ =O[atTop] (fun x : ℝ => 1 + Real.log x) := by
    refine isBigO_iff.mpr ⟨3*P, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hs : alternatingSum χ x = ∑ j ∈ range ⌊x⌋₊, g j * b j := by
      unfold alternatingSum
      apply sum_congr rfl
      intro j _
      dsimp [g,b]
      ring
    rw [hs, Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.log_nonneg hx])]
    have h := harmonic_floor_le_one_add_log x hx
    have hP : 0 ≤ P := by positivity
    nlinarith [hbound ⌊x⌋₊, mul_le_mul_of_nonneg_left h (show 0 ≤ 2*P by positivity),
      mul_nonneg hP (Real.log_nonneg hx)]
  refine hO.trans_isLittleO ?_
  exact (isLittleO_const_left.2 (Or.inr (by
    have ht := tendsto_rpow_atTop hδ
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (Real.norm_of_nonneg (Real.rpow_nonneg hx _)).symm))).add (isLittleO_log_rpow_atTop hδ)
