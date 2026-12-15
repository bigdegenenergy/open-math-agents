import OMAStatements.S_mo_457722

open scoped Quaternion
open MeasureTheory Finset
open OMA.S_mo_457722

namespace OMA.P_mo_457722

noncomputable section

local instance : Measure.IsHaarMeasure haar := by
  unfold haar
  infer_instance

local instance : IsProbabilityMeasure haar := by
  constructor
  exact Measure.haarMeasure_self

local instance : Measure.IsMulRightInvariant haar := by
  constructor
  intro g
  have : IsProbabilityMeasure (haar.map (· * g)) :=
    Measure.isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

private def fromCoords (z w : ℂ) (h : Complex.normSq z + Complex.normSq w = 1) : K := by
  let q : ℍ := ⟨z.re, z.im, w.re, w.im⟩
  have hn : Quaternion.normSq q = 1 := by
    rw [Quaternion.normSq_def']
    change z.re ^ 2 + z.im ^ 2 + w.re ^ 2 + w.im ^ 2 = 1
    simpa only [Complex.normSq_apply, pow_two, add_assoc] using h
  exact ⟨q, ⟨(Quaternion.star_mul_self q).trans (by rw [hn]; rfl),
    (Quaternion.self_mul_star q).trans (by rw [hn]; rfl)⟩⟩

private lemma alpha_mul (q r : K) :
    α (q * r) = α q * α r - β q * star (β r) := by
  apply Complex.ext <;>
    simp [α, β, Quaternion.re_mul, Quaternion.imI_mul, Complex.mul_re, Complex.mul_im] <;> ring

private lemma beta_mul (q r : K) :
    β (q * r) = α q * β r + β q * star (α r) := by
  apply Complex.ext <;>
    simp [α, β, Quaternion.imJ_mul, Quaternion.imK_mul, Complex.mul_re, Complex.mul_im] <;> ring

private lemma alpha_beta_norm (q : K) :
    α q * star (α q) + β q * star (β q) = 1 := by
  have h : Quaternion.normSq (q : ℍ) = 1 :=
    congrArg (fun x : ℍ => x.re) (Unitary.coe_mul_star_self q)
  rw [Quaternion.normSq_def'] at h
  simp only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_add, ← Complex.ofReal_one]
  congr 1
  simpa only [α, β, Complex.normSq_apply, pow_two, add_assoc] using h

private lemma continuous_alpha : Continuous α := by
  change Continuous (fun q : K => (⟨(q : ℍ).re, (q : ℍ).imI⟩ : ℂ))
  simp_rw [Complex.mk_eq_add_mul_I]
  exact (Complex.continuous_ofReal.comp (Quaternion.continuous_re.comp continuous_subtype_val)).add
    ((Complex.continuous_ofReal.comp (Quaternion.continuous_imI.comp continuous_subtype_val)).mul
      continuous_const)

private lemma continuous_beta : Continuous β := by
  change Continuous (fun q : K => (⟨(q : ℍ).imJ, (q : ℍ).imK⟩ : ℂ))
  simp_rw [Complex.mk_eq_add_mul_I]
  exact (Complex.continuous_ofReal.comp (Quaternion.continuous_imJ.comp continuous_subtype_val)).add
    ((Complex.continuous_ofReal.comp (Quaternion.continuous_imK.comp continuous_subtype_val)).mul
      continuous_const)

private def mon (a b c d : ℕ) (q : K) : ℂ :=
  α q ^ a * star (α q) ^ b * β q ^ c * star (β q) ^ d

private lemma continuous_mon (a b c d : ℕ) : Continuous (mon a b c d) := by
  unfold mon
  exact (((continuous_alpha.pow a).mul (continuous_alpha.star.pow b)).mul
    (continuous_beta.pow c)).mul (continuous_beta.star.pow d)

private lemma integrate_sum {ι : Type*} (s : Finset ι) (f : ι → K → ℂ)
    (h : ∀ i ∈ s, Continuous (f i)) :
    (∫ q, ∑ i ∈ s, f i q ∂haar) = ∑ i ∈ s, ∫ q, f i q ∂haar := by
  apply integral_finsetSum
  intro i hi
  exact (h i hi).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def moment (a b c d : ℕ) : ℂ := ∫ q, mon a b c d q ∂haar

private lemma phase_powers {u z : ℂ} (hu : u * star u = 1) (hz : z ≠ 0)
    {i j : ℕ} (h : u ^ i * star u ^ j * z = z) : u ^ i = u ^ j := by
  have he : u ^ i * star u ^ j = 1 := mul_right_cancel₀ hz (by simpa using h)
  calc
    u ^ i = (u ^ i * star u ^ j) * u ^ j := by
      rw [mul_assoc, ← mul_pow, mul_comm (star u) u, hu, one_pow, mul_one]
    _ = u ^ j := by rw [he, one_mul]

/-- Left and right diagonal translations detect the two phase constraints. -/
private lemma moment_zero (a b c d : ℕ) (hne : ¬ (a = b ∧ c = d)) :
    moment a b c d = 0 := by
  by_contra hM
  let N := a + b + c + d + 1
  let u := Complex.exp (2 * Real.pi * Complex.I / N)
  have hu : IsPrimitiveRoot u N := Complex.isPrimitiveRoot_exp N (by dsimp [N]; omega)
  have hnorm : Complex.normSq u = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one hu.pow_eq_one
      (by dsimp [N]; omega), one_pow]
  have huv : u * star u = 1 := by simp [Complex.mul_conj, hnorm]
  let r := fromCoords u 0 (by simp [hnorm])
  have hrα : α r = u := Complex.ext rfl rfl
  have hrβ : β r = 0 := rfl
  have hl (q : K) : mon a b c d (r * q) =
      (u ^ (a + c) * star u ^ (b + d)) * mon a b c d q := by
    simp [mon, alpha_mul, beta_mul, hrα, hrβ, star_mul, mul_pow, pow_add]
    ring
  have hr (q : K) : mon a b c d (q * r) =
      (u ^ (a + d) * star u ^ (b + c)) * mon a b c d q := by
    simp [mon, alpha_mul, beta_mul, hrα, hrβ, star_mul, mul_pow, pow_add]
    ring
  have hL := integral_mul_left_eq_self (μ := haar) (mon a b c d) r
  simp_rw [hl] at hL
  rw [integral_const_mul] at hL
  have hR := integral_mul_right_eq_self (μ := haar) (mon a b c d) r
  simp_rw [hr] at hR
  rw [integral_const_mul] at hR
  have h₁ : a + c = b + d :=
    hu.pow_inj (by dsimp [N]; omega) (by dsimp [N]; omega) (phase_powers huv hM hL)
  have h₂ : a + d = b + c :=
    hu.pow_inj (by dsimp [N]; omega) (by dsimp [N]; omega) (phase_powers huv hM hR)
  exact hne ⟨by omega, by omega⟩

private def balanced (n k : ℕ) : ℂ := moment (n-k) (n-k) k k

/-- Right translation by a real rotation relates a mixed power to a pure power. -/
private lemma rotated (n : ℕ) (t : ℝ) :
    (∫ q : K, (α q + (t : ℂ) * β q) ^ n *
        (star (α q) + (t : ℂ) * star (β q)) ^ n ∂haar) =
      (1 + (t : ℂ) ^ 2) ^ n * balanced n 0 := by
  let s := Real.sqrt (1 + t ^ 2)
  have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hs2 : s ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hc : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  let r := fromCoords ((s⁻¹ : ℝ) : ℂ) ((-t / s : ℝ) : ℂ) (by
    simp only [Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]
    field_simp
    nlinarith [hs2])
  have hrα : α r = ((s⁻¹ : ℝ) : ℂ) := rfl
  have hrβ : β r = ((-t / s : ℝ) : ℂ) := rfl
  have hα (q : K) : α q + (t : ℂ) * β q = (s : ℂ) * α (q * r) := by
    rw [alpha_mul, hrα, hrβ]
    rw [show star ((-t / s : ℝ) : ℂ) = ((-t / s : ℝ) : ℂ) by simp]
    push_cast
    field_simp
    ring
  have hβ (q : K) :
      star (α q) + (t : ℂ) * star (β q) = (s : ℂ) * star (α (q * r)) := by
    have h := congrArg (star : ℂ → ℂ) (hα q)
    simpa [star_add, star_mul, Complex.star_def, mul_comm] using h
  have hpoint (q : K) :
      (α q + (t : ℂ) * β q) ^ n * (star (α q) + (t : ℂ) * star (β q)) ^ n =
        (1 + (t : ℂ)^2)^n * mon n n 0 0 (q * r) := by
    rw [hα, hβ, mon]
    simp only [mul_pow, pow_zero, mul_one]
    have hcast : (s : ℂ) ^ 2 = 1 + (t : ℂ) ^ 2 := by exact_mod_cast hs2
    rw [← hcast, pow_two (s : ℂ), mul_pow]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul, integral_mul_right_eq_self]
  simp [balanced, moment]

private lemma rotated_expanded (n : ℕ) (t : ℝ) :
    (∫ q : K, (α q + (t : ℂ) * β q) ^ n *
        (star (α q) + (t : ℂ) * star (β q)) ^ n ∂haar) =
      ∑ k ∈ range (n + 1),
        (t : ℂ) ^ (k + k) * ((n.choose k : ℂ) ^ 2 * balanced n k) := by
  let c (i j : ℕ) : ℂ := (t : ℂ) ^ (i+j) * (n.choose i : ℂ) * (n.choose j : ℂ)
  have hpoint (q : K) :
      (α q + (t : ℂ) * β q) ^ n * (star (α q) + (t : ℂ) * star (β q)) ^ n =
        ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
          c i j * mon (n-i) (n-j) i j q := by
    rw [add_comm (α q), add_comm (star (α q)), add_pow, add_pow, sum_mul_sum]
    refine sum_congr rfl ?_
    intro i _
    refine sum_congr rfl ?_
    intro j _
    simp only [c, mon, mul_pow, pow_add]
    ring
  simp_rw [hpoint]
  rw [integrate_sum]
  · refine sum_congr rfl ?_
    intro i hi
    rw [integrate_sum]
    · rw [sum_eq_single i]
      · rw [integral_const_mul]
        change c i i * balanced n i = _
        simp [c, pow_two]
        ring
      · intro j _ hji
        rw [integral_const_mul]
        change c i j * moment (n-i) (n-j) i j = 0
        rw [moment_zero _ _ _ _ (fun h => hji h.2.symm), mul_zero]
      · exact fun h => (h hi).elim
    · exact fun j _ => continuous_const.mul (continuous_mon _ _ _ _)
  · intro i _
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_mon _ _ _ _))

/-- Compare the coefficients of the real rotation parameter after integrating. -/
private lemma balanced_relation (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℂ) * balanced n k = balanced n 0 := by
  let s := range (n + 1)
  let P : Polynomial ℂ := ∑ i ∈ s, Polynomial.C ((n.choose i : ℂ) ^ 2 * balanced n i) *
    Polynomial.X ^ (i+i)
  let Q : Polynomial ℂ := ∑ i ∈ s, Polynomial.C ((n.choose i : ℂ) * balanced n 0) *
    Polynomial.X ^ (i+i)
  have he (t : ℝ) : P.eval (t : ℂ) = Q.eval (t : ℂ) := by
    have h := (rotated_expanded n t).symm.trans (rotated n t)
    rw [add_comm (1 : ℂ), add_pow, sum_mul] at h
    simp only [P, Q, s, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    convert h using 1
    · exact sum_congr rfl (fun i _ => mul_comm _ _)
    · refine sum_congr rfl ?_
      intro i _
      simp only [one_pow, mul_one, pow_add, pow_two]
      ring
  have hpq : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    exact (Set.infinite_range_of_injective Complex.ofReal_injective).mono
      (by rintro _ ⟨t, rfl⟩; exact he t)
  have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff (k+k)) hpq
  change P.coeff (k+k) = Q.coeff (k+k) at hcoeff
  have hsum (f : ℕ → ℂ) :
      (∑ i ∈ s, Polynomial.C (f i) * Polynomial.X ^ (i+i)).coeff (k+k) = f k := by
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [sum_eq_single k]
    · simp
    · intro i _ hik
      rw [if_neg (by omega)]
    · intro h
      exact (h (mem_range.mpr (by omega))).elim
  dsimp only [P, Q] at hcoeff
  rw [hsum, hsum] at hcoeff
  have hne : (n.choose k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk).ne'
  apply mul_left_cancel₀ hne
  simpa only [pow_two, mul_assoc] using hcoeff

private lemma balanced_total (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) * balanced n 0 = 1 := by
  have hpoint (q : K) : (1 : ℂ) =
      ∑ k ∈ range (n + 1), (n.choose k : ℂ) * mon (n-k) (n-k) k k q := by
    have h := add_pow (β q * star (β q)) (α q * star (α q)) n
    rw [add_comm (β q * star (β q)), alpha_beta_norm, one_pow] at h
    convert h using 1
    refine sum_congr rfl ?_
    intro k _
    simp only [mon, mul_pow]
    ring
  have hnorm : (∫ q : K, ∑ k ∈ range (n + 1),
      (n.choose k : ℂ) * mon (n-k) (n-k) k k q ∂haar) = 1 := by
    calc
      _ = (∫ _ : K, (1 : ℂ) ∂haar) := by
        congr 1
        funext q
        exact (hpoint q).symm
      _ = 1 := by simp
  rw [integrate_sum] at hnorm
  · calc
      ((n + 1 : ℕ) : ℂ) * balanced n 0 =
          ∑ _ ∈ range (n + 1), balanced n 0 := by simp [nsmul_eq_mul]
      _ = ∑ k ∈ range (n + 1), ∫ q, (n.choose k : ℂ) * mon (n-k) (n-k) k k q ∂haar := by
        refine sum_congr rfl ?_
        intro k hk
        rw [integral_const_mul]
        exact (balanced_relation n k (by simpa using hk)).symm
      _ = 1 := hnorm
  · exact fun k _ => continuous_const.mul (continuous_mon _ _ _ _)

private lemma moment_balanced (a c : ℕ) :
    moment a a c c = (a.factorial : ℂ) * (c.factorial : ℂ) / ((a + c + 1).factorial : ℂ) := by
  let n := a + c
  have h := balanced_relation n c (by dsimp [n]; omega)
  have hsub : n - c = a := by dsimp [n]; omega
  have hc : (n.choose c : ℂ) * moment a a c c = balanced n 0 := by
    simpa only [balanced, hsub] using h
  have hn : (n + 1 : ℂ) * balanced n 0 = 1 := by
    exact_mod_cast balanced_total n
  have hfac : (n.choose c : ℂ) * (a.factorial : ℂ) * (c.factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial a c
  have hne₁ : (n.choose c : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left c a)).ne'
  have hne₂ : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  apply mul_left_cancel₀ hne₂
  apply mul_left_cancel₀ hne₁
  change (n.choose c : ℂ) * ((n + 1 : ℂ) * moment a a c c) =
    (n.choose c : ℂ) * ((n + 1 : ℂ) *
      ((a.factorial : ℂ) * (c.factorial : ℂ) / ((n + 1).factorial : ℂ)))
  rw [mul_left_comm _ (n + 1 : ℂ), hc, hn]
  have hfs : ((n + 1).factorial : ℂ) = (n + 1 : ℂ) * (n.factorial : ℂ) := by
    exact_mod_cast Nat.factorial_succ n
  have hnf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  change 1 = (n.choose c : ℂ) * ((n + 1 : ℂ) *
    ((a.factorial : ℂ) * (c.factorial : ℂ) / ((n + 1).factorial : ℂ)))
  rw [hfs]
  calc
    1 = ((n + 1 : ℂ) * (n.factorial : ℂ)) / ((n + 1 : ℂ) * (n.factorial : ℂ)) :=
      (div_self (mul_ne_zero hne₂ hnf)).symm
    _ = _ := by
      rw [← mul_div_assoc, ← mul_div_assoc]
      congr 1
      linear_combination -(n + 1 : ℂ) * hfac

private def coords (q : K) : Fin 4 → ℂ := ![α q, star (α q), β q, star (β q)]

private lemma eval_formalPhi {n : ℕ} (i j : Fin (n + 1)) (q : K) :
    MvPolynomial.eval (coords q) (formalPhi i j) = phi i j q := by
  unfold formalPhi phi
  rw [← Polynomial.coeff_map]
  simp [coords]

private lemma integral_eval (P : MvPolynomial (Fin 4) ℂ) :
    (∫ q, MvPolynomial.eval (coords q) P ∂haar) =
      ∑ e ∈ P.support, P.coeff e * weight e := by
  have hpoint (q : K) :
      MvPolynomial.eval (coords q) P =
        ∑ e ∈ P.support, P.coeff e * mon (e 0) (e 1) (e 2) (e 3) q := by
    simp only [MvPolynomial.eval_eq', Fin.prod_univ_four, coords, mon]
    rfl
  simp_rw [hpoint]
  rw [integrate_sum]
  · refine sum_congr rfl ?_
    intro e _
    rw [integral_const_mul]
    congr 1
    change moment (e 0) (e 1) (e 2) (e 3) = weight e
    unfold weight
    split
    · rename_i h
      rw [← h.1, ← h.2]
      exact moment_balanced _ _
    · exact moment_zero _ _ _ _ (by assumption)
  · exact fun e _ => continuous_const.mul (continuous_mon _ _ _ _)

end

end OMA.P_mo_457722

theorem OMA.solution : type_of% @OMA.S_mo_457722.main := by
  intro n₀ n₁ n₂ i₀ j₀ i₁ j₁ i₂ j₂
  simpa only [map_mul, OMA.P_mo_457722.eval_formalPhi] using
    OMA.P_mo_457722.integral_eval (formalPhi i₀ j₀ * formalPhi i₁ j₁ * formalPhi i₂ j₂)
