import OMAStatements.S_mo_234352

open OMA.S_mo_234352 IntermediateField

namespace OMA.P_mo_234352

open scoped Polynomial WithZero nonZeroDivisors
open IsDedekindDomain

lemma eq_of_isEquiv_of_surjective {K : Type*} [Field K]
    {v₁ v₂ : Valuation K ℤᵐ⁰} (heq : v₁.IsEquiv v₂)
    (hs₁ : Function.Surjective v₁) (hs₂ : Function.Surjective v₂) : v₁ = v₂ := by
  obtain ⟨π₁, hπ₁⟩ := hs₁ (WithZero.exp (-1 : ℤ))
  obtain ⟨π₂, hπ₂⟩ := hs₂ (WithZero.exp (-1 : ℤ))
  have hπ₁_lt : v₂ π₁ < 1 :=
    heq.lt_one_iff_lt_one.mp (by rw [hπ₁, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  have hπ₂_lt : v₁ π₂ < 1 :=
    heq.lt_one_iff_lt_one.mpr (by rw [hπ₂, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  have hπ₁_ne0 : π₁ ≠ 0 := fun h => by rw [h, map_zero] at hπ₁; exact WithZero.exp_ne_zero hπ₁.symm
  have hπ₂_ne0 : π₂ ≠ 0 := fun h => by rw [h, map_zero] at hπ₂; exact WithZero.exp_ne_zero hπ₂.symm
  have h21_ne0 : v₂ π₁ ≠ 0 := (Valuation.ne_zero_iff v₂).mpr hπ₁_ne0
  have h12_ne0 : v₁ π₂ ≠ 0 := (Valuation.ne_zero_iff v₁).mpr hπ₂_ne0
  let k : ℤ := -(WithZero.log (v₂ π₁))
  let m : ℤ := -(WithZero.log (v₁ π₂))
  have hk_eq : v₂ π₁ = WithZero.exp (-k) := by
    simp only [k, neg_neg, WithZero.exp_log h21_ne0]
  have hm_eq : v₁ π₂ = WithZero.exp (-m) := by
    simp only [m, neg_neg, WithZero.exp_log h12_ne0]
  have hk_pos : 0 < k := by
    rw [hk_eq, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hπ₁_lt
    omega
  have hm_pos : 0 < m := by
    rw [hm_eq, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hπ₂_lt
    omega
  have hv₁_pow : v₁ π₂ = v₁ (π₁ ^ m.toNat) := by
    rw [map_pow, hπ₁, ← WithZero.exp_nsmul, nsmul_eq_mul, Int.ofNat_toNat,
      max_eq_left (le_of_lt hm_pos), mul_neg, mul_one, hm_eq]
  have hv₂_pow : v₂ π₂ = v₂ (π₁ ^ m.toNat) := heq.eq_iff.mp hv₁_pow
  rw [hπ₂, map_pow, hk_eq, ← WithZero.exp_nsmul, nsmul_eq_mul, Int.ofNat_toNat,
    max_eq_left (le_of_lt hm_pos), WithZero.exp_inj] at hv₂_pow
  have hkm : (m : ℤ) * k = 1 := by
    have : m * (-k) = -1 := hv₂_pow.symm
    linarith
  have hm1 : m = 1 := by nlinarith
  have hk1 : k = 1 := by nlinarith
  have hv₂π₁ : v₂ π₁ = WithZero.exp (-1 : ℤ) := by rw [hk_eq, hk1]
  ext x
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]
  · let n : ℤ := WithZero.log (v₁ x)
    have hvn : v₁ x = WithZero.exp n := (WithZero.exp_log ((Valuation.ne_zero_iff v₁).mpr hx)).symm
    have hx_eq : v₁ x = v₁ (π₁ ^ (-n)) := by
      rw [map_zpow₀, hπ₁, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one, neg_neg, hvn]
    have hx_eq₂ : v₂ x = v₂ (π₁ ^ (-n)) := heq.eq_iff.mp hx_eq
    rw [hx_eq₂, map_zpow₀, hv₂π₁, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one, neg_neg, hvn]

lemma valuation_le_one_of_isIntegral {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (v : Valuation K ℤᵐ⁰) (hvR : ∀ r : R, v (algebraMap R K r) ≤ 1)
    {x : K} (hx : IsIntegral R x) : v x ≤ 1 := by
  obtain ⟨f, hm, hf⟩ := hx
  by_cases hn : f.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    simp only [Polynomial.Monic, Polynomial.leadingCoeff_C] at hm
    simp [hm] at hf
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one,
    one_mul, add_eq_zero_iff_eq_neg] at hf
  apply_fun v at hf
  simp only [Valuation.map_neg, map_pow] at hf
  by_contra! hgt
  refine ne_of_lt (v.map_sum_lt ?_ ?_) hf
  · simp [hn, (hgt.trans' zero_lt_one).ne']
  · intro i hi
    simp only [Finset.mem_range] at hi
    rw [map_mul, map_pow]
    exact mul_lt_of_le_one_of_lt (hvR _) (pow_lt_pow_right₀ hgt hi)

lemma valuation_eq_adic_of_le_one (Fq K : Type*) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra Fq[X] K] [IsScalarTower Fq Fq[X] K]
    [Algebra (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K]
    [FunctionField Fq K] [Algebra.IsSeparable (RatFunc Fq) K]
    (v : Valuation K ℤᵐ⁰) (hv_surj : Function.Surjective v)
    (hvX : v (algebraMap (RatFunc Fq) K RatFunc.X) ≤ 1) :
    ∃ P : HeightOneSpectrum (FunctionField.ringOfIntegers Fq K), v = P.valuation K := by
  let O := FunctionField.ringOfIntegers Fq K
  classical
  have hpoly : ∀ p : Fq[X], v (algebraMap Fq[X] K p) ≤ 1 := by
    intro p
    have hX : algebraMap Fq[X] K Polynomial.X = algebraMap (RatFunc Fq) K RatFunc.X := by
      rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K, RatFunc.algebraMap_X]
    induction p using Polynomial.induction_on with
    | C a =>
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply Fq Fq[X] K]
      exact FiniteField.valuation_algebraMap_le_one v a
    | add p q hp hq =>
      rw [map_add]
      exact (v.map_add _ _).trans (max_le hp hq)
    | monomial n a ha =>
      rw [map_mul, map_mul, map_pow, map_pow, hX]
      have hCa : algebraMap Fq[X] K (Polynomial.C a) = algebraMap Fq K a := by
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply Fq Fq[X] K]
      rw [hCa]
      exact mul_le_one' (FiniteField.valuation_algebraMap_le_one v a) (pow_le_one' hvX (n + 1))
  have hO : ∀ x : O, v (algebraMap O K x) ≤ 1 := fun x =>
    valuation_le_one_of_isIntegral v hpoly x.2
  let f : O →+* v.valuationSubring :=
    { toFun := fun x => ⟨algebraMap O K x, hO x⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  let P_ideal : Ideal O := Ideal.comap f (IsLocalRing.maximalIdeal v.valuationSubring)
  have hP_prime : P_ideal.IsPrime := Ideal.IsPrime.comap f
  have hP_mem_iff : ∀ x : O, x ∈ P_ideal ↔ v (algebraMap O K x) < 1 := fun x => by
    simp only [P_ideal, Ideal.mem_comap, Valuation.mem_maximalIdeal_iff]
    rfl
  have hP_ne_bot : P_ideal ≠ ⊥ := by
    obtain ⟨π, hπ⟩ := hv_surj (WithZero.exp (-1 : ℤ))
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective O π
    have ha0 : a ≠ 0 := by
      intro h
      rw [h, map_zero, zero_div] at hab
      rw [← hab, map_zero] at hπ
      exact WithZero.exp_ne_zero hπ.symm
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    by_contra hbot
    have ha_not : a ∉ P_ideal := by rw [hbot, Ideal.mem_bot]; exact ha0
    have hb_not : (b : O) ∉ P_ideal := by rw [hbot, Ideal.mem_bot]; exact hb0
    have hva : v (algebraMap O K a) = 1 :=
      le_antisymm (hO a) (not_lt.mp ((hP_mem_iff a).not.mp ha_not))
    have hvb : v (algebraMap O K b) = 1 :=
      le_antisymm (hO b) (not_lt.mp ((hP_mem_iff b).not.mp hb_not))
    have hvπ : v π = 1 := by rw [← hab, map_div₀, hva, hvb, div_one]
    rw [hπ] at hvπ
    exact absurd hvπ (ne_of_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega))
  let P : HeightOneSpectrum O := ⟨P_ideal, hP_prime, hP_ne_bot⟩
  refine ⟨P, ?_⟩
  have hle : HeightOneSpectrum.valuationSubringAtPrime K P ≤ v.valuationSubring := by
    rintro x ⟨n, s, hs, rfl⟩
    rw [Valuation.mem_valuationSubring_iff, map_mul, map_inv₀]
    have hvs : v (algebraMap O K s) = 1 :=
      le_antisymm (hO s) (not_lt.mp ((hP_mem_iff s).not.mp hs))
    rw [hvs, inv_one, mul_one]
    exact hO n
  have hv_nontriv : v.IsNontrivial := by
    obtain ⟨π, hπ⟩ := hv_surj (WithZero.exp (-1 : ℤ))
    refine ⟨π, fun h => ?_, by rw [hπ]; exact ne_of_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)⟩
    rw [h] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hv_ne_top : v.valuationSubring ≠ ⊤ := by
    rw [ne_eq, Valuation.valuationSubring_eq_top_iff, not_not]
    exact hv_nontriv
  have hsubring_eq : HeightOneSpectrum.valuationSubringAtPrime K P = v.valuationSubring :=
    ValuationSubring.eq_of_le_of_ne_top _ hle hv_ne_top
  rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at hsubring_eq
  have hequiv : v.IsEquiv (P.valuation K) :=
    (Valuation.isEquiv_iff_valuationSubring v (P.valuation K)).mpr hsubring_eq.symm
  have hP_surj : Function.Surjective (P.valuation K) := by
    obtain ⟨π₀, hπ₀⟩ := HeightOneSpectrum.valuation_exists_uniformizer K P
    intro γ
    rcases eq_or_ne γ 0 with rfl | hγ
    · exact ⟨0, map_zero _⟩
    · refine ⟨π₀ ^ (-WithZero.log γ), ?_⟩
      rw [map_zpow₀, hπ₀, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one, neg_neg,
        WithZero.exp_log hγ]
  exact eq_of_isEquiv_of_surjective hequiv hv_surj hP_surj

lemma finite_places_lt_one (Fq K : Type*) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra Fq[X] K] [IsScalarTower Fq Fq[X] K]
    [Algebra (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K]
    [FunctionField Fq K] [Algebra.IsSeparable (RatFunc Fq) K] :
    {v : Valuation K ℤᵐ⁰ | Function.Surjective v ∧ v (algebraMap (RatFunc Fq) K RatFunc.X) < 1}.Finite := by
  let O := FunctionField.ringOfIntegers Fq K
  classical
  let x₀ : O := algebraMap Fq[X] O Polynomial.X
  have hx₀_ne : x₀ ≠ 0 := by
    intro h
    have := congrArg (algebraMap O K) h
    rw [map_zero, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K,
      RatFunc.algebraMap_X] at this
    exact RatFunc.X_ne_zero ((algebraMap (RatFunc Fq) K).injective (by simpa using this))
  have hx₀_val : algebraMap O K x₀ = algebraMap (RatFunc Fq) K RatFunc.X := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K,
      RatFunc.algebraMap_X]
  have hI_ne : (Ideal.span {x₀} : Ideal O) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx₀_ne
  have hfin : {P : HeightOneSpectrum O | P.asIdeal ∣ Ideal.span {x₀}}.Finite :=
    Ideal.finite_factors hI_ne
  refine Set.Finite.subset (hfin.image (fun P : HeightOneSpectrum O => P.valuation K)) ?_
  rintro v ⟨hv_surj, hv_lt⟩
  obtain ⟨P, rfl⟩ := valuation_eq_adic_of_le_one Fq K v hv_surj hv_lt.le
  refine ⟨P, ?_, rfl⟩
  change P.asIdeal ∣ Ideal.span {x₀}
  rw [Ideal.dvd_span_singleton]
  rw [← hx₀_val, HeightOneSpectrum.valuation_of_algebraMap] at hv_lt
  exact Ideal.dvd_span_singleton.mp ((HeightOneSpectrum.intValuation_lt_one_iff_dvd P x₀).mp hv_lt)

lemma poly_clear_denominators {Fq : Type*} [Field Fq] (p : Polynomial (RatFunc Fq)) :
    ∃ c : Fq[X], c ≠ 0 ∧ ∃ q : Fq[X][X],
      Polynomial.C (algebraMap Fq[X] (RatFunc Fq) c) * p = q.map (algebraMap Fq[X] (RatFunc Fq)) := by
  have hfrac : ∀ i ∈ p.support, ∃ (n : Fq[X]) (d : Fq[X]⁰),
      algebraMap Fq[X] (RatFunc Fq) d * p.coeff i = algebraMap Fq[X] (RatFunc Fq) n := by
    intro i _
    obtain ⟨⟨n, d⟩, hd⟩ := IsLocalization.surj Fq[X]⁰ (p.coeff i)
    exact ⟨n, d, by rw [mul_comm, hd]⟩
  choose n d hnd using fun i : ℕ =>
    if hi : i ∈ p.support then hfrac i hi else ⟨0, 1, by simp [p.notMem_support_iff.mp hi]⟩
  let c : Fq[X] := ∏ i ∈ p.support, (d i : Fq[X])
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (d i).2
  refine ⟨c, hc0, ∑ i ∈ p.support, Polynomial.monomial i
    ((∏ j ∈ p.support.erase i, (d j : Fq[X])) * n i), ?_⟩
  ext i
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.finset_sum_coeff,
    Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hi
  · have hc_eq : c = (∏ j ∈ p.support.erase i, (d j : Fq[X])) * (d i : Fq[X]) := by
      dsimp only [c]
      rw [mul_comm, ← Finset.mul_prod_erase p.support (fun j => (d j : Fq[X])) hi]
    rw [hc_eq, map_mul, map_mul, mul_assoc, hnd i]
  · simp [p.notMem_support_iff.mp hi]

lemma deriv_le_one_of_O {Fq K : Type*} [Field Fq] [Field K]
    [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
    [IsScalarTower Fq[X] (RatFunc Fq) K] [FunctionField Fq K]
    [Algebra.IsSeparable (RatFunc Fq) K]
    (D : Derivation Fq K K) (P : HeightOneSpectrum (FunctionField.ringOfIntegers Fq K))
    (hD_O : ∀ x : FunctionField.ringOfIntegers Fq K, P.valuation K (D (algebraMap _ K x)) ≤ 1)
    (u : K) (hu : P.valuation K u ≤ 1) : P.valuation K (D u) ≤ 1 := by
  obtain ⟨n, s_el, hs_eq⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer P u hu
  have hD_eq := congrArg D hs_eq
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hD_eq
  have hDu : algebraMap _ K (s_el : FunctionField.ringOfIntegers Fq K) * D u =
      D (algebraMap _ K n) - u * D (algebraMap _ K (s_el : FunctionField.ringOfIntegers Fq K)) :=
    eq_sub_of_add_eq' hD_eq
  have hle1 : P.valuation K (algebraMap _ K (s_el : FunctionField.ringOfIntegers Fq K) * D u) ≤ 1 := by
    rw [hDu]
    refine (Valuation.map_sub _ _ _).trans (max_le (hD_O n) ?_)
    rw [map_mul]
    exact mul_le_one' hu (hD_O s_el)
  have hvs : P.valuation K (algebraMap (FunctionField.ringOfIntegers Fq K) K (s_el : FunctionField.ringOfIntegers Fq K)) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact s_el.prop
  rwa [map_mul, hvs, one_mul] at hle1


lemma exists_good_data (Fq K : Type*) [Field Fq] [Field K]
    [Algebra Fq K] [Algebra Fq[X] K] [IsScalarTower Fq Fq[X] K]
    [Algebra (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K]
    [FunctionField Fq K] [Algebra.IsSeparable (RatFunc Fq) K]
    (D : Derivation Fq K K) :
    ∃ (α_O : FunctionField.ringOfIntegers Fq K) (f : Fq[X][X]) (s : Finset (FunctionField.ringOfIntegers Fq K))
      (c : Fq[X]) (d : FunctionField.ringOfIntegers Fq K),
      f.Monic ∧ Polynomial.aeval α_O f = 0 ∧ Polynomial.aeval α_O f.derivative ≠ 0 ∧
      Submodule.span Fq[X] (s : Set (FunctionField.ringOfIntegers Fq K)) = ⊤ ∧
      c ≠ 0 ∧ (∀ y : FunctionField.ringOfIntegers Fq K, ∃ A : Fq[X][X], c • y = Polynomial.aeval α_O A) ∧
      d ≠ 0 ∧ (∀ b ∈ s, ∃ m : FunctionField.ringOfIntegers Fq K,
        algebraMap _ K d * D (algebraMap _ K b) = algebraMap _ K m) := by
  let O := FunctionField.ringOfIntegers Fq K
  classical
  obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element (RatFunc Fq) K
  obtain ⟨y, _, hy_int⟩ := exists_integral_multiples Fq[X] (RatFunc Fq) {α₀}
  have hα_int : IsIntegral Fq[X] (y • α₀) := hy_int α₀ (Finset.mem_singleton_self α₀)
  let α : K := y • α₀
  let α_O : O := ⟨α, hα_int⟩
  have hα_gen : IntermediateField.adjoin (RatFunc Fq) {α} = ⊤ := by
    rw [eq_top_iff, ← hα₀, IntermediateField.adjoin_simple_le_iff]
    have hy_ne : algebraMap Fq[X] (RatFunc Fq) y ≠ 0 := by
      rwa [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective Fq[X] (RatFunc Fq))]
    have hα₀_eq : α₀ = (algebraMap Fq[X] (RatFunc Fq) y)⁻¹ • α := by
      simp [α, Algebra.smul_def, IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K, hy_ne]
    rw [hα₀_eq]
    exact IntermediateField.smul_mem _ (IntermediateField.mem_adjoin_simple_self (RatFunc Fq) α)
  let f : Fq[X][X] := minpoly Fq[X] α_O
  have hαO_int : IsIntegral Fq[X] α_O := IsIntegralClosure.isIntegral Fq[X] K α_O
  have hf_min_K : minpoly (RatFunc Fq) α = f.map (algebraMap Fq[X] (RatFunc Fq)) :=
    minpoly.isIntegrallyClosed_eq_field_fractions (RatFunc Fq) K hαO_int
  have hf_sep : (minpoly (RatFunc Fq) α).Separable := Algebra.IsSeparable.isSeparable (RatFunc Fq) α
  have hf'α_ne : Polynomial.aeval α_O f.derivative ≠ 0 := by
    intro h
    have h0 : Polynomial.aeval α (minpoly (RatFunc Fq) α).derivative = 0 := by
      rw [hf_min_K, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
      change Polynomial.aeval (algebraMap O K α_O) f.derivative = 0
      rw [Polynomial.aeval_algebraMap_apply, h, map_zero]
    exact absurd h0 (Polynomial.Separable.aeval_derivative_ne_zero hf_sep (minpoly.aeval (RatFunc Fq) α))
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (⊤ : Submodule Fq[X] O)
  have hb_mem_fn : ∀ b : O, algebraMap O K b ∈ IntermediateField.adjoin (RatFunc Fq) {α} := by
    intro b; rw [hα_gen]; trivial
  have hc_exists : ∀ b : O, ∃ c_b : Fq[X], c_b ≠ 0 ∧ ∃ q_b : Fq[X][X],
      c_b • b = Polynomial.aeval α_O q_b := by
    intro b
    have hb_mem : algebraMap O K b ∈ IntermediateField.adjoin (RatFunc Fq) {α} := hb_mem_fn b
    have hb_alg : algebraMap O K b ∈ Algebra.adjoin (RatFunc Fq) {α} := by
      rwa [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic α)]
    obtain ⟨p, hp⟩ := Algebra.adjoin_singleton_eq_range_aeval (RatFunc Fq) α ▸ hb_alg
    change Polynomial.aeval α p = algebraMap O K b at hp
    obtain ⟨c_b, hc_b0, q_b, hq_b⟩ := poly_clear_denominators p
    refine ⟨c_b, hc_b0, q_b, ?_⟩
    apply (IsFractionRing.injective O K)
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← hp]
    have h1 : algebraMap Fq[X] K c_b * Polynomial.aeval α p =
        Polynomial.aeval α (Polynomial.C (algebraMap Fq[X] (RatFunc Fq) c_b) * p) := by
      simp [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K]
    rw [h1, hq_b, Polynomial.aeval_map_algebraMap,
      ← Polynomial.aeval_algebraMap_apply (R := Fq[X]) (A := O) (B := K)]
    rfl
  choose c_fn hc_ne0 q_fn hq_fn using hc_exists
  let c : Fq[X] := ∏ b ∈ s, c_fn b
  have hc_ne0' : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => hc_ne0 b
  have hc_O : ∀ y : O, ∃ A : Fq[X][X], c • y = Polynomial.aeval α_O A := by
    intro y
    have hy : y ∈ Submodule.span Fq[X] (s : Set O) := by rw [hs]; trivial
    induction hy using Submodule.span_induction with
    | mem b hb =>
      let rem : Fq[X] := ∏ b' ∈ s.erase b, c_fn b'
      have hc_eq : c = rem * c_fn b := by
        dsimp only [c, rem]
        rw [mul_comm, ← Finset.mul_prod_erase s c_fn hb]
      refine ⟨Polynomial.C rem * q_fn b, ?_⟩
      rw [hc_eq, mul_smul, hq_fn b, map_mul, Polynomial.aeval_C, Algebra.smul_def]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨Ax, hAx⟩ := hx
      obtain ⟨Ay, hAy⟩ := hy
      exact ⟨Ax + Ay, by rw [smul_add, map_add, hAx, hAy]⟩
    | smul r x _ hx =>
      obtain ⟨Ax, hAx⟩ := hx
      refine ⟨Polynomial.C r * Ax, ?_⟩
      rw [smul_comm, hAx, map_mul, Polynomial.aeval_C, Algebra.smul_def]
  have hd_exists : ∀ b : O, ∃ d_b : O, d_b ≠ 0 ∧ ∃ n_b : O,
      algebraMap O K d_b * D (algebraMap O K b) = algebraMap O K n_b := by
    intro b
    obtain ⟨n_b, d_b, hd_b, hfrac⟩ := IsFractionRing.div_surjective O (D (algebraMap O K b))
    refine ⟨d_b, nonZeroDivisors.ne_zero hd_b, n_b, ?_⟩
    rw [← hfrac, mul_div_cancel₀ _ (by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective O K)]
      exact nonZeroDivisors.ne_zero hd_b)]
  choose d_fn hd_ne0 n_fn hn_fn using hd_exists
  let d : O := ∏ b ∈ s, d_fn b
  have hd_ne0' : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => hd_ne0 b
  have hd_O : ∀ b ∈ s, ∃ m : O, algebraMap O K d * D (algebraMap O K b) = algebraMap O K m := by
    intro b hb
    let rem : O := ∏ b' ∈ s.erase b, d_fn b'
    refine ⟨rem * n_fn b, ?_⟩
    have hd_eq : d = rem * d_fn b := by
      dsimp only [d, rem]
      rw [mul_comm, ← Finset.mul_prod_erase s d_fn hb]
    rw [hd_eq, map_mul, mul_assoc, hn_fn b, ← map_mul]
  exact ⟨α_O, f, s, c, d, minpoly.monic hαO_int, minpoly.aeval Fq[X] α_O, hf'α_ne,
    hs, hc_ne0', hc_O, hd_ne0', hd_O⟩

lemma deriv_O_le_one {Fq K : Type*} [Field Fq] [Field K]
    [Algebra Fq K] [Algebra Fq[X] K] [IsScalarTower Fq Fq[X] K]
    [Algebra (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FunctionField Fq K] [Algebra.IsSeparable (RatFunc Fq) K]
    (D : Derivation Fq K K)
    (hD_poly : ∀ p : Fq[X], D (algebraMap Fq[X] K p) = algebraMap Fq[X] K p.derivative)
    (s : Finset (FunctionField.ringOfIntegers Fq K))
    (hs : Submodule.span Fq[X] (s : Set (FunctionField.ringOfIntegers Fq K)) = ⊤)
    (d : FunctionField.ringOfIntegers Fq K)
    (hd_O : ∀ b ∈ s, ∃ m : FunctionField.ringOfIntegers Fq K,
      algebraMap _ K d * D (algebraMap _ K b) = algebraMap _ K m)
    (P : HeightOneSpectrum (FunctionField.ringOfIntegers Fq K))
    (hvd : P.valuation K (algebraMap (FunctionField.ringOfIntegers Fq K) K d) = 1)
    (x : FunctionField.ringOfIntegers Fq K) :
    P.valuation K (D (algebraMap (FunctionField.ringOfIntegers Fq K) K x)) ≤ 1 := by
  have hx : x ∈ Submodule.span Fq[X] (s : Set (FunctionField.ringOfIntegers Fq K)) := by
    rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨m, hm⟩ := hd_O b hb
    have hmul : P.valuation K (algebraMap _ K d) * P.valuation K (D (algebraMap _ K b)) ≤ 1 := by
      rw [← map_mul, hm]
      exact HeightOneSpectrum.valuation_le_one P m
    rwa [hvd, one_mul] at hmul
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, Derivation.map_add]
    exact (Valuation.map_add _ _ _).trans (max_le hx hy)
  | smul r x _ hx =>
    let O := FunctionField.ringOfIntegers Fq K
    rw [Algebra.smul_def, map_mul, D.leibniz, ← IsScalarTower.algebraMap_apply Fq[X] O K,
      hD_poly r, smul_eq_mul, smul_eq_mul]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, IsScalarTower.algebraMap_apply Fq[X] O K]
      have hr1 : P.valuation K (algebraMap O K (algebraMap Fq[X] O r)) ≤ 1 :=
        HeightOneSpectrum.valuation_le_one P (algebraMap Fq[X] O r)
      exact mul_le_one' hr1 hx
    · rw [map_mul, IsScalarTower.algebraMap_apply Fq[X] O K]
      have hx1 : P.valuation K (algebraMap O K x) ≤ 1 := HeightOneSpectrum.valuation_le_one P x
      have hr1 : P.valuation K (algebraMap O K (algebraMap Fq[X] O r.derivative)) ≤ 1 :=
        HeightOneSpectrum.valuation_le_one P (algebraMap Fq[X] O r.derivative)
      exact mul_le_one' hx1 hr1

lemma comap_ne_bot_of_heightOneSpectrum {Fq K : Type*} [Field Fq] [Field K]
    [Algebra Fq[X] K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FunctionField Fq K] [Algebra.IsSeparable (RatFunc Fq) K]
    (P : HeightOneSpectrum (FunctionField.ringOfIntegers Fq K)) :
    Ideal.comap (algebraMap Fq[X] (FunctionField.ringOfIntegers Fq K)) P.asIdeal ≠ ⊥ := by
  obtain ⟨x, hx_mem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.ne_bot
  let p : Fq[X][X] := minpoly Fq[X] x
  have hx_int : IsIntegral Fq[X] x := IsIntegralClosure.isIntegral Fq[X] K x
  have hp_irr : Irreducible p := minpoly.irreducible hx_int
  have ha0_ne : p.coeff 0 ≠ 0 := by
    intro h0
    have hdvd : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr h0
    rcases hdvd with ⟨q, hq_spec⟩
    rcases hp_irr.isUnit_or_isUnit hq_spec with hX | hq_unit
    · exact Polynomial.not_isUnit_X hX
    · have haev : Polynomial.aeval x p = 0 := minpoly.aeval Fq[X] x
      rw [hq_spec, map_mul, Polynomial.aeval_X] at haev
      obtain ⟨u, hu⟩ := hq_unit
      have hu_unit : IsUnit (Polynomial.aeval x q) := by
        rw [← hu]
        exact u.isUnit.map (Polynomial.aeval x : Fq[X][X] →ₐ[Fq[X]] FunctionField.ringOfIntegers Fq K).toRingHom
      exact hx0 (hu_unit.mul_left_eq_zero.mp haev)
  have hconst_mem : algebraMap Fq[X] (FunctionField.ringOfIntegers Fq K) (p.coeff 0) ∈ P.asIdeal := by
    have hp_eq := p.divX_mul_X_add
    have hp_aeval : Polynomial.aeval x p = 0 := minpoly.aeval Fq[X] x
    have haev := congrArg (Polynomial.aeval x) hp_eq
    rw [hp_aeval, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      add_eq_zero_iff_eq_neg] at haev
    have hneg : -(algebraMap Fq[X] (FunctionField.ringOfIntegers Fq K) (p.coeff 0)) ∈ P.asIdeal := by
      rw [← haev]
      exact Ideal.mul_mem_left _ _ hx_mem
    rw [← neg_neg (algebraMap Fq[X] (FunctionField.ringOfIntegers Fq K) (p.coeff 0))]
    exact P.asIdeal.neg_mem hneg
  intro hbot
  have : p.coeff 0 ∈ Ideal.comap (algebraMap Fq[X] (FunctionField.ringOfIntegers Fq K)) P.asIdeal :=
    hconst_mem
  rw [hbot, Ideal.mem_bot] at this
  exact ha0_ne this

set_option maxHeartbeats 800000 in
lemma generator_val_eq_exp_neg_one {Fq K : Type*} [Field Fq] [Field K]
    [Algebra Fq[X] K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FunctionField Fq K] [Algebra.IsSeparable (RatFunc Fq) K]
    (P : HeightOneSpectrum (FunctionField.ringOfIntegers Fq K))
    (Q : Ideal Fq[X]) (hQ_eq : Q = Ideal.comap (algebraMap Fq[X] _) P.asIdeal)
    (hQ_prime : Q.IsPrime) (hQ_ne_bot : Q ≠ ⊥)
    (g : Fq[X]) (hg0 : g ≠ 0) (hg_span : Q = Ideal.span {g})
    (α_O : FunctionField.ringOfIntegers Fq K)
    (f : Fq[X][X]) (hf_mon : f.Monic) (hf_aeval : Polynomial.aeval α_O f = 0)
    (hf'α_not_mem : Polynomial.aeval α_O f.derivative ∉ P.asIdeal)
    (c : Fq[X])
    (hvc : P.valuation K (algebraMap (FunctionField.ringOfIntegers Fq K) K
      (algebraMap Fq[X] (FunctionField.ringOfIntegers Fq K) c)) = 1)
    (hc_O : ∀ y : FunctionField.ringOfIntegers Fq K, ∃ A : Fq[X][X], c • y = Polynomial.aeval α_O A) :
    P.valuation K (algebraMap (FunctionField.ringOfIntegers Fq K) K (algebraMap Fq[X] _ g)) =
      WithZero.exp (-1) := by
  let O := FunctionField.ringOfIntegers Fq K
  classical
  let g_O : O := algebraMap Fq[X] O g
  have hg_lt : P.valuation K (algebraMap O K g_O) < 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_dvd,
      Ideal.dvd_span_singleton]
    have hmem : g ∈ Q := by rw [hg_span, Ideal.mem_span_singleton]
    rw [hQ_eq] at hmem
    exact hmem
  by_contra hg_ne
  have hg_le2 : P.valuation K (algebraMap O K g_O) ≤ WithZero.exp (-2 : ℤ) := by
    have hg_ne0 : P.valuation K (algebraMap O K g_O) ≠ 0 := by
      dsimp only [g_O]
      rw [ne_eq, Valuation.zero_iff, ← IsScalarTower.algebraMap_apply Fq[X] O K,
        IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K]
      intro h
      exact hg0 ((IsFractionRing.injective Fq[X] (RatFunc Fq))
        ((algebraMap (RatFunc Fq) K).injective (by simpa using h)))
    let k : ℤ := WithZero.log (P.valuation K (algebraMap O K g_O))
    have hk_eq : WithZero.exp k = P.valuation K (algebraMap O K g_O) := WithZero.exp_log hg_ne0
    have hk_lt : k < 0 := by
      rw [← WithZero.exp_lt_exp, hk_eq, WithZero.exp_zero]
      exact hg_lt
    have hk_ne : k ≠ -1 := by
      intro h
      apply hg_ne
      rw [← hk_eq, h]
    have hk_le : k ≤ -2 := by omega
    rw [← hk_eq, WithZero.exp_le_exp]
    exact hk_le
  have hQ_max : Q.IsMaximal := hQ_prime.isMaximal hQ_ne_bot
  let kQ := Fq[X] ⧸ Q
  let L := O ⧸ P.asIdeal
  let : Field kQ := Ideal.Quotient.field Q
  let : Field L := Ideal.Quotient.field P.asIdeal
  let πQ : Fq[X] →+* kQ := Ideal.Quotient.mk Q
  let πP : O →+* L := Ideal.Quotient.mk P.asIdeal
  let ι : kQ →+* L := Ideal.quotientMap P.asIdeal (algebraMap Fq[X] O) (fun x hx => by
    rw [← hQ_eq]; exact hx)
  let : Algebra kQ L := ι.toAlgebra
  have hπQ_surj : Function.Surjective πQ := Ideal.Quotient.mk_surjective
  have haeval_quot : ∀ p : Fq[X][X],
      πP (Polynomial.aeval α_O p) = Polynomial.aeval (πP α_O) (p.map πQ) := by
    intro p
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    have hcomp : πP.comp (algebraMap Fq[X] O) = (algebraMap kQ L).comp πQ := rfl
    rw [hcomp]
  let h : kQ[X] := minpoly kQ (πP α_O)
  obtain ⟨H, hH⟩ := Polynomial.map_surjective πQ hπQ_surj h
  have hdvd_f : h ∣ f.map πQ :=
    minpoly.dvd kQ (πP α_O) (by rw [← haeval_quot, hf_aeval, map_zero])
  obtain ⟨q_bar, hq_bar⟩ := hdvd_f
  obtain ⟨Qp, hQp⟩ := Polynomial.map_surjective πQ hπQ_surj q_bar
  have hsub_map : (f - H * Qp).map πQ = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, hH, hQp, ← hq_bar, sub_self]
  have hdvd_diff : Polynomial.C g ∣ f - H * Qp := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [← Ideal.mem_span_singleton, ← hg_span, ← Ideal.Quotient.eq_zero_iff_mem]
    change πQ ((f - H * Qp).coeff i) = 0
    rw [← Polynomial.coeff_map, hsub_map, Polynomial.coeff_zero]
  obtain ⟨R, hR⟩ := hdvd_diff
  have hHQ_eq :
      Polynomial.aeval α_O H * Polynomial.aeval α_O Qp = -(g_O * Polynomial.aeval α_O R) := by
    have := congrArg (Polynomial.aeval α_O) hR
    rw [map_sub, map_mul, hf_aeval, zero_sub, map_mul, Polynomial.aeval_C] at this
    exact neg_eq_iff_eq_neg.mp this
  have hf'α_bar : πP (Polynomial.aeval α_O f.derivative) =
      Polynomial.aeval (πP α_O) h.derivative * Polynomial.aeval (πP α_O) q_bar := by
    have hderiv := congrArg Polynomial.derivative hq_bar
    rw [Polynomial.derivative_map, Polynomial.derivative_mul] at hderiv
    have heval := congrArg (Polynomial.aeval (πP α_O)) hderiv
    rw [map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero, ← haeval_quot] at heval
    exact heval
  have hQp_not_mem : Polynomial.aeval α_O Qp ∉ P.asIdeal := by
    intro hmem
    have h0 : πP (Polynomial.aeval α_O Qp) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [haeval_quot, hQp] at h0
    rw [h0, mul_zero] at hf'α_bar
    exact hf'α_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp hf'α_bar)
  have hvQp : P.valuation K (algebraMap O K (Polynomial.aeval α_O Qp)) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact hQp_not_mem
  have hvH : P.valuation K (algebraMap O K (Polynomial.aeval α_O H)) ≤ WithZero.exp (-2 : ℤ) := by
    have hmul : P.valuation K (algebraMap O K (Polynomial.aeval α_O H)) *
        P.valuation K (algebraMap O K (Polynomial.aeval α_O Qp)) =
        P.valuation K (algebraMap O K g_O) * P.valuation K (algebraMap O K (Polynomial.aeval α_O R)) := by
      rw [← (P.valuation K).map_mul, ← (algebraMap O K).map_mul, hHQ_eq,
        (algebraMap O K).map_neg, (P.valuation K).map_neg, (algebraMap O K).map_mul,
        (P.valuation K).map_mul]
    rw [hvQp, mul_one] at hmul
    rw [hmul]
    exact (mul_le_mul' hg_le2 (HeightOneSpectrum.valuation_le_one P _)).trans_eq (mul_one _)
  obtain ⟨π₀, hπ₀⟩ := HeightOneSpectrum.intValuation_exists_uniformizer P
  obtain ⟨A, hA⟩ := hc_O π₀
  have hπ₀_mem : π₀ ∈ P.asIdeal :=
    Ideal.dvd_span_singleton.mp ((HeightOneSpectrum.intValuation_lt_one_iff_dvd P π₀).mp
      (by rw [hπ₀, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega))
  have hA_bar : Polynomial.aeval (πP α_O) (A.map πQ) = 0 := by
    rw [← haeval_quot, ← hA, Algebra.smul_def, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr hπ₀_mem, mul_zero]
  obtain ⟨b_bar, hb_bar⟩ := minpoly.dvd kQ (πP α_O) hA_bar
  obtain ⟨B, hB⟩ := Polynomial.map_surjective πQ hπQ_surj b_bar
  have hA_sub_map : (A - H * B).map πQ = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, hH, hB, ← hb_bar, sub_self]
  have hdvd_A : Polynomial.C g ∣ A - H * B := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [← Ideal.mem_span_singleton, ← hg_span, ← Ideal.Quotient.eq_zero_iff_mem]
    change πQ ((A - H * B).coeff i) = 0
    rw [← Polynomial.coeff_map, hA_sub_map, Polynomial.coeff_zero]
  obtain ⟨C_poly, hC_poly⟩ := hdvd_A
  have hcπ₀_eq : c • π₀ =
      Polynomial.aeval α_O H * Polynomial.aeval α_O B + g_O * Polynomial.aeval α_O C_poly := by
    have := congrArg (Polynomial.aeval α_O) hC_poly
    rw [map_sub, map_mul, map_mul, Polynomial.aeval_C, ← hA] at this
    exact (eq_add_of_sub_eq this).trans (add_comm _ _)
  have hle2 : P.valuation K (algebraMap O K (c • π₀)) ≤ WithZero.exp (-2 : ℤ) := by
    rw [hcπ₀_eq, map_add]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_mul]
      exact (mul_le_mul' hvH (HeightOneSpectrum.valuation_le_one P _)).trans_eq (mul_one _)
    · rw [map_mul, map_mul]
      exact (mul_le_mul' hg_le2 (HeightOneSpectrum.valuation_le_one P _)).trans_eq (mul_one _)
  have heq1 : P.valuation K (algebraMap O K (c • π₀)) = WithZero.exp (-1 : ℤ) := by
    rw [Algebra.smul_def, map_mul, map_mul, hvc, one_mul, HeightOneSpectrum.valuation_of_algebraMap, hπ₀]
  rw [heq1, WithZero.exp_le_exp] at hle2
  omega

set_option maxHeartbeats 800000 in
lemma good_prime_val_D_eq_one {Fq K : Type*} [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra Fq[X] K] [IsScalarTower Fq Fq[X] K]
    [Algebra (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K]
    [FunctionField Fq K] [Algebra.IsSeparable (RatFunc Fq) K]
    (D : Derivation Fq K K)
    (hD_poly : ∀ p : Fq[X], D (algebraMap Fq[X] K p) = algebraMap Fq[X] K p.derivative)
    (α_O : FunctionField.ringOfIntegers Fq K) (f : Fq[X][X])
    (hf_mon : f.Monic) (hf_aeval : Polynomial.aeval α_O f = 0)
    (s : Finset (FunctionField.ringOfIntegers Fq K))
    (hs : Submodule.span Fq[X] (s : Set (FunctionField.ringOfIntegers Fq K)) = ⊤)
    (c : Fq[X])
    (hc_O : ∀ y : FunctionField.ringOfIntegers Fq K, ∃ A : Fq[X][X], c • y = Polynomial.aeval α_O A)
    (d : FunctionField.ringOfIntegers Fq K)
    (hd_O : ∀ b ∈ s, ∃ m : FunctionField.ringOfIntegers Fq K,
      algebraMap _ K d * D (algebraMap _ K b) = algebraMap _ K m)
    (P : HeightOneSpectrum (FunctionField.ringOfIntegers Fq K))
    (hc_not_mem : algebraMap Fq[X] (FunctionField.ringOfIntegers Fq K) c ∉ P.asIdeal)
    (hf'α_not_mem : Polynomial.aeval α_O f.derivative ∉ P.asIdeal)
    (hd_not_mem : d ∉ P.asIdeal)
    (π : K) (hπ : P.valuation K π = WithZero.exp (-1)) :
    P.valuation K (D π) = 1 := by
  let O := FunctionField.ringOfIntegers Fq K
  classical
  have hvd : P.valuation K (algebraMap O K d) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact hd_not_mem
  have hvc : P.valuation K (algebraMap O K (algebraMap Fq[X] O c)) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact hc_not_mem
  have hD_O : ∀ x : O, P.valuation K (D (algebraMap O K x)) ≤ 1 :=
    deriv_O_le_one D hD_poly s hs d hd_O P hvd
  have hD_le_one : ∀ u : K, P.valuation K u ≤ 1 → P.valuation K (D u) ≤ 1 :=
    deriv_le_one_of_O D P hD_O
  let Q : Ideal Fq[X] := Ideal.comap (algebraMap Fq[X] O) P.asIdeal
  have hQ_prime : Q.IsPrime := Ideal.IsPrime.comap (algebraMap Fq[X] O)
  have hQ_ne_bot : Q ≠ ⊥ := comap_ne_bot_of_heightOneSpectrum P
  obtain ⟨g, hg_span⟩ := IsPrincipalIdealRing.principal Q
  change Q = Ideal.span {g} at hg_span
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, Ideal.span_singleton_zero] at hg_span
    exact hQ_ne_bot hg_span
  have hg_irr : Irreducible g := by
    rw [hg_span] at hQ_prime
    exact irreducible_iff_prime.mpr ((Ideal.span_singleton_prime hg0).mp hQ_prime)
  have hg_sep : g.Separable := PerfectField.separable_of_irreducible hg_irr
  have hg'_not_mem : g.derivative ∉ Q := by
    intro hmem
    rw [hg_span, Ideal.mem_span_singleton] at hmem
    have hcop : IsCoprime g g.derivative := hg_sep
    have hg_unit : IsUnit g := hcop.isUnit_of_dvd' (dvd_refl g) hmem
    exact hg_irr.not_isUnit hg_unit
  let g_O : O := algebraMap Fq[X] O g
  have hDg_val : P.valuation K (D (algebraMap O K g_O)) = 1 := by
    rw [← IsScalarTower.algebraMap_apply Fq[X] O K, hD_poly g,
      IsScalarTower.algebraMap_apply Fq[X] O K, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff]
    exact hg'_not_mem
  have hg_val : P.valuation K (algebraMap O K g_O) = WithZero.exp (-1) :=
    generator_val_eq_exp_neg_one P Q rfl hQ_prime hQ_ne_bot g hg0 hg_span α_O f
      hf_mon hf_aeval hf'α_not_mem c hvc hc_O
  have hg_ne0 : algebraMap O K g_O ≠ 0 := by
    intro h
    rw [h, map_zero] at hg_val
    exact WithZero.exp_ne_zero hg_val.symm
  let u : K := π / algebraMap O K g_O
  have hvu : P.valuation K u = 1 := by
    rw [map_div₀, hπ, hg_val, div_self WithZero.exp_ne_zero]
  have hvDu : P.valuation K (D u) ≤ 1 := hD_le_one u hvu.le
  have hπ_eq : π = u * algebraMap O K g_O := (div_mul_cancel₀ π hg_ne0).symm
  have hDπ_eq : D π = D u * algebraMap O K g_O + u * D (algebraMap O K g_O) := by
    conv_lhs => rw [hπ_eq, D.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm (algebraMap O K g_O)]
  have hlt : P.valuation K (D u * algebraMap O K g_O) < P.valuation K (u * D (algebraMap O K g_O)) := by
    rw [map_mul, map_mul, hvu, hDg_val, mul_one, hg_val]
    exact (mul_le_of_le_one_left zero_le' hvDu).trans_lt
      (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  rw [hDπ_eq, Valuation.map_add_eq_of_lt_right _ hlt, map_mul, hvu, hDg_val, mul_one]

lemma finite_places_le_one_bad (Fq K : Type*) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra Fq[X] K] [IsScalarTower Fq Fq[X] K]
    [Algebra (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K]
    [FunctionField Fq K] [Algebra.IsSeparable (RatFunc Fq) K]
    (D : Derivation Fq K K) (hDX : D (algebraMap (RatFunc Fq) K RatFunc.X) = 1) :
    {v : Valuation K ℤᵐ⁰ | Function.Surjective v ∧ v (algebraMap (RatFunc Fq) K RatFunc.X) ≤ 1 ∧
      ∃ π : K, v π = WithZero.exp (-1) ∧ v (D π) ≠ 1}.Finite := by
  let O := FunctionField.ringOfIntegers Fq K
  classical
  have hD_poly : ∀ p : Fq[X], D (algebraMap Fq[X] K p) = algebraMap Fq[X] K p.derivative := by
    intro p
    have hhom : IsScalarTower.toAlgHom Fq Fq[X] K = Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X) := by
      ext1
      simp [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K, RatFunc.algebraMap_X]
    have halg : algebraMap Fq[X] K p = Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X) p :=
      congrArg (fun φ : Fq[X] →ₐ[Fq] K => φ p) hhom
    rw [halg, Derivation.map_aeval, hDX, smul_eq_mul, mul_one]
    exact (congrArg (fun φ : Fq[X] →ₐ[Fq] K => φ p.derivative) hhom).symm
  obtain ⟨α_O, f, s, c, d, hf_mon, hf_aeval, hf'α_ne, hs, hc_ne, hc_O, hd_ne, hd_O⟩ :=
    exists_good_data Fq K D
  let c_O : O := algebraMap Fq[X] O c
  let f'α : O := Polynomial.aeval α_O f.derivative
  have hc_O_ne : c_O ≠ 0 := by
    have hc_ne0' : c ≠ 0 := hc_ne
    rwa [ne_eq, map_eq_zero_iff _ (FunctionField.ringOfIntegers.algebraMap_injective Fq K)]
  let bad : O := c_O * f'α * d
  have hbad_ne : bad ≠ 0 := mul_ne_zero (mul_ne_zero hc_O_ne hf'α_ne) hd_ne
  have hbad_I : (Ideal.span {bad} : Ideal O) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hbad_ne
  have hfin : {P : HeightOneSpectrum O | P.asIdeal ∣ Ideal.span {bad}}.Finite :=
    Ideal.finite_factors hbad_I
  refine Set.Finite.subset (hfin.image (fun P : HeightOneSpectrum O => P.valuation K)) ?_
  rintro v ⟨hv_surj, hvX, π, hπ, hDπ⟩
  obtain ⟨P, rfl⟩ := valuation_eq_adic_of_le_one Fq K v hv_surj hvX
  refine ⟨P, ?_, rfl⟩
  by_contra hP_not
  change ¬ P.asIdeal ∣ Ideal.span {bad} at hP_not
  rw [Ideal.dvd_span_singleton] at hP_not
  have hc_not_mem : c_O ∉ P.asIdeal :=
    fun h => hP_not (Ideal.mul_mem_right d _ (Ideal.mul_mem_right f'α _ h))
  have hf'α_not_mem : f'α ∉ P.asIdeal :=
    fun h => hP_not (Ideal.mul_mem_right d _ (Ideal.mul_mem_left P.asIdeal c_O h))
  have hd_not_mem : d ∉ P.asIdeal :=
    fun h => hP_not (Ideal.mul_mem_left P.asIdeal (c_O * f'α) h)
  exact hDπ (good_prime_val_D_eq_one D hD_poly α_O f hf_mon hf_aeval s hs c hc_O d hd_O
    P hc_not_mem hf'α_not_mem hd_not_mem π hπ)

lemma finite_places_lt_one_of_transcendental (Fq K : Type*) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] (s : K) (hs : Transcendental Fq s)
    (hfd : FiniteDimensional Fq⟮s⟯ K) (hsep : Algebra.IsSeparable Fq⟮s⟯ K) :
    {v : Valuation K ℤᵐ⁰ | Function.Surjective v ∧ v s < 1}.Finite := by
  let e : RatFunc Fq ≃ₐ[Fq] Fq⟮s⟯ := RatFunc.algEquivOfTranscendental s hs
  let φ : RatFunc Fq →ₐ[Fq] K := Fq⟮s⟯.val.comp e.toAlgHom
  let : Algebra (RatFunc Fq) K := φ.toAlgebra
  let : Algebra Fq[X] K := (φ.toRingHom.comp (algebraMap Fq[X] (RatFunc Fq))).toAlgebra
  have : IsScalarTower Fq (RatFunc Fq) K := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have : IsScalarTower Fq[X] (RatFunc Fq) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Fq Fq[X] K := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap Fq K a = φ (algebraMap Fq[X] (RatFunc Fq) (algebraMap Fq Fq[X] a))
    rw [← IsScalarTower.algebraMap_apply Fq Fq[X] (RatFunc Fq), φ.commutes]
  have : FunctionField Fq K := by
    let b := Module.finBasis Fq⟮s⟯ K
    refine (b.mapCoeffs e.symm ?_).finiteDimensional_of_finite
    intro c x
    simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, φ]
  have : Algebra.IsSeparable (RatFunc Fq) K :=
    Algebra.IsSeparable.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl K) (by
      ext u
      simp [RingHom.algebraMap_toAlgebra, φ, AlgEquiv.apply_symm_apply])
  have hX : algebraMap (RatFunc Fq) K RatFunc.X = s := by
    simp [RingHom.algebraMap_toAlgebra, φ, e]
  simpa [hX] using finite_places_lt_one Fq K

lemma finite_places_le_one_bad_of_transcendental (Fq K : Type*) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] (t : K) (ht : Transcendental Fq t)
    (hfd : FiniteDimensional Fq⟮t⟯ K) (hsep : Algebra.IsSeparable Fq⟮t⟯ K)
    (D : Derivation Fq K K) (hDt : D t = 1) :
    {v : Valuation K ℤᵐ⁰ | Function.Surjective v ∧ v t ≤ 1 ∧
      ∃ π : K, v π = WithZero.exp (-1) ∧ v (D π) ≠ 1}.Finite := by
  let e : RatFunc Fq ≃ₐ[Fq] Fq⟮t⟯ := RatFunc.algEquivOfTranscendental t ht
  let φ : RatFunc Fq →ₐ[Fq] K := Fq⟮t⟯.val.comp e.toAlgHom
  let : Algebra (RatFunc Fq) K := φ.toAlgebra
  let : Algebra Fq[X] K := (φ.toRingHom.comp (algebraMap Fq[X] (RatFunc Fq))).toAlgebra
  have : IsScalarTower Fq (RatFunc Fq) K := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have : IsScalarTower Fq[X] (RatFunc Fq) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Fq Fq[X] K := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap Fq K a = φ (algebraMap Fq[X] (RatFunc Fq) (algebraMap Fq Fq[X] a))
    rw [← IsScalarTower.algebraMap_apply Fq Fq[X] (RatFunc Fq), φ.commutes]
  have : FunctionField Fq K := by
    let b := Module.finBasis Fq⟮t⟯ K
    refine (b.mapCoeffs e.symm ?_).finiteDimensional_of_finite
    intro c x
    simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, φ]
  have : Algebra.IsSeparable (RatFunc Fq) K :=
    Algebra.IsSeparable.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl K) (by
      ext u
      simp [RingHom.algebraMap_toAlgebra, φ, AlgEquiv.apply_symm_apply])
  have hX : algebraMap (RatFunc Fq) K RatFunc.X = t := by
    simp [RingHom.algebraMap_toAlgebra, φ, e]
  simpa [hX] using finite_places_le_one_bad Fq K D (by rw [hX]; exact hDt)

end OMA.P_mo_234352

theorem OMA.solution : type_of% @OMA.S_mo_234352.main := by
  intro Fq K _ _ _ _ t ht hfd hsep D hDt
  have ht_inv_trans : Transcendental Fq t⁻¹ := by
    rwa [Transcendental, IsAlgebraic.inv_iff]
  have h_eq : Fq⟮t⁻¹⟯ = Fq⟮t⟯ := by
    refine le_antisymm ?_ ?_
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact inv_mem (IntermediateField.mem_adjoin_simple_self Fq t)
    · rw [IntermediateField.adjoin_simple_le_iff]
      simpa using inv_mem (IntermediateField.mem_adjoin_simple_self Fq t⁻¹)
  let e_eq : Fq⟮t⟯ ≃ₐ[Fq] Fq⟮t⁻¹⟯ := IntermediateField.equivOfEq h_eq.symm
  have hfd_inv : FiniteDimensional Fq⟮t⁻¹⟯ K := by
    let b := Module.finBasis Fq⟮t⟯ K
    refine (b.mapCoeffs e_eq ?_).finiteDimensional_of_finite
    intro c x
    simp [Algebra.smul_def, e_eq]
  have hsep_inv : Algebra.IsSeparable Fq⟮t⁻¹⟯ K :=
    Algebra.IsSeparable.of_equiv_equiv e_eq.toRingEquiv (RingEquiv.refl K) (by
      ext u
      simp [e_eq])
  have hfin1 := OMA.P_mo_234352.finite_places_le_one_bad_of_transcendental Fq K t ht hfd hsep D hDt
  have hfin2 := OMA.P_mo_234352.finite_places_lt_one_of_transcendental Fq K t⁻¹ ht_inv_trans hfd_inv hsep_inv
  refine Set.Finite.subset (hfin1.union hfin2) ?_
  rintro v ⟨hv_surj, hv_ex⟩
  rcases le_or_gt (v t) 1 with hle | hgt
  · exact Or.inl ⟨hv_surj, hle, hv_ex⟩
  · refine Or.inr ⟨hv_surj, ?_⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hgt
