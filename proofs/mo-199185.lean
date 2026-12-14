import OMAStatements.S_mo_199185

open OMA.S_mo_199185

namespace OMA.P_mo_199185

open Polynomial

private lemma eq_X_pow_mul_reverse_reverse {R : Type*} [CommRing R] [NoZeroDivisors R] (f : R[X]) :
    f = X ^ f.natTrailingDegree * f.reverse.reverse := by
  ext i
  rw [coeff_X_pow_mul']
  split_ifs with hi
  · rw [coeff_reverse]
    by_cases hf : f = 0
    · subst hf; simp
    have htd : f.natTrailingDegree ≤ f.natDegree := f.natTrailingDegree_le_natDegree
    have hrd : f.reverse.natDegree = f.natDegree - f.natTrailingDegree := f.reverse_natDegree
    by_cases hid : i ≤ f.natDegree
    · have h1 : i - f.natTrailingDegree ≤ f.reverse.natDegree := by rw [hrd]; omega
      rw [revAt_le h1, hrd]
      have h2 : f.natDegree - f.natTrailingDegree - (i - f.natTrailingDegree) = f.natDegree - i := by
        omega
      rw [h2, coeff_reverse, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hid]
    · have hgt : f.natDegree < i := lt_of_not_ge hid
      rw [coeff_eq_zero_of_natDegree_lt hgt]
      have h1 : f.reverse.natDegree < i - f.natTrailingDegree := by rw [hrd]; omega
      rw [revAt_eq_self_of_lt h1, coeff_reverse]
      by_cases hle : i - f.natTrailingDegree ≤ f.natDegree
      · rw [revAt_le hle]
        exact (coeff_eq_zero_of_lt_natTrailingDegree (by omega)).symm
      · rw [revAt_eq_self_of_lt (lt_of_not_ge hle)]
        exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · exact coeff_eq_zero_of_lt_natTrailingDegree (lt_of_not_ge hi)

private lemma removeZeroRoots_monic {f : ℤ[X]} (hf : f.Monic) :
    (removeZeroRoots f).Monic := by
  have h1 : f.reverse.reverse.Monic := by
    rw [Monic, reverse_leadingCoeff, reverse_trailingCoeff]
    exact hf.leadingCoeff
  exact h1.map (Int.castRingHom ℚ)

private lemma removeZeroRoots_coeff_zero_ne_zero {f : ℤ[X]} (hf : f.Monic) :
    (removeZeroRoots f).coeff 0 ≠ 0 := by
  rw [removeZeroRoots, coeff_map, coeff_zero_reverse, reverse_leadingCoeff]
  intro h
  have ht : f.trailingCoeff = 0 := by
    simpa [Int.castRingHom] using h
  exact (trailingCoeff_nonzero_iff_nonzero.mpr hf.ne_zero) ht

private lemma removeZeroRoots_natDegree_le (f : ℤ[X]) :
    (removeZeroRoots f).natDegree ≤ f.natDegree := by
  unfold removeZeroRoots
  exact natDegree_map_le.trans ((reverse_natDegree_le _).trans (reverse_natDegree_le _))

private lemma map_complex_eq_X_pow_mul (f : ℤ[X]) :
    f.map (Int.castRingHom ℂ) =
      X ^ f.natTrailingDegree * (removeZeroRoots f).map (algebraMap ℚ ℂ) := by
  have hcomp : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) := by
    ext; simp
  conv_lhs => rw [eq_X_pow_mul_reverse_reverse f]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, removeZeroRoots, map_map,
    ← hcomp]

private lemma isRoot_complex_iff {f : ℤ[X]} {α : ℂ} (hα : α ≠ 0) :
    (f.map (Int.castRingHom ℂ)).IsRoot α ↔
      ((removeZeroRoots f).map (algebraMap ℚ ℂ)).IsRoot α := by
  rw [map_complex_eq_X_pow_mul, IsRoot.def, eval_mul, eval_pow, eval_X,
    mul_eq_zero, IsRoot.def]
  simp [pow_ne_zero f.natTrailingDegree hα]

private lemma isRoot_derivative_complex_iff {f : ℤ[X]} {α : ℂ} (hα : α ≠ 0)
    (hroot : ((removeZeroRoots f).map (algebraMap ℚ ℂ)).IsRoot α) :
    (f.map (Int.castRingHom ℂ)).derivative.IsRoot α ↔
      ((removeZeroRoots f).map (algebraMap ℚ ℂ)).derivative.IsRoot α := by
  rw [map_complex_eq_X_pow_mul, derivative_mul, derivative_X_pow]
  simp only [IsRoot.def, eval_add, eval_mul, eval_pow, eval_natCast, eval_X, hroot.eq_zero,
    mul_zero, zero_add]
  rw [mul_eq_zero]
  simp [pow_ne_zero f.natTrailingDegree hα]

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (p : R[X]) (a : R) (k : ℕ) :
    (p.comp (C a * X)).coeff k = p.coeff k * a ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [add_comp, coeff_add, hp, hq, add_mul]
  | monomial n c =>
    rw [monomial_comp, mul_pow, ← C_pow, C_mul_X_pow_eq_monomial, coeff_C_mul,
      coeff_monomial, coeff_monomial]
    split_ifs with h <;> simp [h]

private lemma aeval_rootQuotientPolynomial {f : ℤ[X]} (hf : f.Monic) (t : ℂ) :
    aeval t (rootQuotientPolynomial f) =
      (((removeZeroRoots f).map (algebraMap ℚ ℂ)).roots.map
        (fun β => ((removeZeroRoots f).map (algebraMap ℚ ℂ)).eval (t * β))).prod := by
  set g₀ : ℚ[X] := removeZeroRoots f
  have hg₀m : g₀.Monic := removeZeroRoots_monic hf
  set g : ℚ[X][X] := g₀.map C
  have hgd : g.natDegree = g₀.natDegree := natDegree_map_eq_of_injective C_injective g₀
  set h : ℚ[X][X] := g.comp (C (X : ℚ[X]) * X)
  have hdeg_lin : (C (X : ℚ[X]) * X).natDegree = 1 := natDegree_C_mul_X _ X_ne_zero
  have hhd : h.natDegree = g₀.natDegree := by
    rw [← hgd]
    simp [h, natDegree_comp, hdeg_lin]
  set φ : ℚ[X] →+* ℂ := eval₂RingHom (algebraMap ℚ ℂ) t
  have hφg : g.map φ = g₀.map (algebraMap ℚ ℂ) := by
    rw [map_map]
    congr 1
    ext q
    simp [φ]
  have hφh : h.map φ = (g₀.map (algebraMap ℚ ℂ)).comp (C t * X) := by
    rw [map_comp, hφg, Polynomial.map_mul, map_C, Polynomial.map_X]
    simp [φ]
  have hdeg_rhs : ((g₀.map (algebraMap ℚ ℂ)).comp (C t * X)).natDegree ≤ g₀.natDegree := by
    calc ((g₀.map (algebraMap ℚ ℂ)).comp (C t * X)).natDegree
        ≤ (g₀.map (algebraMap ℚ ℂ)).natDegree * (C t * X).natDegree := natDegree_comp_le
      _ ≤ (g₀.map (algebraMap ℚ ℂ)).natDegree * 1 :=
          Nat.mul_le_mul_left _ ((natDegree_C_mul_le t X).trans natDegree_X_le)
      _ = g₀.natDegree := by rw [mul_one, natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective g₀]
  have hsplit : (g₀.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hgC_deg : (g₀.map (algebraMap ℚ ℂ)).natDegree = g₀.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective g₀
  have hgC_mon : (g₀.map (algebraMap ℚ ℂ)).Monic := hg₀m.map (algebraMap ℚ ℂ)
  change φ (g.resultant h g.natDegree h.natDegree) = _
  rw [← resultant_map_map, hφg, hφh, hgd, hhd]
  conv_lhs => arg 3; rw [← hgC_deg]
  rw [resultant_eq_prod_eval _ _ g₀.natDegree hdeg_rhs hsplit]
  rw [hgC_mon.leadingCoeff, one_pow, one_mul]
  congr 1
  refine Multiset.map_congr rfl fun β _ => ?_
  simp [eval_comp]

private lemma rootQuotientPolynomial_ne_zero {f : ℤ[X]} (hf : f.Monic) :
    rootQuotientPolynomial f ≠ 0 := by
  intro h0
  have hev := aeval_rootQuotientPolynomial hf 0
  rw [h0, map_zero] at hev
  set gC := (removeZeroRoots f).map (algebraMap ℚ ℂ)
  have hne : gC.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_map, ne_eq, map_eq_zero]
    exact removeZeroRoots_coeff_zero_ne_zero hf
  have hprod : (gC.roots.map (fun β => gC.eval (0 * β))).prod = gC.eval 0 ^ gC.roots.card := by
    simp [zero_mul]
  rw [hprod] at hev
  exact pow_ne_zero _ hne hev.symm

private lemma rootQuotientPolynomial_natDegree_le {f : ℤ[X]} (hf : f.Monic) :
    (rootQuotientPolynomial f).natDegree ≤ f.natDegree ^ 2 := by
  set g₀ : ℚ[X] := removeZeroRoots f
  set g : ℚ[X][X] := g₀.map C
  have hgd : g.natDegree = g₀.natDegree := natDegree_map_eq_of_injective C_injective g₀
  set h : ℚ[X][X] := g.comp (C (X : ℚ[X]) * X)
  have hdeg_lin : (C (X : ℚ[X]) * X).natDegree = 1 := natDegree_C_mul_X _ X_ne_zero
  have hhd : h.natDegree = g₀.natDegree := by
    rw [← hgd]
    simp [h, natDegree_comp, hdeg_lin]
  have hcoeff_g : ∀ k, (g.coeff k).natDegree = 0 := by
    intro k
    rw [coeff_map]
    exact natDegree_C _
  have hcoeff_h : ∀ k, (h.coeff k).natDegree ≤ g₀.natDegree := by
    intro k
    dsimp only [h]
    rw [coeff_comp_C_mul_X]
    by_cases hk : k ≤ g₀.natDegree
    · have hc : g.coeff k = C (g₀.coeff k) := coeff_map C k
      rw [hc]
      exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact hk)
    · have hkgt : g.natDegree < k := hgd ▸ lt_of_not_ge hk
      rw [coeff_eq_zero_of_natDegree_lt hkgt, zero_mul, natDegree_zero]
      exact Nat.zero_le _
  change (g.resultant h g.natDegree h.natDegree).natDegree ≤ f.natDegree ^ 2
  rw [resultant, Matrix.det_apply]
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  constructor
  · exact Nat.zero_le _
  · intro σ _
    refine (natDegree_smul_le _ _).trans ?_
    refine (natDegree_prod_le _ _).trans ?_
    have hsum : ∑ i : Fin (g.natDegree + h.natDegree),
        ((g.sylvester h g.natDegree h.natDegree) (σ i) i).natDegree ≤ g₀.natDegree ^ 2 := by
      have hsplit :
          (∑ i : Fin (g.natDegree + h.natDegree),
            ((g.sylvester h g.natDegree h.natDegree) (σ i) i).natDegree) =
          (∑ i : Fin g.natDegree,
            ((g.sylvester h g.natDegree h.natDegree) (σ (Fin.castAdd h.natDegree i))
              (Fin.castAdd h.natDegree i)).natDegree) +
          (∑ i : Fin h.natDegree,
            ((g.sylvester h g.natDegree h.natDegree) (σ (Fin.natAdd g.natDegree i))
              (Fin.natAdd g.natDegree i)).natDegree) := by
        rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
        rfl
      rw [hsplit]
      have hleft :
          ∑ i : Fin g.natDegree,
            ((g.sylvester h g.natDegree h.natDegree) (σ (Fin.castAdd h.natDegree i))
              (Fin.castAdd h.natDegree i)).natDegree ≤ g₀.natDegree ^ 2 := by
        calc ∑ i : Fin g.natDegree,
              ((g.sylvester h g.natDegree h.natDegree) (σ (Fin.castAdd h.natDegree i))
                (Fin.castAdd h.natDegree i)).natDegree
            ≤ ∑ _i : Fin g.natDegree, g₀.natDegree := by
              refine Finset.sum_le_sum fun i _ => ?_
              simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
              split_ifs
              · exact hcoeff_h _
              · simp
          _ = g.natDegree * g₀.natDegree := by simp
          _ = g₀.natDegree ^ 2 := by rw [hgd, sq]
      have hright :
          ∑ i : Fin h.natDegree,
            ((g.sylvester h g.natDegree h.natDegree) (σ (Fin.natAdd g.natDegree i))
              (Fin.natAdd g.natDegree i)).natDegree = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
        split_ifs
        · exact hcoeff_g _
        · simp
      rw [hright, add_zero]
      exact hleft
    exact hsum.trans (Nat.pow_le_pow_left (removeZeroRoots_natDegree_le f) 2)

private lemma nat_le_two_mul_totient_sq {k : ℕ} (hk : 0 < k) : k ≤ 2 * k.totient ^ 2 := by
  have hk0 : k ≠ 0 := hk.ne'
  have hprod := Nat.factorization_prod_pow_eq_self hk0
  have htot := Nat.totient_eq_prod_factorization hk0
  have hprime_bound : ∀ p ∈ k.primeFactors,
      p ^ (k.factorization p) ≤ (if p = 2 then 2 else 1) *
        (p ^ (k.factorization p - 1) * (p - 1)) ^ 2 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have ha : 1 ≤ k.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp_prime hk0 (Nat.dvd_of_mem_primeFactors hp)
    set a := k.factorization p
    split_ifs with h2
    · subst h2
      rw [show (2 - 1 : ℕ) = 1 by rfl, mul_one, ← pow_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    · rw [one_mul, mul_pow, ← pow_mul]
      have hp3 : 3 ≤ p := by
        have := hp_prime.two_le
        omega
      have hsq : p ≤ (p - 1) ^ 2 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hp3
        rw [show (3 + m - 1 : ℕ) = m + 2 by omega]
        nlinarith
      calc p ^ a = p ^ (a - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel ha]
        _ ≤ p ^ (2 * (a - 1)) * (p - 1) ^ 2 := by
            refine Nat.mul_le_mul ?_ hsq
            exact Nat.pow_le_pow_right hp_prime.pos (by omega)
        _ = p ^ ((a - 1) * 2) * (p - 1) ^ 2 := by rw [mul_comm 2 (a - 1)]
  calc k = ∏ p ∈ k.primeFactors, p ^ (k.factorization p) := hprod.symm
    _ ≤ ∏ p ∈ k.primeFactors, ((if p = 2 then 2 else 1) *
          (p ^ (k.factorization p - 1) * (p - 1)) ^ 2) := Finset.prod_le_prod' hprime_bound
    _ = (∏ p ∈ k.primeFactors, (if p = 2 then 2 else 1)) *
          ∏ p ∈ k.primeFactors, (p ^ (k.factorization p - 1) * (p - 1)) ^ 2 := Finset.prod_mul_distrib
    _ ≤ 2 * (∏ p ∈ k.primeFactors, (p ^ (k.factorization p - 1) * (p - 1))) ^ 2 := by
        rw [← Finset.prod_pow]
        refine Nat.mul_le_mul ?_ le_rfl
        by_cases h2 : (2 : ℕ) ∈ k.primeFactors
        · rw [Finset.prod_eq_single 2]
          · simp
          · intro b _ hb2; simp [hb2]
          · intro habs; exact absurd h2 habs
        · rw [Finset.prod_eq_one]
          · norm_num
          · intro b hb
            have hb2 : b ≠ 2 := fun h => h2 (h ▸ hb)
            simp [hb2]
    _ = 2 * k.totient ^ 2 := by
        rw [htot]
        rfl

private lemma not_squarefree_iff_exists_common_root {g : ℚ[X]} (hg : g ≠ 0) :
    ¬ Squarefree g ↔ ∃ α : ℂ, (g.map (algebraMap ℚ ℂ)).IsRoot α ∧
      (g.map (algebraMap ℚ ℂ)).derivative.IsRoot α := by
  rw [← PerfectField.separable_iff_squarefree, ← separable_map (algebraMap ℚ ℂ)]
  set gC := g.map (algebraMap ℚ ℂ)
  have hgC : gC ≠ 0 := Polynomial.map_ne_zero hg
  rw [separable_def]
  constructor
  · intro hnc
    set d := EuclideanDomain.gcd gC gC.derivative
    have hd0 : d ≠ 0 := by
      intro hd
      exact hgC ((EuclideanDomain.gcd_eq_zero_iff.mp hd).1)
    have hdeg : 0 < d.natDegree := by
      by_contra h0
      have hd0' : d.natDegree = 0 := Nat.eq_zero_of_not_pos h0
      obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hd0'
      have hc0 : c ≠ 0 := by
        intro hcz
        subst hcz
        simp at hc
        exact hd0 hc.symm
      have hbez : d = gC * EuclideanDomain.gcdA gC gC.derivative +
          gC.derivative * EuclideanDomain.gcdB gC gC.derivative :=
        EuclideanDomain.gcd_eq_gcd_ab gC gC.derivative
      rw [← hc] at hbez
      apply hnc
      refine ⟨C c⁻¹ * EuclideanDomain.gcdA gC gC.derivative,
        C c⁻¹ * EuclideanDomain.gcdB gC gC.derivative, ?_⟩
      calc (C c⁻¹ * EuclideanDomain.gcdA gC gC.derivative) * gC +
            (C c⁻¹ * EuclideanDomain.gcdB gC gC.derivative) * gC.derivative
          = C c⁻¹ * (gC * EuclideanDomain.gcdA gC gC.derivative +
              gC.derivative * EuclideanDomain.gcdB gC gC.derivative) := by ring
        _ = C c⁻¹ * C c := by rw [← hbez]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
    have hdeg_ne : d.degree ≠ 0 := (natDegree_pos_iff_degree_pos.mp hdeg).ne'
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root d hdeg_ne
    refine ⟨α, ?_, ?_⟩
    · obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left gC gC.derivative
      change gC = d * q at hq
      rw [IsRoot.def, hq, eval_mul, hα.eq_zero, zero_mul]
    · obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right gC gC.derivative
      change gC.derivative = d * q at hq
      rw [IsRoot.def, hq, eval_mul, hα.eq_zero, zero_mul]
  · rintro ⟨α, h1, h2⟩ ⟨a, b, hab⟩
    have hev := congr_arg (eval α) hab
    simp only [eval_add, eval_mul, h1.eq_zero, h2.eq_zero, mul_zero, add_zero, eval_one] at hev
    exact zero_ne_one hev

end OMA.P_mo_199185

theorem OMA.solution : type_of% @OMA.S_mo_199185.main := by
  intro f countMultiplicity hf
  set g₀ := removeZeroRoots f
  set gC := g₀.map (algebraMap ℚ ℂ)
  have hg₀m : g₀.Monic := OMA.P_mo_199185.removeZeroRoots_monic hf
  have hg₀_ne : g₀ ≠ 0 := hg₀m.ne_zero
  have hgC_ne : gC ≠ 0 := Polynomial.map_ne_zero hg₀_ne
  have hgC_zero : gC.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, ne_eq, map_eq_zero]
    exact OMA.P_mo_199185.removeZeroRoots_coeff_zero_ne_zero hf
  constructor
  · rintro ⟨α, β, hα0, hβ0, hαr, hβr, hpair, k, hkpos, hpow⟩
    have hgα : gC.IsRoot α := (OMA.P_mo_199185.isRoot_complex_iff hα0).mp hαr
    have hgβ : gC.IsRoot β := (OMA.P_mo_199185.isRoot_complex_iff hβ0).mp hβr
    by_cases h_eq : α = β
    · subst h_eq
      rcases hpair with hne | ⟨hcm, hderiv⟩
      · exact absurd rfl hne
      · left
        refine ⟨hcm, ?_⟩
        rw [OMA.P_mo_199185.not_squarefree_iff_exists_common_root hg₀_ne]
        exact ⟨α, hgα, (OMA.P_mo_199185.isRoot_derivative_complex_iff hα0 hgα).mp hderiv⟩
    · right
      set ζ : ℂ := α / β
      have hζ_ne_one : ζ ≠ 1 := by
        intro h1
        apply h_eq
        exact (div_eq_one_iff_eq hβ0).mp h1
      have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hkpos, hpow⟩
      set n := orderOf ζ
      have hn_pos : 0 < n := hfin.orderOf_pos
      have hn_ge2 : 2 ≤ n := by
        by_contra hlt
        have hn1 : n = 1 := by omega
        exact hζ_ne_one (orderOf_eq_one_iff.mp hn1)
      have hprim : IsPrimitiveRoot ζ n := IsPrimitiveRoot.orderOf ζ
      have haeval : Polynomial.aeval ζ (rootQuotientPolynomial f) = 0 := by
        rw [OMA.P_mo_199185.aeval_rootQuotientPolynomial hf ζ]
        rw [Multiset.prod_eq_zero_iff]
        simp only [Multiset.mem_map]
        refine ⟨β, (Polynomial.mem_roots hgC_ne).mpr hgβ, ?_⟩
        rw [show ζ * β = α from div_mul_cancel₀ α hβ0]
        exact hgα.eq_zero
      have hdvd : Polynomial.cyclotomic n ℚ ∣ rootQuotientPolynomial f := by
        rw [Polynomial.cyclotomic_eq_minpoly_rat hprim hn_pos]
        exact minpoly.dvd ℚ ζ haeval
      have hn_bound : n ≤ 2 * f.natDegree ^ 4 := by
        have htot : n.totient ≤ f.natDegree ^ 2 := by
          rw [← Polynomial.natDegree_cyclotomic n ℚ]
          exact (Polynomial.natDegree_le_of_dvd hdvd
            (OMA.P_mo_199185.rootQuotientPolynomial_ne_zero hf)).trans
            (OMA.P_mo_199185.rootQuotientPolynomial_natDegree_le hf)
        calc n ≤ 2 * n.totient ^ 2 := OMA.P_mo_199185.nat_le_two_mul_totient_sq hn_pos
          _ ≤ 2 * (f.natDegree ^ 2) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left htot 2)
          _ = 2 * f.natDegree ^ 4 := by ring
      exact ⟨n, hn_ge2, hn_bound, hdvd⟩
  · rintro (⟨hcm, hnsq⟩ | ⟨k, hk2, _, hdvd⟩)
    · rw [OMA.P_mo_199185.not_squarefree_iff_exists_common_root hg₀_ne] at hnsq
      obtain ⟨α, hgα, hgderiv⟩ := hnsq
      have hα0 : α ≠ 0 := by
        intro h0
        subst h0
        exact hgC_zero hgα.eq_zero
      refine ⟨α, α, hα0, hα0, (OMA.P_mo_199185.isRoot_complex_iff hα0).mpr hgα,
        (OMA.P_mo_199185.isRoot_complex_iff hα0).mpr hgα, Or.inr ⟨hcm, ?_⟩, 1, one_pos, ?_⟩
      · exact (OMA.P_mo_199185.isRoot_derivative_complex_iff hα0 hgα).mpr hgderiv
      · simp [div_self hα0]
    · have hk0 : k ≠ 0 := by omega
      have hkpos : 0 < k := by omega
      set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)
      have hprim : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hk0
      have hζ_ne_one : ζ ≠ 1 := hprim.ne_one (by omega)
      have hζ_pow : ζ ^ k = 1 := hprim.pow_eq_one
      have hζ_cyc : (Polynomial.cyclotomic k ℚ).aeval ζ = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
        exact (hprim.isRoot_cyclotomic hkpos).eq_zero
      have hR_zero : (rootQuotientPolynomial f).aeval ζ = 0 := by
        obtain ⟨q, hq⟩ := hdvd
        rw [hq, map_mul, hζ_cyc, zero_mul]
      rw [OMA.P_mo_199185.aeval_rootQuotientPolynomial hf ζ, Multiset.prod_eq_zero_iff] at hR_zero
      simp only [Multiset.mem_map] at hR_zero
      obtain ⟨β, hβmem, hζβ⟩ := hR_zero
      have hgβ : gC.IsRoot β := (Polynomial.mem_roots hgC_ne).mp hβmem
      have hβ0 : β ≠ 0 := by
        intro h0
        subst h0
        exact hgC_zero hgβ.eq_zero
      set α := ζ * β
      have hgα : gC.IsRoot α := hζβ
      have hα0 : α ≠ 0 := mul_ne_zero (hprim.ne_zero hk0) hβ0
      refine ⟨α, β, hα0, hβ0, (OMA.P_mo_199185.isRoot_complex_iff hα0).mpr hgα,
        (OMA.P_mo_199185.isRoot_complex_iff hβ0).mpr hgβ, Or.inl ?_, k, hkpos, ?_⟩
      · intro heq
        apply hζ_ne_one
        exact mul_right_cancel₀ hβ0 (by simpa [α] using heq)
      · rw [show α / β = ζ from mul_div_cancel_right₀ ζ hβ0]
        exact hζ_pow
