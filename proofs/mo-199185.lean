import OMAStatements.S_mo_199185

open OMA.S_mo_199185 Polynomial IntermediateField

namespace OMA.P_mo_199185

lemma power_rational (p : ℚ[X]) (hm : p.Monic) (hd : p.natDegree = 3)
    (hi : Irreducible p) {a b : ℂ} (ha : aeval a p = 0) (hb : aeval b p = 0)
    (hab : a ≠ b) {n : ℕ} (hpow : a ^ n = b ^ n) :
    ∃ q : ℚ, (algebraMap ℚ ℂ) q = a ^ n := by
  classical
  have hp : p = minpoly ℚ a := minpoly.eq_of_irreducible_of_monic hi ha hm
  have ia : IsIntegral ℚ a := ⟨p, hm, ha⟩
  let K := IntermediateField.adjoin ℚ ({a} : Set ℂ)
  letI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional ia
  let x : K := ⟨a, mem_adjoin_simple_self ℚ a⟩
  have hK : Module.finrank ℚ K = 3 := by
    rw [IntermediateField.adjoin.finrank ia, ← hp, hd]
  have hx : minpoly ℚ (x ^ n) = minpoly ℚ (a ^ n) := by
    symm
    exact minpoly.algHom_eq K.val K.val.injective (x ^ n)
  have hdiv := minpoly.degree_dvd (IsIntegral.of_finite ℚ (x ^ n))
  rw [hK, hx] at hdiv
  have hcases : (minpoly ℚ (a ^ n)).natDegree = 1 ∨
      (minpoly ℚ (a ^ n)).natDegree = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdiv
  rcases hcases with h | h
  · exact minpoly.natDegree_eq_one_iff.mp h
  · exfalso
    let L := IntermediateField.adjoin ℚ ({a ^ n} : Set ℂ)
    have hLK : L ≤ K := adjoin_simple_le_iff.mpr (K.pow_mem (mem_adjoin_simple_self ℚ a) n)
    have hL : Module.finrank ℚ L = 3 := by
      rw [IntermediateField.adjoin.finrank (ia.pow n), h]
    have hEq : L = K := eq_of_le_of_finrank_eq hLK (hL.trans hK.symm)
    let z : {z // z ∈ (minpoly ℚ a).aroots ℂ} :=
      ⟨b, mem_aroots.mpr ⟨minpoly.ne_zero ia, hp ▸ hb⟩⟩
    let φ : K →ₐ[ℚ] ℂ := (algHomAdjoinIntegralEquiv ℚ ia).symm z
    have hφ : φ x = b := algHomAdjoinIntegralEquiv_symm_apply_gen ℚ ia z
    have he : K.val = φ := by
      apply algHom_ext_of_eq_adjoin ℚ hEq.symm
      intro y hy
      have hy' : y = a ^ n := Set.mem_singleton_iff.mp hy
      subst y
      change a ^ n = φ (x ^ n)
      rw [map_pow, hφ, hpow]
    apply hab
    exact (show a = K.val x from rfl).trans ((DFunLike.congr_fun he x).trans hφ)

lemma norm_prod_eq (s : Multiset ℂ) (r : ℝ) (h : ∀ z ∈ s, ‖z‖ = r) :
    ‖s.prod‖ = r ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, h a (by simp), ih (fun z hz => h z (by simp [hz])),
      Multiset.card_cons, pow_succ, mul_comm]

end OMA.P_mo_199185

open OMA.P_mo_199185

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_199185.main := by
  classical
  intro f hf hd hi
  let p := f.map (Int.castRingHom ℚ)
  have pm : p.Monic := hf.map _
  have pd : p.natDegree = 3 := by simpa [p] using (hf.natDegree_map (Int.castRingHom ℚ)).trans hd
  change Irreducible p at hi
  have pa (z : ℂ) : aeval z p = aeval z f := by
    symm
    apply aeval_eq_aeval_map
    ext i
    simp
  constructor
  · rintro ⟨a, b, hab, ha, hb, hfin⟩
    have hpa : aeval a p = 0 := (pa a).trans ha
    have hpb : aeval b p = 0 := (pa b).trans hb
    obtain ⟨n, hn, hpow⟩ := hfin.exists_pow_eq_one
    have hbe : b ≠ 0 := by
      intro h
      simp [h, zero_pow hn.ne'] at hpow
    have hpw : a ^ n = b ^ n := by
      rw [div_pow, div_eq_iff (pow_ne_zero n hbe), one_mul] at hpow
      exact hpow
    obtain ⟨q, hq⟩ := power_rational p pm pd hi hpa hpb hab hpw
    have hdiv : p ∣ X ^ n - C q := by
      rw [minpoly.eq_of_irreducible_of_monic hi hpa pm]
      apply minpoly.dvd
      simp [hq]
    have hall (z : ℂ) (hz : aeval z p = 0) : ‖z‖ = ‖a‖ := by
      have hh : aeval z (X ^ n - C q) = 0 := by
        obtain ⟨g, hg⟩ := hdiv
        rw [hg, map_mul, hz, zero_mul]
      have hzpow : z ^ n = a ^ n := by simpa [hq, sub_eq_zero] using hh
      apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn.ne').mp
      simpa only [norm_pow] using congrArg norm hzpow
    let P := f.map (Int.castRingHom ℝ)
    have Pm : P.Monic := hf.map _
    have Pd : P.natDegree = 3 := by simpa [P] using hf.natDegree_map (Int.castRingHom ℝ) |>.trans hd
    have hr : ∃ r : ℝ, P.IsRoot r := by
      by_contra! h
      have h1 := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
        (P := P) (x := 0) (fun y hy => (h y hy).elim) (by simp [Pm.leadingCoeff])
      have h2 := zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
        (P := P) (x := 0) (fun y hy => (h y hy).elim) (by simp [Pd, Pm.leadingCoeff, Int.negOnePow])
      norm_num [Pd, Int.negOnePow] at h2
      linarith
    obtain ⟨r, hr⟩ := hr
    have hra : aeval (r : ℂ) p = 0 := by
      rw [pa, aeval_def]
      change (f.map (Int.castRingHom ℝ)).eval r = 0 at hr
      rw [eval_map] at hr
      have h := congrArg Complex.ofRealHom hr
      rw [hom_eval₂, map_zero] at h
      have hmap : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := by
        ext i
        simp
      change f.eval₂ (Int.castRingHom ℂ) (r : ℂ) = 0
      simpa only [hmap, Complex.ofRealHom_eq_coe] using h
    let Q := p.map (algebraMap ℚ ℂ)
    have Qm : Q.Monic := pm.map _
    have Qd : Q.natDegree = 3 := by simpa [Q] using (pm.natDegree_map (algebraMap ℚ ℂ)).trans pd
    have Qs : Q.Splits := IsAlgClosed.splits _
    have hc := Qs.coeff_zero_eq_prod_roots_of_monic Qm
    have hc' : ‖(f.coeff 0 : ℂ)‖ = ‖a‖ ^ 3 := by
      have hnprod := congrArg norm hc
      rw [Qd, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_prod_eq _ ‖a‖ (fun z hz => hall z (by
          rw [← eval_map_algebraMap]
          exact (mem_roots Qm.ne_zero).mp hz)),
        ← Qs.natDegree_eq_card_roots, Qd] at hnprod
      simpa [Q, p, coeff_map] using hnprod
    have hnorm := hall (r : ℂ) hra
    have habs : |r ^ 3| = |(f.coeff 0 : ℝ)| := by
      rw [abs_pow]
      simpa [← hnorm, Complex.norm_real] using hc'.symm
    have heq : r ^ 3 = (f.coeff 0 : ℝ) ∨ r ^ 3 = -(f.coeff 0 : ℝ) := abs_eq_abs.mp habs
    have hex : ∃ c : ℤ, r ^ 3 + c = 0 := by
      rcases heq with h | h
      · exact ⟨-f.coeff 0, by push_cast; linarith⟩
      · exact ⟨f.coeff 0, by linarith⟩
    obtain ⟨c, hc⟩ := hex
    have hroot : aeval (r : ℂ) (X ^ 3 + C (c : ℚ)) = 0 := by
      have h : (r : ℂ) ^ 3 + (c : ℂ) = 0 := by exact_mod_cast hc
      simpa using h
    have hpol := eq_of_monic_of_dvd_of_natDegree_le pm
      (monic_X_pow_add_C (c : ℚ) (by decide : 3 ≠ 0))
      (show p ∣ X ^ 3 + C (c : ℚ) by
        rw [minpoly.eq_of_irreducible_of_monic hi hra pm]
        exact minpoly.dvd ℚ _ hroot)
      (by rw [natDegree_X_pow_add_C, pd])
    refine ⟨c, (Polynomial.map_injective (Int.castRingHom ℚ) (by exact Int.cast_injective)) ?_⟩
    simpa [p] using hpol.symm
  · rintro ⟨c, rfl⟩
    have hc : c ≠ 0 := by
      intro h
      subst c
      simp [p] at hi
      exact not_irreducible_pow (by decide : 3 ≠ 1) hi
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (-(c : ℂ)) (by decide : 0 < 3)
    have hb0 : b ≠ 0 := by
      intro h
      simp [h] at hb
      exact hc (by exact_mod_cast hb)
    let ζ := Complex.exp (2 * Real.pi * Complex.I / 3)
    have hz : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
    have ha : (ζ * b) ^ 3 = -(c : ℂ) := by rw [mul_pow, hz.pow_eq_one, one_mul, hb]
    refine ⟨ζ * b, b, ?_, ?_, ?_, ?_⟩
    · intro h
      exact hz.ne_one (by decide) (mul_right_cancel₀ hb0 (by simpa using h))
    · simp [ha]
    · simp [hb]
    · rw [mul_div_cancel_right₀ _ hb0]
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by decide, hz.pow_eq_one⟩
