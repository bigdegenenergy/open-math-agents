import OMAStatements.S_mo_393769

open OMA.S_mo_393769

namespace OMA.P_mo_393769

variable {ι K : Type*} [Fintype ι] [Field K]

lemma chart_iff (d : ι → ℤ) (m : ℕ) (x : K) (c : FiberExponent ι m → K) :
    c ∈ chartCoefficients d m x ↔ ∀ a, weight d a.val < 0 → c a = 0 := by
  constructor
  · rintro ⟨l, r, hg, he⟩ a ha
    have hl : l a = 0 := by
      ext n
      have hh := hg a (n : ℤ)
      have hn : weight d a.val - (n : ℤ) < 0 := by omega
      simpa [coeffAt, show ¬ (n : ℤ) ≤ weight d a.val by omega] using hh
    rw [← he a, hl, Polynomial.eval_zero]
  · intro h
    refine ⟨fun a => Polynomial.C (c a), fun a => Polynomial.monomial (weight d a.val).toNat (c a), ?_, ?_⟩
    · intro a n
      by_cases hw : 0 ≤ weight d a.val
      · by_cases hn : n = 0
        · subst n
          simp [coeffAt, hw, Polynomial.coeff_C, Polynomial.coeff_monomial]
        · have hne : 0 ≤ n → n.toNat ≠ 0 := by omega
          have hne' : 0 ≤ weight d a.val - n →
              (weight d a.val).toNat ≠ (weight d a.val - n).toNat := by omega
          change coeffAt (Polynomial.C (c a)) n =
            coeffAt (Polynomial.monomial (weight d a.val).toNat (c a)) (weight d a.val - n)
          trans 0
          · by_cases hp : 0 ≤ n
            · rw [coeffAt, if_pos hp, Polynomial.coeff_C, if_neg (hne hp)]
            · rw [coeffAt, if_neg hp]
          · by_cases hq : 0 ≤ weight d a.val - n
            · rw [coeffAt, if_pos hq, Polynomial.coeff_monomial, if_neg (hne' hq)]
            · rw [coeffAt, if_neg hq]
      · have hc := h a (lt_of_not_ge hw)
        simp [coeffAt, hc]
    · intro a
      simp

lemma chart_span (d : ι → ℤ) (m : ℕ) (x : K) :
    Ideal.span (chartSectionGenerators d m x) =
    Ideal.span (weightGenerators d m : Set (MvPolynomial ι K)) := by
  classical
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro f ⟨c, hc, rfl⟩
    have hc' := (chart_iff d m x (⇑c)).mp hc
    unfold Finsupp.sum
    apply Ideal.sum_mem
    intro a ha
    by_cases hw : 0 ≤ weight d a.val
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a.val, a.property, hw, rfl⟩)
    · simp [hc' a (lt_of_not_ge hw)]
  · apply Ideal.span_le.mpr
    rintro f ⟨a, ha, hw, rfl⟩
    let b : FiberExponent ι m := ⟨a, ha⟩
    apply Ideal.subset_span
    refine ⟨Finsupp.single b 1, (chart_iff d m x _).mpr ?_, ?_⟩
    · intro j hj
      have hne : j ≠ b := by
        intro hh
        subst j
        exact (not_lt_of_ge hw) hj
      simp [Finsupp.single_apply, hne]
    · simp [Finsupp.sum_single_index, b]

lemma fiber_witness (d : ι → ℤ) (m : ℕ) (p q : K) (hpq : p ≠ 0 ∨ q ≠ 0)
    (a : ι → ℕ) (ha : (∑ i, a i) = m) (hw : 0 ≤ weight d a) :
    ∃ k : K, k ≠ 0 ∧ MvPolynomial.C k * fiberMonomial a ∈ fiberSectionGenerators d m p q := by
  have hcast : ((weight d a).toNat : ℤ) = weight d a := Int.toNat_of_nonneg hw
  rcases hpq with hp | hq
  · refine ⟨p ^ (weight d a).toNat, pow_ne_zero _ hp, a, (weight d a).toNat, 0, ⟨ha, ?_⟩, ?_⟩
    · simpa using hcast
    · simp [sectionAt]
  · refine ⟨q ^ (weight d a).toNat, pow_ne_zero _ hq, a, 0, (weight d a).toNat, ⟨ha, ?_⟩, ?_⟩
    · simpa using hcast
    · simp [sectionAt]

lemma fiber_span (d : ι → ℤ) (m : ℕ) (p q : K) (hpq : p ≠ 0 ∨ q ≠ 0) :
    Ideal.span (fiberSectionGenerators d m p q) =
    Ideal.span (weightGenerators d m : Set (MvPolynomial ι K)) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro f ⟨a, s, t, ⟨ha, hw⟩, rfl⟩
    have hw' : 0 ≤ weight d a := by omega
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, ha, hw', rfl⟩)
  · apply Ideal.span_le.mpr
    rintro f ⟨a, ha, hw, rfl⟩
    obtain ⟨k, hk, hmem⟩ := fiber_witness d m p q hpq a ha hw
    have hh := Ideal.mul_mem_left (Ideal.span (fiberSectionGenerators d m p q))
      (MvPolynomial.C k⁻¹) (Ideal.subset_span hmem)
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hk, map_one, one_mul] at hh

lemma eval_mono (a : ι → ℕ) (z : ι → K) :
    MvPolynomial.eval z (fiberMonomial a) = ∏ i, z i ^ a i := by
  simp [fiberMonomial, MvPolynomial.eval_prod, MvPolynomial.eval_pow]

lemma base_iff (d : ι → ℤ) (m : ℕ) (hm : 0 < m) (p q : K)
    (hpq : p ≠ 0 ∨ q ≠ 0) (z : ι → K) :
    inBaseLocus d m p q z ↔ ∀ i, 0 ≤ d i → z i = 0 := by
  classical
  constructor
  · intro h i hi
    let a : ι → ℕ := fun j => if j = i then m else 0
    have ha : (∑ j, a j) = m := by simp [a]
    have hw : 0 ≤ weight d a := by
      unfold weight
      rw [Finset.sum_eq_single i]
      · simp [a, mul_nonneg hi]
      · intro j hj hne
        simp [a, hne]
      · simp
    obtain ⟨k, hk, hmem⟩ := fiber_witness d m p q hpq a ha hw
    have hh := h _ hmem
    rw [map_mul, MvPolynomial.eval_C, eval_mono, Finset.prod_eq_single i] at hh
    · simp [a, hk, hm.ne'] at hh
      exact hh
    · intro j hj hne
      simp [a, hne]
    · simp
  · intro h f hf
    rcases hf with ⟨a, s, t, ⟨ha, hw⟩, rfl⟩
    have hn : 0 ≤ weight d a := by omega
    have hex : ∃ i, 0 < a i ∧ 0 ≤ d i := by
      by_contra! H
      have H' : ∀ i, a i ≠ 0 → d i < 0 := fun i hi => H i (Nat.pos_of_ne_zero hi)
      have hap : ∃ i, a i ≠ 0 := by
        by_contra! hh
        simp [hh] at ha
        omega
      obtain ⟨i, hi⟩ := hap
      have hh : weight d a < 0 := by
        unfold weight
        calc
          (∑ j, d j * (a j : ℤ)) < ∑ _j : ι, (0 : ℤ) := by
            apply Finset.sum_lt_sum
            · intro j hj
              by_cases hz : a j = 0
              · simp [hz]
              · exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (H' j hz)) (by positivity)
            · exact ⟨i, Finset.mem_univ _, mul_neg_of_neg_of_pos (H' i hi) (by exact_mod_cast Nat.pos_of_ne_zero hi)⟩
          _ = 0 := by simp
      omega
    obtain ⟨i, hi, hdi⟩ := hex
    simp only [sectionAt, map_mul, MvPolynomial.eval_C, eval_mono]
    have hh : (∏ j, z j ^ a j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h i hdi, hi.ne'])
    rw [hh, mul_zero]

end OMA.P_mo_393769

open OMA.P_mo_393769

theorem OMA.solution : type_of% @OMA.S_mo_393769.main := by
  intro ι K _ _
  refine ⟨chart_iff, chart_span, fiber_span, base_iff, ?_⟩
  intro p q hpq z
  rw [base_iff _ _ (by decide) _ _ hpq]
  constructor
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide), h 3 (by decide)⟩
  · rintro ⟨h0, h1, h3⟩ i hi
    fin_cases i <;> simp_all [exampleDegree]
