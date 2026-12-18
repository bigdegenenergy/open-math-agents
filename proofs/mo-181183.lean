import OMAStatements.S_mo_181183

open OMA.S_mo_181183
open scoped BigOperators

namespace OMA.P_mo_181183

private lemma hodgeFil_rank (p q k : ℤ) :
    Module.finrank ℂ (hodgeFil p q k) =
      if k ≤ p then 2 else if k ≤ q then 1 else 0 := by
  have hv : ((1 : ℂ), Complex.I) ≠ (0 : ℂ × ℂ) := by
    intro h
    exact one_ne_zero (congrArg Prod.fst h)
  by_cases hkp : k ≤ p
  · have h : hodgeFil p q k = ⊤ := by simp [hodgeFil, hkp]
    rw [h, if_pos hkp, finrank_top, Module.finrank_prod]
    simp
  · by_cases hkq : k ≤ q
    · have h : hodgeFil p q k = ℂ ∙ ((1 : ℂ), Complex.I) := by simp [hodgeFil, hkp, hkq]
      rw [h, if_neg hkp, if_pos hkq, finrank_span_singleton hv]
    · have h : hodgeFil p q k = ⊥ := by simp [hodgeFil, hkp, hkq]
      rw [h, if_neg hkp, if_neg hkq, finrank_bot]

private lemma bettiInclusion_apply (x : ℝ × ℝ) :
    bettiInclusion x = ((x.1 : ℂ), (x.2 : ℂ)) := rfl

private lemma real_vector_on_hodge_line {x : ℝ × ℝ}
    (hx : bettiInclusion x ∈ ℂ ∙ ((1 : ℂ), Complex.I)) : x = 0 := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
  rw [bettiInclusion_apply] at ha
  have hfirst : a = (x.1 : ℂ) := by
    simpa [smul_eq_mul] using congrArg Prod.fst ha
  have hsecond : (x.1 : ℂ) * Complex.I = (x.2 : ℂ) := by
    simpa [smul_eq_mul, hfirst] using congrArg Prod.snd ha
  have hx₁ : x.1 = 0 := by simpa [Complex.mul_im] using congrArg Complex.im hsecond
  have hx₂ : 0 = x.2 := by simpa [Complex.mul_re] using congrArg Complex.re hsecond
  exact Prod.ext hx₁ hx₂.symm

private lemma gammaFil_eq (p q k : ℤ) :
    gammaFil p q k = if k ≤ p then ⊤ else ⊥ := by
  by_cases hk : k ≤ p
  · simp [gammaFil, hodgeFil, hk]
  · rw [if_neg hk, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hmem : bettiInclusion x ∈ hodgeFil p q k := hx
    rw [hodgeFil, if_neg hk] at hmem
    split_ifs at hmem
    · exact real_vector_on_hodge_line hmem
    · rw [Submodule.mem_bot, bettiInclusion_apply] at hmem
      have hx₁ : x.1 = 0 := by simpa using congrArg (fun z : ℂ × ℂ => z.1.re) hmem
      have hx₂ : x.2 = 0 := by simpa using congrArg (fun z : ℂ × ℂ => z.2.re) hmem
      exact Prod.ext hx₁ hx₂

private lemma gammaFil_rank (p q k : ℤ) :
    Module.finrank ℝ (gammaFil p q k) = if k ≤ p then 2 else 0 := by
  by_cases hk : k ≤ p
  · have h : gammaFil p q k = ⊤ := by simp [gammaFil_eq, hk]
    rw [h, if_pos hk, finrank_top, Module.finrank_prod]
    simp
  · have h : gammaFil p q k = ⊥ := by simp [gammaFil_eq, hk]
    rw [h, if_neg hk, finrank_bot]

private lemma frobeniusLine_rank (b : Bool) : Module.finrank ℝ (frobeniusLine b) = 1 := by
  unfold frobeniusLine
  apply finrank_span_singleton
  cases b <;> simp

private lemma signedGammaFil_rank (p q k : ℤ) (b : Bool) :
    Module.finrank ℝ ↥(gammaFil p q k ⊓ frobeniusLine b) = if k ≤ p then 1 else 0 := by
  by_cases hk : k ≤ p
  · have h : gammaFil p q k ⊓ frobeniusLine b = frobeniusLine b := by
      simp [gammaFil_eq, hk]
    rw [h, if_pos hk, frobeniusLine_rank]
  · have h : gammaFil p q k ⊓ frobeniusLine b = ⊥ := by simp [gammaFil_eq, hk]
    rw [h, if_neg hk, finrank_bot]

private lemma hodgeGrade_eq (p q k : ℤ) (hpq : p < q) :
    hodgeGrade p q k = (if k = p then 1 else 0) + (if k = q then 1 else 0) := by
  unfold hodgeGrade
  rw [hodgeFil_rank, hodgeFil_rank]
  split_ifs <;> norm_num <;> omega

private lemma gammaGrade_eq (p q k : ℤ) :
    gammaGrade p q k = if k = p then 2 else 0 := by
  unfold gammaGrade
  rw [gammaFil_rank, gammaFil_rank]
  split_ifs <;> norm_num <;> omega

private lemma signedGammaGrade_eq (p q k : ℤ) (b : Bool) :
    signedGammaGrade p q k b = if k = p then 1 else 0 := by
  unfold signedGammaGrade
  rw [signedGammaFil_rank, signedGammaFil_rank]
  split_ifs <;> norm_num <;> omega

private lemma filtrationTerm_at_left (p q : ℤ) (hpq : p < q) :
    filtrationTerm p q p = -p := by
  simp [filtrationTerm, hodgeGrade_eq p q p hpq, gammaGrade_eq, hpq.ne]

private lemma filtrationTerm_at_right (p q : ℤ) (hpq : p < q) :
    filtrationTerm p q q = q := by
  simp [filtrationTerm, hodgeGrade_eq p q q hpq, gammaGrade_eq, hpq.ne']

private lemma real_power (p q : ℤ) (hw : p + q = -1) :
    Complex.I ^ (q - p + 1) = (-1 : ℂ) ^ p := by
  rw [show q - p + 1 = 2 * (-p) by omega, zpow_mul]
  change (Complex.I ^ (2 : ℕ)) ^ (-p) = (-1 : ℂ) ^ p
  simp only [Complex.I_sq, neg_one_zpow_eq_ite, even_neg]

private lemma odd_gap (p q : ℤ) (hw : p + q = -1) : Odd (q - p) :=
  ⟨-p - 1, by omega⟩

private lemma deligneComplex_value (p q : ℤ) (hpq : p < q) (hw : p + q = -1) :
    deligneComplex p q = -1 := by
  simp only [deligneComplex, deligneComplexLine, max_eq_right hpq.le, min_eq_left hpq.le,
    max_eq_left hpq.le, min_eq_right hpq.le]
  rw [← zpow_add₀ Complex.I_ne_zero, ← two_mul, zpow_mul]
  change (Complex.I ^ (2 : ℕ)) ^ (q - p) = -1
  rw [Complex.I_sq, (odd_gap p q hw).neg_one_zpow]

private lemma fontainePerrinRiouReal_value (p q : ℤ) (hpq : p < q)
    (hw : p + q = -1) : fontainePerrinRiouReal p q = (-1 : ℂ) ^ p := by
  unfold fontainePerrinRiouReal
  rw [Finset.sum_insert (by simpa using hpq.ne), Finset.sum_singleton]
  simp [filtrationTerm_at_left p q hpq, filtrationTerm_at_right p q hpq,
    signedGammaGrade_eq, hpq.ne']
  convert real_power p q hw using 1
  congr 1
  omega

private lemma fontainePerrinRiouComplex_value (p q : ℤ) (hpq : p < q)
    (hw : p + q = -1) : fontainePerrinRiouComplex p q = -1 := by
  unfold fontainePerrinRiouComplex
  rw [Finset.sum_insert (by simpa using hpq.ne), Finset.sum_singleton,
    filtrationTerm_at_left p q hpq, filtrationTerm_at_right p q hpq,
    add_comm, ← sub_eq_add_neg]
  exact (odd_gap p q hw).neg_one_zpow

end OMA.P_mo_181183

open OMA.P_mo_181183 in
theorem OMA.solution : type_of% @OMA.S_mo_181183.main := by
  intro p q hp hq hw
  have hpq : p < q := by omega
  exact ⟨real_power p q hw, deligneComplex_value p q hpq hw,
    fontainePerrinRiouReal_value p q hpq hw, fontainePerrinRiouComplex_value p q hpq hw⟩
