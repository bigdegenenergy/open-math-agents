import OMAStatements.S_mo_366918

open OMA.S_mo_366918
open scoped BigOperators

namespace OMA.P_mo_366918

lemma cutAndJoin_monomial {d : ℕ} (k : ℕ) (e : Exponents d) (c : ℚ) :
    cutAndJoin k (MvPolynomial.monomial e c) =
      shiftedWeight k (fun j => e (Sum.inl j)) • MvPolynomial.monomial e c := by
  unfold cutAndJoin
  change Finsupp.lsum ℚ
    (fun v : Exponents d => shiftedWeight k (fun j => v (Sum.inl j)) •
      (MvPolynomial.monomial v : ℚ →ₗ[ℚ] Poly d)) (Finsupp.single e c) = _
  rw [Finsupp.lsum_single]
  rfl

lemma cutAndJoin_pairAlternant {d : ℕ} (k : ℕ) (e : Fin d → ℕ) :
    cutAndJoin k (pairAlternant e) = shiftedWeight k e • pairAlternant e := by
  simp only [pairAlternant, map_sum, Finset.smul_sum, cutAndJoin_monomial]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  have h : shiftedWeight k (fun j => pairExponent e σ τ (Sum.inl j)) =
      shiftedWeight k e := by
    change shiftedWeight k (e ∘ σ) = shiftedWeight k e
    unfold shiftedWeight
    exact congrArg (fun x : ℚ => (x - ∑ j : Fin d, (-(j.val : ℚ) - 1 / 2) ^ k) /
      k.factorial) (Equiv.sum_comp σ (fun j => ((e j : ℚ) - d + 1 / 2) ^ k))
  rw [h]

lemma staircaseDenominator_ne_zero (d : ℕ) : staircaseDenominator d ≠ 0 := by
  classical
  let e : Fin d → ℕ := fun j => (Fin.rev j).val
  let b := pairExponent e 1 1
  have he : Function.Injective e := fun _ _ h => Fin.rev_injective (Fin.ext h)
  have hpair {σ τ : Equiv.Perm (Fin d)} (h : pairExponent e σ τ = b) :
      σ = 1 ∧ τ = 1 := by
    constructor
    · apply Equiv.ext
      intro j
      apply he
      exact congrArg (fun a : Exponents d => a (Sum.inl j)) h
    · apply Equiv.ext
      intro j
      apply he
      exact congrArg (fun a : Exponents d => a (Sum.inr j)) h
  have hc : MvPolynomial.coeff b (staircaseDenominator d) = 1 := by
    change MvPolynomial.coeff b (pairAlternant e) = 1
    simp only [pairAlternant, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
    · rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
      · simp [b]
      · intro τ _ hτ
        have h : pairExponent e 1 τ ≠ b := fun h => hτ (hpair h).2
        simp [h]
      · simp
    · intro σ _ hσ
      apply Finset.sum_eq_zero
      intro τ _
      have h : pairExponent e σ τ ≠ b := fun h => hσ (hpair h).1
      simp [h]
    · simp
  intro hz
  rw [hz, MvPolynomial.coeff_zero] at hc
  exact zero_ne_one hc

lemma coefficient_update {d m : ℕ} (lam : Nat.Partition d)
    (r a : Fin m → ℕ) (i : Fin m) :
    ((a i : ℚ) + 1) *
      (∏ j : Fin m, completedCycleValue (r j + 1) lam ^
        Function.update a i (a i + 1) j / ((Function.update a i (a i + 1) j).factorial : ℚ)) =
      (∏ j : Fin m, completedCycleValue (r j + 1) lam ^ a j / ((a j).factorial : ℚ)) *
        completedCycleValue (r i + 1) lam := by
  let f : Fin m → ℕ → ℚ := fun j n => completedCycleValue (r j + 1) lam ^ n / n.factorial
  let c := completedCycleValue (r i + 1) lam
  change ((a i : ℚ) + 1) * (∏ j, f j (Function.update a i (a i + 1) j)) =
    (∏ j, f j (a j)) * c
  have hu : (fun j => f j (Function.update a i (a i + 1) j)) =
      Function.update (fun j => f j (a j)) i (f i (a i + 1)) := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]
  have hf : ((a i : ℚ) + 1) * f i (a i + 1) = f i (a i) * c := by
    change ((a i : ℚ) + 1) * (c ^ (a i + 1) / ((a i + 1).factorial : ℚ)) =
      c ^ a i / ((a i).factorial : ℚ) * c
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have h₁ : ((a i).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero (a i))
    have h₂ : (a i : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  rw [hu, Finset.prod_update_of_mem (Finset.mem_univ i), ← mul_assoc, hf,
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)]
  ring

lemma numerator_derivative (d : ℕ) {m : ℕ} (r a : Fin m → ℕ) (i : Fin m) :
    ((a i : ℚ) + 1) • seriesNumerator d r (Function.update a i (a i + 1)) =
      cutAndJoin (r i + 1) (seriesNumerator d r a) := by
  simp only [seriesNumerator, Finset.smul_sum, map_sum, map_smul, cutAndJoin_pairAlternant,
    smul_smul]
  refine Finset.sum_congr rfl fun lam _ => ?_
  exact congrArg (fun c : ℚ => c • pairAlternant (partitionExponent lam))
    (coefficient_update lam r a i)

end OMA.P_mo_366918

theorem OMA.solution : type_of% @OMA.S_mo_366918.main := by
  intro d
  refine ⟨OMA.P_mo_366918.staircaseDenominator_ne_zero d, ?_⟩
  intro m r a i
  rw [← OMA.P_mo_366918.numerator_derivative d r a i]
  unfold divideStaircases
  rw [map_rat_smul, smul_div_assoc]
