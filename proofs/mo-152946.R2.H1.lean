import OMAReductions.R_mo_152946_R2

/-! Credit: @bigdegenenergy. -/

open OMA.S_mo_152946 (f)
open scoped BigOperators

/-- If the exponents of `m` are at most `E`, every new prime in `f m` is at most `E`. -/
private theorem prime_birth {m E p : ℕ} (hE : ∀ q, m.factorization q ≤ E)
    (hp : p ∈ (f m).primeFactors) : p ∈ m.primeFactors ∨ p ≤ E := by
  have pp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  rw [f] at hd
  obtain ⟨q, hq, hdq⟩ := (pp.prime.dvd_finsetProd_iff _).mp hd
  rcases pp.dvd_mul.mp hdq with hdq | hdq
  · have hpos := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
      (Nat.mem_primeFactors.mp hq).2.2 (Nat.dvd_of_mem_primeFactors hq)
    exact Or.inr ((Nat.le_of_dvd hpos hdq).trans (hE q))
  · have h := (Nat.prime_dvd_prime_iff_eq pp (Nat.prime_of_mem_primeFactors hq)).mp
      (pp.dvd_of_dvd_pow hdq)
    exact Or.inl (h.symm ▸ hq)

theorem OMA.solution : OMA.R_mo_152946_R2.H1 := by
  intro n hn
  obtain ⟨E, hE⟩ := hn
  let S := n.primeFactors ∪ Finset.range (E + 1)
  have hs (k : ℕ) : (f^[k] n).primeFactors ⊆ S := by
    induction k with
    | zero =>
      intro p hp
      exact Finset.mem_union.mpr (Or.inl hp)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro p hp
      rcases prime_birth (fun q => hE q k) hp with h | h
      · exact ih h
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
  refine ⟨∏ p ∈ S, max 1 p ^ E, ?_⟩
  intro k
  let m := f^[k] n
  by_cases hm : m = 0
  · change m ≤ _
    simp [hm]
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      Nat.prod_primeFactors_pow_factorization hm
    _ ≤ ∏ p ∈ m.primeFactors, max 1 p ^ E := Finset.prod_le_prod' fun p hp =>
      (pow_le_pow_right' (Nat.prime_of_mem_primeFactors hp).one_lt.le (hE p k)).trans
        (pow_le_pow_left' (le_max_right 1 p) E)
    _ ≤ ∏ p ∈ S, max 1 p ^ E := Finset.prod_le_prod_of_subset_of_one_le' (hs k)
      (fun p _ _ => one_le_pow₀ (le_max_left 1 p))
