import OMAStatements.S_mo_192274

open OMA.S_mo_192274

namespace OMA.P_mo_192274

def cost (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, p ^ n.factorization p

def weight (p e : ℕ) : ℕ := if e = 0 then 0 else p ^ e

lemma cost_eq (n : ℕ) : cost n = n.factorization.sum weight := by
  unfold cost Finsupp.sum
  apply Finset.sum_congr rfl
  intro p hp
  have h : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  simp [weight, h]

lemma cost_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    cost (Nat.lcm a b) ≤ cost a + cost b := by
  classical
  rw [cost_eq, cost_eq, cost_eq, Nat.factorization_lcm ha hb]
  rw [Finsupp.sum_of_support_subset a.factorization
    (s := a.factorization.support ∪ b.factorization.support) Finset.subset_union_left
    weight (by simp [weight]),
    Finsupp.sum_of_support_subset b.factorization
    (s := a.factorization.support ∪ b.factorization.support) Finset.subset_union_right
    weight (by simp [weight])]
  unfold Finsupp.sum
  rw [Finsupp.support_sup, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  change weight p (max (a.factorization p) (b.factorization p)) ≤ _
  rcases le_total (a.factorization p) (b.factorization p) with h | h
  · rw [max_eq_right h]
    omega
  · rw [max_eq_left h]
    omega

lemma sum_le_prod_of_two {s : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ x ∈ s, 2 ≤ f x) : s.sum f ≤ s.prod f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h₁ := h a (Finset.mem_insert_self a s)
    have h₂ : ∀ x ∈ s, 2 ≤ f x := fun x hx => h x (Finset.mem_insert_of_mem hx)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    by_cases hs : s = ∅
    · simp [hs]
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      have hp : 2 ≤ s.prod f := (h₂ x hx).trans
        (Finset.single_le_prod' (fun i hi => by have := h₂ i hi; omega) hx)
      exact (Nat.add_le_add_left (ih h₂) _).trans (Nat.add_le_mul h₁ hp)

lemma factor_two {n p : ℕ} (hp : p ∈ n.primeFactors) :
    2 ≤ p ^ n.factorization p := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have he : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  exact hprime.two_le.trans (le_self_pow₀ (by have := hprime.two_le; omega : 1 ≤ p) he)

lemma cost_le (n : ℕ) (hn : n ≠ 0) : cost n ≤ n := by
  unfold cost
  calc
    _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      sum_le_prod_of_two (fun _ hp => factor_two hp)
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

lemma cost_multiset (m : Multiset ℕ) (hm : ∀ a ∈ m, 2 ≤ a) :
    cost m.lcm ≤ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp [cost]
  | cons a s ih =>
    have ha := hm a (by simp)
    have hs : ∀ x ∈ s, 2 ≤ x := fun x hx => hm x (by simp [hx])
    have hz : s.lcm ≠ 0 := (Multiset.lcm_ne_zero_iff s).mpr (by
      intro h
      have := hs 0 h
      omega)
    rw [Multiset.lcm_cons, lcm_eq_nat_lcm, Multiset.sum_cons]
    exact (cost_lcm (by omega) hz).trans (Nat.add_le_add (cost_le a (by omega)) (ih hs))

end OMA.P_mo_192274

open OMA.P_mo_192274

theorem OMA.solution : type_of% @OMA.S_mo_192274.main := by
  intro n k
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨orderOf_pos σ, ?_⟩
    rw [← σ.lcm_cycleType]
    exact (cost_multiset σ.cycleType
      (fun _ h => Equiv.Perm.two_le_of_mem_cycleType h)).trans (by simpa using σ.sum_cycleType_le)
  · rintro ⟨hk, hsum⟩
    let f : ℕ → ℕ := fun p => p ^ k.factorization p
    let m := k.primeFactors.val.map f
    have hm : m.sum ≤ Fintype.card (Fin n) := by simpa [m, f] using hsum
    have htwo : ∀ a ∈ m, 2 ≤ a := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
      exact factor_two hp
    obtain ⟨σ, hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n)).mpr ⟨hm, htwo⟩
    refine ⟨σ, ?_⟩
    rw [← σ.lcm_cycleType, hσ]
    change k.primeFactors.lcm f = k
    rw [Finset.lcm_eq_prod]
    · exact (Nat.prod_primeFactors_pow_factorization hk.ne').symm
    · intro p hp q hq hn
      exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq) hn
