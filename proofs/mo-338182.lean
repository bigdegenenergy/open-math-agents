import OMAStatements.S_mo_338182

open OMA.S_mo_338182

namespace OMA.P_mo_338182

lemma not_prime_of_perfect {n : ℕ} (h : Nat.Perfect n) : ¬ n.Prime := by
  intro hp
  have h1 := h.1
  rw [Nat.Prime.properDivisors hp, Finset.sum_singleton] at h1
  exact hp.one_lt.ne h1

lemma rad_ne {n : ℕ} (ho : Odd n) (h : Nat.Perfect n) : (∏ p ∈ n.primeFactors, p) ≠ n := by
  intro hr
  have hn0 : 0 < n := h.2
  have h2 : ∑ i ∈ n.divisors, i = 2 * n := (Nat.perfect_iff_sum_divisors_eq_two_mul hn0).1 h
  have hs : ArithmeticFunction.sigma 1 n = ∏ p ∈ n.primeFactors, (p + 1) := by
    conv_lhs => rw [← hr]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_prod_of_prime _
      (fun p hp => Nat.prime_of_mem_primeFactors hp)]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors (Nat.prime_of_mem_primeFactors hp)]
  rw [ArithmeticFunction.sigma_one_apply, h2] at hs
  have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [hs, ← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hpo : Odd p := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    exact (hpo.add_one).two_dvd
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra hc
    have h4 : 2 ^ 2 ∣ 2 * n := (pow_dvd_pow 2 (not_le.1 hc)).trans hdvd
    have h2n : 2 ∣ n := by omega
    exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 h2n)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    rw [h0, Finset.prod_empty] at hr
    have hh := h.1
    rw [← hr] at hh
    simp at hh
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
    have hpm : p ∈ n.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
    rw [hp, Finset.prod_singleton] at hr
    apply not_prime_of_perfect h
    rw [← hr]
    exact Nat.prime_of_mem_primeFactors hpm

end OMA.P_mo_338182

theorem OMA.solution : type_of% @OMA.S_mo_338182.main := by
  intro n ho h
  have hn0 : n ≠ 0 := h.2.ne'
  have hn1 : n ≠ 1 := by
    rintro rfl
    have hh := h.1
    simp at hh
  have hnp : ¬ n.Prime := OMA.P_mo_338182.not_prime_of_perfect h
  have hsum : ∑ i ∈ n.properDivisors, i = n := h.1
  have key : ∀ b, b ∣ n → b < n → sumBelow n b + b ≤ n := by
    intro b hb hbn
    have hnot : b ∉ n.divisors.filter (· < b) := by simp
    calc sumBelow n b + b = ∑ d ∈ insert b (n.divisors.filter (· < b)), d := by
          rw [sumBelow, Finset.sum_insert hnot, add_comm]
      _ ≤ ∑ d ∈ n.properDivisors, d := by
          apply Finset.sum_le_sum_of_subset
          intro d hd
          rw [Finset.mem_insert, Finset.mem_filter, Nat.mem_divisors] at hd
          rw [Nat.mem_properDivisors]
          rcases hd with rfl | ⟨⟨hd1, _⟩, hd2⟩
          · exact ⟨hb, hbn⟩
          · exact ⟨hd1, by omega⟩
      _ = n := hsum
  have hPmem : greatestPrimeFactor n ∈ n.primeFactors := by
    have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (by omega)
    obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_sup _ hne id
    rw [greatestPrimeFactor, hqe]
    exact hq
  have hPprime := Nat.prime_of_mem_primeFactors hPmem
  have hPdvd := Nat.dvd_of_mem_primeFactors hPmem
  have hPlt : greatestPrimeFactor n < n := by
    refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) hPdvd) ?_
    intro e
    rw [e] at hPprime
    exact hnp hPprime
  have hRdvd : squarefreeRadical n ∣ n := Nat.prod_primeFactors_dvd n
  have hRlt : squarefreeRadical n < n :=
    lt_of_le_of_ne (Nat.le_of_dvd (by omega) hRdvd) (OMA.P_mo_338182.rad_ne ho h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hnot : 1 ∉ n.primeFactors.filter (· < greatestPrimeFactor n) := by
      simp [Nat.not_prime_one]
    rw [sumBelow, show 1 + ∑ p ∈ n.primeFactors.filter (· < greatestPrimeFactor n), p
      = ∑ p ∈ insert 1 (n.primeFactors.filter (· < greatestPrimeFactor n)), p by
      rw [Finset.sum_insert hnot]]
    apply Finset.sum_le_sum_of_subset
    intro d hd
    rw [Finset.mem_insert, Finset.mem_filter] at hd
    rw [Finset.mem_filter, Nat.mem_divisors]
    rcases hd with rfl | ⟨hd1, hd2⟩
    · exact ⟨⟨one_dvd _, hn0⟩, hPprime.one_lt⟩
    · exact ⟨⟨Nat.dvd_of_mem_primeFactors hd1, hn0⟩, hd2⟩
  · have := key _ hPdvd hPlt
    omega
  · rw [sumBelow]
    apply Finset.sum_le_sum_of_subset
    intro d hd
    rw [Nat.mem_properDivisors] at hd
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hd.1.trans hRdvd, hn0⟩, hd.2⟩
  · have := key _ hRdvd hRlt
    omega
