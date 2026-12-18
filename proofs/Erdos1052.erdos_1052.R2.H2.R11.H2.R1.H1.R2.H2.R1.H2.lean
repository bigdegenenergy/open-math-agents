import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R11.H2.R1.H1.R2.H2.R1.H2: each r in T divides 1 + q for at most
-- one q in S. If r | 1 + q1 and r | 1 + q2 with q1 /= q2 then r^2 divides the left side, but r is
-- coprime to 2 * (2^a * c) (r > 2, r > c) and r^2 does not divide a product of distinct primes.
-- So a choice q -> r is injective.

namespace OMA.Step_E1052_R2H2R11H2R1H1R2H2R1H2

theorem sq_not_dvd_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {r : ℕ} (hr : r.Prime) :
    ¬ r ^ 2 ∣ ∏ q ∈ S, q := by
  intro h
  have h1 : r ∣ ∏ q ∈ S, q := (dvd_pow_self r two_ne_zero).trans h
  obtain ⟨q, hq, hrq⟩ := (Prime.dvd_finset_prod_iff hr.prime (fun q => q)).mp h1
  have hrq' : r = q := (Nat.prime_dvd_prime_iff_eq hr (hS q hq)).mp hrq
  have hrS : r ∈ S := by rw [hrq']; exact hq
  rw [← Finset.mul_prod_erase S (fun q => q) hrS, pow_two] at h
  have h2 : r ∣ ∏ q ∈ S.erase r, q := (mul_dvd_mul_iff_left hr.ne_zero).mp h
  obtain ⟨q', hq', hrq2⟩ := (Prime.dvd_finset_prod_iff hr.prime (fun q => q)).mp h2
  have h3 : r = q' := (Nat.prime_dvd_prime_iff_eq hr (hS q' (Finset.mem_of_mem_erase hq'))).mp hrq2
  exact (Finset.ne_of_mem_erase hq') h3.symm

end OMA.Step_E1052_R2H2R11H2R1H1R2H2R1H2

open OMA.Step_E1052_R2H2R11H2R1H1R2H2R1H2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R2_H2_R1.H2 := by
  show ∀ (c a L : ℕ) (S T : Finset ℕ), 0 < c → 0 < L →
    (∀ q ∈ S, q.Prime) → (∀ r ∈ T, r.Prime ∧ c < r ∧ 2 < r) →
    L*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q) →
    (S.filter (fun q => ∃ r ∈ T, r ∣ 1+q)).card ≤ T.card
  intro c a L S T hc _hL hS hT heq
  have hex : ∀ q ∈ S.filter (fun q => ∃ r ∈ T, r ∣ 1+q), ∃ r ∈ T, r ∣ 1+q :=
    fun q hq => (Finset.mem_filter.mp hq).2
  choose! g hgT hgd using hex
  apply Finset.card_le_card_of_injOn g (by intro q hq; exact hgT q hq)
  intro q1 hq1 q2 hq2 hg
  by_contra hne
  have hq1' : q1 ∈ S.filter (fun q => ∃ r ∈ T, r ∣ 1+q) := Finset.mem_coe.mp hq1
  have hq2' : q2 ∈ S.filter (fun q => ∃ r ∈ T, r ∣ 1+q) := Finset.mem_coe.mp hq2
  obtain ⟨hr, hcr, h2r⟩ := hT _ (hgT q1 hq1')
  have h1 : g q1 ∣ 1 + q1 := hgd q1 hq1'
  have h2 : g q1 ∣ 1 + q2 := by rw [hg]; exact hgd q2 hq2'
  have hS1 := (Finset.mem_filter.mp hq1').1
  have hS2 := (Finset.mem_filter.mp hq2').1
  have hpair : (1+q1)*(1+q2) ∣ ∏ q ∈ S, (1+q) := by
    have := Finset.prod_dvd_prod_of_subset {q1, q2} S (fun q => 1+q)
      (Finset.insert_subset_iff.mpr ⟨hS1, Finset.singleton_subset_iff.mpr hS2⟩)
    rwa [Finset.prod_pair hne] at this
  have hsq : (g q1)^2 ∣ 2*(2^a*c)*(∏ q ∈ S, q) := by
    rw [← heq, pow_two]
    exact dvd_mul_of_dvd_right ((mul_dvd_mul h1 h2).trans hpair) L
  have hcop : Nat.Coprime ((g q1)^2) (2*(2^a*c)) := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    refine ⟨?_, ?_, ?_⟩
    · exact (Nat.coprime_primes hr Nat.prime_two).mpr (by omega)
    · exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hr Nat.prime_two).mpr (by omega))
    · exact (Nat.Prime.coprime_iff_not_dvd hr).mpr (fun h => by have := Nat.le_of_dvd hc h; omega)
  exact sq_not_dvd_prod_primes hS hr (hcop.dvd_of_dvd_mul_left hsq)
