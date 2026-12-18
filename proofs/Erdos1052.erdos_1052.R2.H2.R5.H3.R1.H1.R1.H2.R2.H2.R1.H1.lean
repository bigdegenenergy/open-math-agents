import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R5.H3.R1.H1.R1.H2.R2.H2.R1.H1: every finite set P of positive numbers has
-- a subset Q with #P <= 2 #Q + 1 and (prod Q)^2 <= prod P (induction: put the least element of P in Q
-- and drop the least and the largest). For P a set of prime factors of n take d = prod Q: d | n,
-- d * d <= prod P <= n, and the prime factors of d are Q.

namespace OMA.Step_E1052_R2H2R5H3R1H1R1H2R2H2R1H1

theorem half_sub : ∀ k : ℕ, ∀ P : Finset ℕ, P.card ≤ k → (∀ x ∈ P, 0 < x) →
    ∃ Q ⊆ P, P.card ≤ 2 * Q.card + 1 ∧ (∏ x ∈ Q, x) ^ 2 ≤ ∏ x ∈ P, x := by
  intro k
  induction k with
  | zero =>
    intro P hP _
    have h0 : P = ∅ := Finset.card_eq_zero.mp (by omega)
    subst h0
    exact ⟨∅, by simp⟩
  | succ k ih =>
    intro P hP hpos
    by_cases h1 : P.card ≤ 1
    · refine ⟨∅, Finset.empty_subset _, by rw [Finset.card_empty]; omega, ?_⟩
      rw [Finset.prod_empty, one_pow]
      exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun x hx => (hpos x hx).ne')
    · have h1' : 1 < P.card := by omega
      have hne : P.Nonempty := Finset.card_pos.mp (by omega)
      have hab : P.min' hne < P.max' hne := Finset.min'_lt_max'_of_card (s := P) h1'
      have haP : P.min' hne ∈ P := Finset.min'_mem P hne
      have hbP : P.max' hne ∈ P := Finset.max'_mem P hne
      have haPb : P.min' hne ∈ P.erase (P.max' hne) := Finset.mem_erase.mpr ⟨hab.ne, haP⟩
      have hc' : ((P.erase (P.max' hne)).erase (P.min' hne)).card + 2 = P.card := by
        rw [Finset.card_erase_of_mem haPb, Finset.card_erase_of_mem hbP]
        omega
      obtain ⟨Q', hQ'sub, hQ'card, hQ'prod⟩ := ih ((P.erase (P.max' hne)).erase (P.min' hne))
        (by omega) (fun x hx => hpos x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
      have haQ' : P.min' hne ∉ Q' := fun h =>
        (Finset.notMem_erase (P.min' hne) (P.erase (P.max' hne))) (hQ'sub h)
      refine ⟨insert (P.min' hne) Q', Finset.insert_subset haP
        (hQ'sub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem haQ']
        omega
      · rw [Finset.prod_insert haQ', ← Finset.mul_prod_erase P (fun x => x) hbP,
          ← Finset.mul_prod_erase (P.erase (P.max' hne)) (fun x => x) haPb]
        calc (P.min' hne * ∏ x ∈ Q', x) ^ 2
            = P.min' hne * P.min' hne * (∏ x ∈ Q', x) ^ 2 := by ring
          _ ≤ P.min' hne * P.max' hne * ∏ x ∈ (P.erase (P.max' hne)).erase (P.min' hne), x :=
            Nat.mul_le_mul (Nat.mul_le_mul le_rfl hab.le) hQ'prod
          _ = P.max' hne * (P.min' hne * ∏ x ∈ (P.erase (P.max' hne)).erase (P.min' hne), x) := by
            ring

end OMA.Step_E1052_R2H2R5H3R1H1R1H2R2H2R1H1

open OMA.Step_E1052_R2H2R5H3R1H1R1H2R2H2R1H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2_H2_R1.H1 := by
  show ∀ n : ℕ, 0 < n → ∀ P : Finset ℕ, P ⊆ n.primeFactors →
    ∃ d : ℕ, d ∣ n ∧ d * d ≤ n ∧ P.card ≤ 2 * (P ∩ d.primeFactors).card + 1
  intro n hn P hP
  have hprime : ∀ x ∈ P, x.Prime := fun x hx => Nat.prime_of_mem_primeFactors (hP hx)
  obtain ⟨Q, hQP, hcard, hprod⟩ := half_sub P.card P le_rfl (fun x hx => (hprime x hx).pos)
  have hPdvd : ∏ x ∈ P, x ∣ n :=
    Finset.prod_primes_dvd n (fun x hx => (hprime x hx).prime)
      (fun x hx => Nat.dvd_of_mem_primeFactors (hP hx))
  refine ⟨∏ x ∈ Q, x, (Finset.prod_dvd_prod_of_subset Q P (fun x => x) hQP).trans hPdvd, ?_, ?_⟩
  · rw [← pow_two]
    exact hprod.trans (Nat.le_of_dvd hn hPdvd)
  · have hpf : (∏ x ∈ Q, x).primeFactors = Q := Nat.primeFactors_prod (fun x hx => hprime x (hQP hx))
    rw [hpf, Finset.inter_eq_right.mpr hQP]
    exact hcard
