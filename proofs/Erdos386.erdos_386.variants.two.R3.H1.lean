import OMAReductions.R_Erdos386_erdos_386_variants_two_R3
import Mathlib

-- Credit: @bigdegenenergy

open scoped BigOperators

private lemma squarefree_index_prod (s : Finset ℕ) :
    Squarefree (∏ i ∈ s, Nat.nth Nat.Prime i) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ j _ hij
    apply Nat.coprime_iff_isRelPrime.mp
    apply (Nat.prime_nth_prime i).coprime_iff_not_dvd.mpr
    intro hd
    have he := (Nat.prime_dvd_prime_iff_eq (Nat.prime_nth_prime i)
      (Nat.prime_nth_prime j)).mp hd
    exact hij ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective he)
  · intro i _
    exact (Nat.prime_nth_prime i).prime.squarefree

private lemma four_dvd_choose_two {n : ℕ} (h : n % 8 = 0 ∨ n % 8 = 1) :
    4 ∣ n.choose 2 := by
  have h8 : 8 ∣ n * (n - 1) := by
    rcases h with h | h
    · exact dvd_mul_of_dvd_left (show 8 ∣ n by omega) _
    · exact dvd_mul_of_dvd_right (show 8 ∣ n - 1 by omega) _
  rw [Nat.choose_two_right]
  exact (Nat.dvd_div_iff_mul_dvd ((show 2 ∣ 8 by decide).trans h8)).2 h8

theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_two_R3.H1 := by
  intro n p q h he
  have hs := squarefree_index_prod (Finset.Ico p q)
  rw [← he] at hs
  exact (Nat.squarefree_iff_prime_squarefree.mp hs) 2 Nat.prime_two (four_dvd_choose_two h)
