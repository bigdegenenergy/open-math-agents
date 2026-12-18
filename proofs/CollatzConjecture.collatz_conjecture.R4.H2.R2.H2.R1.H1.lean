import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1
import Mathlib

/-! Halving closure on dyadic shells for `CollatzConjecture.collatz_conjecture.R4.H2.R2.H2.R1.H1`.

Let `a j` and `o j` count `S` and its odd elements in `[2 ^ j, 2 ^ (j + 1))`. An even element
`2 * k` of shell `j + 1` gives `k` in shell `j` with `S k`, so `a (j + 1) ≤ o (j + 1) + a j`,
and `a 0 = o 0` (shell `0` is `{1}`). Hence `A ≤ O + A / 2` for the normalized sums `A`, `O`. -/

section CollatzProof

open Classical

namespace OMA.P_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1_H1

theorem shell_step (S : ℕ → Prop) [DecidablePred S] (hS : ∀ n : ℕ, 1 ≤ n → S (2 * n) → S n)
    (j : ℕ) :
    ((Finset.Ico (2 ^ (j + 1) : ℕ) (2 ^ (j + 1 + 1))).filter S).card ≤
      ((Finset.Ico (2 ^ (j + 1) : ℕ) (2 ^ (j + 1 + 1))).filter (fun m => Odd m ∧ S m)).card +
        ((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter S).card := by
  have hsp : (((Finset.Ico (2 ^ (j + 1) : ℕ) (2 ^ (j + 1 + 1))).filter S).filter
        (fun n => Odd n)).card +
      (((Finset.Ico (2 ^ (j + 1) : ℕ) (2 ^ (j + 1 + 1))).filter S).filter
        (fun n => ¬ Odd n)).card =
      ((Finset.Ico (2 ^ (j + 1) : ℕ) (2 ^ (j + 1 + 1))).filter S).card :=
    Finset.card_filter_add_card_filter_not _
  have hodd : (((Finset.Ico (2 ^ (j + 1) : ℕ) (2 ^ (j + 1 + 1))).filter S).filter
        (fun n => Odd n)).card ≤
      ((Finset.Ico (2 ^ (j + 1) : ℕ) (2 ^ (j + 1 + 1))).filter (fun m => Odd m ∧ S m)).card := by
    apply Finset.card_le_card
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1.1, hn.2, hn.1.2⟩
  have heven : (((Finset.Ico (2 ^ (j + 1) : ℕ) (2 ^ (j + 1 + 1))).filter S).filter
        (fun n => ¬ Odd n)).card ≤ ((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter S).card := by
    calc (((Finset.Ico (2 ^ (j + 1) : ℕ) (2 ^ (j + 1 + 1))).filter S).filter
          (fun n => ¬ Odd n)).card
        ≤ (((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter S).image
            (fun k : ℕ => (2 * k : ℕ))).card := by
          apply Finset.card_le_card
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image] at hn ⊢
          obtain ⟨⟨⟨h1, h2⟩, hSn⟩, hne⟩ := hn
          obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := by
            rw [Nat.not_odd_iff_even] at hne
            obtain ⟨k, hk⟩ := hne
            exact ⟨k, by omega⟩
          have e1 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
          have e2 : 2 ^ (j + 1 + 1) = 2 * (2 * 2 ^ j) := by ring
          have hj := @Nat.one_le_two_pow j
          rw [e1, e2] at *
          exact ⟨k, ⟨⟨by omega, by omega⟩, hS k (by omega) hSn⟩, rfl⟩
      _ ≤ ((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter S).card := Finset.card_image_le
  omega

theorem arith (a o b j : ℕ) (h : a ≤ o + b) :
    (a : ℚ) / 2 ^ (j + 1) ≤ (o : ℚ) / 2 ^ (j + 1) + 1 / 2 * ((b : ℚ) / 2 ^ j) := by
  have hq : (a : ℚ) ≤ o + b := by exact_mod_cast h
  rw [pow_succ]
  have e : (o : ℚ) / (2 ^ j * 2) + 1 / 2 * ((b : ℚ) / 2 ^ j) = ((o : ℚ) + b) / (2 ^ j * 2) := by
    ring
  rw [e]
  exact div_le_div_of_nonneg_right hq (by positivity)

theorem clean (S : ℕ → Prop) [DecidablePred S] (hS : ∀ n : ℕ, 1 ≤ n → S (2 * n) → S n)
    (K : ℕ) :
    ∑ j ∈ Finset.range K,
      (((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter S).card : ℚ) / (2 ^ j : ℚ) ≤
    (2 : ℚ) * ∑ j ∈ Finset.range K,
      (((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter (fun m => Odd m ∧ S m)).card : ℚ) /
        (2 ^ j : ℚ) := by
  cases K with
  | zero => simp
  | succ n =>
    have h0 : ((Finset.Ico (2 ^ 0 : ℕ) (2 ^ (0 + 1))).filter S).card =
        ((Finset.Ico (2 ^ 0 : ℕ) (2 ^ (0 + 1))).filter (fun m => Odd m ∧ S m)).card := by
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro m hm
      simp only [Finset.mem_Ico, pow_zero, zero_add, pow_one] at hm
      have hm1 : m = 1 := by omega
      subst hm1
      simp
    have hA : ∑ j ∈ Finset.range (n + 1),
        (((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter S).card : ℚ) / (2 ^ j : ℚ) =
        ∑ j ∈ Finset.range n,
          (((Finset.Ico (2 ^ (j + 1) : ℕ) (2 ^ (j + 1 + 1))).filter S).card : ℚ) /
            (2 ^ (j + 1) : ℚ) +
        (((Finset.Ico (2 ^ 0 : ℕ) (2 ^ (0 + 1))).filter S).card : ℚ) / (2 ^ 0 : ℚ) :=
      Finset.sum_range_succ' _ n
    have hO : ∑ j ∈ Finset.range (n + 1),
        (((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter (fun m => Odd m ∧ S m)).card : ℚ) /
          (2 ^ j : ℚ) =
        ∑ j ∈ Finset.range n,
          (((Finset.Ico (2 ^ (j + 1) : ℕ) (2 ^ (j + 1 + 1))).filter
            (fun m => Odd m ∧ S m)).card : ℚ) / (2 ^ (j + 1) : ℚ) +
        (((Finset.Ico (2 ^ 0 : ℕ) (2 ^ (0 + 1))).filter (fun m => Odd m ∧ S m)).card : ℚ) /
          (2 ^ 0 : ℚ) :=
      Finset.sum_range_succ' _ n
    have hle : ∑ j ∈ Finset.range n,
          (((Finset.Ico (2 ^ (j + 1) : ℕ) (2 ^ (j + 1 + 1))).filter S).card : ℚ) /
            (2 ^ (j + 1) : ℚ) ≤
        ∑ j ∈ Finset.range n,
          ((((Finset.Ico (2 ^ (j + 1) : ℕ) (2 ^ (j + 1 + 1))).filter
            (fun m => Odd m ∧ S m)).card : ℚ) / (2 ^ (j + 1) : ℚ) +
          1 / 2 * ((((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter S).card : ℚ) /
            (2 ^ j : ℚ))) :=
      Finset.sum_le_sum (fun j _ => arith _ _ _ j (shell_step S hS j))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    have hmono : ∑ j ∈ Finset.range n,
        (((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter S).card : ℚ) / (2 ^ j : ℚ) ≤
        ∑ j ∈ Finset.range (n + 1),
        (((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter S).card : ℚ) / (2 ^ j : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega)
        (fun _ _ _ => by positivity)
    have h0q : (((Finset.Ico (2 ^ 0 : ℕ) (2 ^ (0 + 1))).filter S).card : ℚ) / (2 ^ 0 : ℚ) =
        (((Finset.Ico (2 ^ 0 : ℕ) (2 ^ (0 + 1))).filter (fun m => Odd m ∧ S m)).card : ℚ) /
          (2 ^ 0 : ℚ) := by
      rw [h0]
    linarith

end OMA.P_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1_H1

open OMA.P_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1.H1 := by
  intro S K hS
  convert clean S hS K

end CollatzProof
