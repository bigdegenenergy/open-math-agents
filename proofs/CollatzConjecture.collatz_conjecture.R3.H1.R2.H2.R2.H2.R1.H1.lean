import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R2_H2_R1
import Mathlib

/-! Dyadic-shell density to natural density for
`CollatzConjecture.collatz_conjecture.R3.H1.R2.H2.R2.H2.R1.H1`.

Take `K` with `4 * d * #(P ∩ [2 ^ k, 2 ^ (k + 1))) < 2 ^ k` for `k ≥ K`. Induction on `i` gives
`4 * d * #(P ∩ [0, 2 ^ (K + i))) ≤ 4 * d * 2 ^ K + 2 ^ (K + i)`. For `X ≥ 4 * d * 2 ^ K + 2 ^ K`
and `m = Nat.log 2 X`, `2 ^ (m + 1) ≤ 2 * X`, so `4 * d * #S ≤ 4 * d * 2 ^ K + 2 * X < 4 * X`. -/

section CollatzProof

open Classical

namespace OMA.P_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R2_H2_R1_H1

theorem split (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) (h : a ≤ b) :
    ((Finset.range b).filter P).card =
      ((Finset.range a).filter P).card + ((Finset.Ico a b).filter P).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  exact (Finset.sum_range_add_sum_Ico _ h).symm

theorem grow (P : ℕ → Prop) [DecidablePred P] (d K : ℕ)
    (hA : ∀ k : ℕ, K ≤ k → 4 * (d * ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P).card) < 2 ^ k) :
    ∀ i : ℕ, 4 * (d * ((Finset.range (2 ^ (K + i))).filter P).card) ≤
      4 * (d * 2 ^ K) + 2 ^ (K + i) := by
  intro i
  induction i with
  | zero =>
    have hc : ((Finset.range (2 ^ (K + 0))).filter P).card ≤ 2 ^ K := by
      calc ((Finset.range (2 ^ (K + 0))).filter P).card ≤ (Finset.range (2 ^ (K + 0))).card :=
            Finset.card_filter_le _ _
        _ = 2 ^ K := by simp
    have := Nat.mul_le_mul_left d hc
    have h0 : 0 ≤ 2 ^ (K + 0) := Nat.zero_le _
    omega
  | succ i ih =>
    have hs := split P (2 ^ (K + i)) (2 ^ (K + i + 1))
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have ha := hA (K + i) (by omega)
    rw [show K + (i + 1) = K + i + 1 by omega, hs, Nat.mul_add, Nat.mul_add]
    have e : 2 ^ (K + i + 1) = 2 * 2 ^ (K + i) := by ring
    omega

end OMA.P_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R2_H2_R1_H1

open OMA.P_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R2_H2_R1.H1 := by
  intro P hP d hd
  obtain ⟨K, hK⟩ := hP (4 * d) (by omega)
  have hA : ∀ k : ℕ, K ≤ k →
      4 * (d * ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P).card) < 2 ^ k := by
    intro k hk
    have h := hK k hk ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P) (by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn
      exact ⟨hn.1.1, hn.1.2, hn.2⟩)
    rw [Nat.mul_assoc] at h
    exact h
  have hg := grow P d K hA
  refine ⟨4 * (d * 2 ^ K) + 2 ^ K, fun X hX S hS => ?_⟩
  have hK1 := @Nat.one_le_two_pow K
  have hXpos : 0 < X := by omega
  have hlow : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 hXpos.ne'
  have hup : X < 2 ^ (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by decide) X
  have hKm : K ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) (by omega)
  have hi := hg (Nat.log 2 X + 1 - K)
  rw [show K + (Nat.log 2 X + 1 - K) = Nat.log 2 X + 1 by omega] at hi
  have hsub : S ⊆ (Finset.range (2 ^ (Nat.log 2 X + 1))).filter P := by
    intro n hn
    obtain ⟨h1, h2⟩ := hS n hn
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h2⟩
  have hc := Nat.mul_le_mul_left d (Finset.card_le_card hsub)
  have e : 2 ^ (Nat.log 2 X + 1) = 2 * 2 ^ Nat.log 2 X := by ring
  omega

end CollatzProof
