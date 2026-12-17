import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1
import Mathlib

/-! Factor-ten transfer for `CollatzConjecture.collatz_conjecture.R4.H2.R1.H2.R1.H1`.

Write `T`, `O` and `R` for the harmonic weights of `S ∩ [1, X)`, of its odd elements, and of
its elements in `[1, 2X)` prime to `6`. Halving closure gives `T ≤ 2 * O`. An odd `m` prime to
`3` counts in `R`. An odd `m` with `3 ∣ m` has `m ≥ 3` and `S (3 * m + 1)`, hence
`v = (3 * m + 1) / 2` lies in `S`, `v < 2 * X`, `3 ∤ v`, and `1 / m ≤ (5 / 3) / v`; the map
`m ↦ v` is injective. Halving closure again bounds the weight `U` of `S` prime to `3` below
`2 * X` by `2 * R`. So `T ≤ 2 * (R + (5 / 3) * 2 * R) ≤ 10 * R`. -/

section CollatzProof

open Classical

namespace OMA.P_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1_H1


theorem halve (P : ℕ → Prop) [DecidablePred P] (hP : ∀ n : ℕ, 1 ≤ n → P (2 * n) → P n)
    (Y : ℕ) :
    ∑ n ∈ (Finset.Ico (1 : ℕ) Y).filter P, (1 : ℚ) / n ≤
      2 * ∑ n ∈ (Finset.Ico (1 : ℕ) Y).filter (fun n => Odd n ∧ P n), (1 : ℚ) / n := by
  have hsplit : ∑ n ∈ ((Finset.Ico (1 : ℕ) Y).filter P).filter (fun n => Odd n), (1 : ℚ) / n +
      ∑ n ∈ ((Finset.Ico (1 : ℕ) Y).filter P).filter (fun n => ¬ Odd n), (1 : ℚ) / n =
      ∑ n ∈ (Finset.Ico (1 : ℕ) Y).filter P, (1 : ℚ) / n :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hodd : ∑ n ∈ ((Finset.Ico (1 : ℕ) Y).filter P).filter (fun n => Odd n), (1 : ℚ) / n ≤
      ∑ n ∈ (Finset.Ico (1 : ℕ) Y).filter (fun n => Odd n ∧ P n), (1 : ℚ) / n := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1.1, hn.2, hn.1.2⟩
    · intro _ _ _
      positivity
  have heven : ∑ n ∈ ((Finset.Ico (1 : ℕ) Y).filter P).filter (fun n => ¬ Odd n), (1 : ℚ) / n ≤
      (1 / 2) * ∑ n ∈ (Finset.Ico (1 : ℕ) Y).filter P, (1 : ℚ) / n := by
    calc ∑ n ∈ ((Finset.Ico (1 : ℕ) Y).filter P).filter (fun n => ¬ Odd n), (1 : ℚ) / n
        ≤ ∑ n ∈ ((Finset.Ico (1 : ℕ) Y).filter P).image (fun k : ℕ => (2 * k : ℕ)), (1 : ℚ) / n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image] at hn ⊢
            obtain ⟨⟨⟨h1, h2⟩, hPn⟩, hne⟩ := hn
            obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := by
              rw [Nat.not_odd_iff_even] at hne
              obtain ⟨k, hk⟩ := hne
              exact ⟨k, by omega⟩
            exact ⟨k, ⟨⟨by omega, by omega⟩, hP k (by omega) hPn⟩, rfl⟩
          · intro _ _ _
            positivity
      _ = ∑ k ∈ (Finset.Ico (1 : ℕ) Y).filter P, (1 : ℚ) / ((2 * k : ℕ) : ℚ) := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact Nat.eq_of_mul_eq_mul_left (by norm_num) hab
      _ = (1 / 2) * ∑ n ∈ (Finset.Ico (1 : ℕ) Y).filter P, (1 : ℚ) / n := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          push_cast
          ring
  linarith

end OMA.P_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1_H1

open OMA.P_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1.H1 := by
  intro S X hX hS h3
  have hT : ∑ n ∈ (Finset.Ico (1 : ℕ) X).filter (fun n => S n), (1 : ℚ) / n ≤
      2 * ∑ n ∈ (Finset.Ico (1 : ℕ) X).filter (fun n => Odd n ∧ S n), (1 : ℚ) / n :=
    halve S hS X
  have hsplit : ∑ n ∈ ((Finset.Ico (1 : ℕ) X).filter (fun n => Odd n ∧ S n)).filter
        (fun n => 3 ∣ n), (1 : ℚ) / n +
      ∑ n ∈ ((Finset.Ico (1 : ℕ) X).filter (fun n => Odd n ∧ S n)).filter
        (fun n => ¬ 3 ∣ n), (1 : ℚ) / n =
      ∑ n ∈ (Finset.Ico (1 : ℕ) X).filter (fun n => Odd n ∧ S n), (1 : ℚ) / n :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hO1 : ∑ n ∈ ((Finset.Ico (1 : ℕ) X).filter (fun n => Odd n ∧ S n)).filter
        (fun n => ¬ 3 ∣ n), (1 : ℚ) / n ≤
      ∑ r ∈ (Finset.Ico (1 : ℕ) (2 * X)).filter (fun r => (r % 6 = 1 ∨ r % 6 = 5) ∧ S r),
        (1 : ℚ) / r := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
      obtain ⟨⟨⟨h1, h2⟩, hodd, hSn⟩, h3n⟩ := hn
      rw [Nat.odd_iff] at hodd
      exact ⟨⟨h1, by omega⟩, by omega, hSn⟩
    · intro _ _ _
      positivity
  have hO3 : ∑ n ∈ ((Finset.Ico (1 : ℕ) X).filter (fun n => Odd n ∧ S n)).filter
        (fun n => 3 ∣ n), (1 : ℚ) / n ≤
      (5 / 3) * ∑ v ∈ (Finset.Ico (1 : ℕ) (2 * X)).filter (fun v => S v ∧ ¬ 3 ∣ v),
        (1 : ℚ) / v := by
    calc ∑ n ∈ ((Finset.Ico (1 : ℕ) X).filter (fun n => Odd n ∧ S n)).filter
          (fun n => 3 ∣ n), (1 : ℚ) / n
        ≤ ∑ m ∈ ((Finset.Ico (1 : ℕ) X).filter (fun n => Odd n ∧ S n)).filter
          (fun n => 3 ∣ n), (5 / 3 : ℚ) * (1 / (((3 * m + 1) / 2 : ℕ) : ℚ)) := by
          apply Finset.sum_le_sum
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_Ico] at hm
          obtain ⟨⟨⟨h1, h2⟩, hodd, hSm⟩, h3m⟩ := hm
          rw [Nat.odd_iff] at hodd
          have hm3 : 3 ≤ m := by omega
          have hv : 2 * ((3 * m + 1) / 2) = 3 * m + 1 := by omega
          have hvq : (2 : ℚ) * (((3 * m + 1) / 2 : ℕ) : ℚ) = 3 * (m : ℚ) + 1 := by
            exact_mod_cast hv
          have hmq : (3 : ℚ) ≤ m := by exact_mod_cast hm3
          have hv0 : (0 : ℚ) < (((3 * m + 1) / 2 : ℕ) : ℚ) := by linarith
          have hm0 : (0 : ℚ) < m := by linarith
          rw [show (5 / 3 : ℚ) * (1 / (((3 * m + 1) / 2 : ℕ) : ℚ)) =
              5 / (3 * (((3 * m + 1) / 2 : ℕ) : ℚ)) by ring,
            div_le_div_iff₀ hm0 (by linarith)]
          linarith
      _ = (5 / 3) * ∑ v ∈ (((Finset.Ico (1 : ℕ) X).filter (fun n => Odd n ∧ S n)).filter
          (fun n => 3 ∣ n)).image (fun m : ℕ => ((3 * m + 1) / 2 : ℕ)), (1 : ℚ) / v := by
          rw [Finset.sum_image, Finset.mul_sum]
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha hb
          have ha2 := Nat.odd_iff.mp ha.1.2.1
          have hb2 := Nat.odd_iff.mp hb.1.2.1
          have hab' : (3 * a + 1) / 2 = (3 * b + 1) / 2 := hab
          omega
      _ ≤ (5 / 3) * ∑ v ∈ (Finset.Ico (1 : ℕ) (2 * X)).filter (fun v => S v ∧ ¬ 3 ∣ v),
          (1 : ℚ) / v := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro v hv
            rw [Finset.mem_image] at hv
            obtain ⟨m, hm, rfl⟩ := hv
            simp only [Finset.mem_filter, Finset.mem_Ico] at hm ⊢
            obtain ⟨⟨⟨h1, h2⟩, hodd, hSm⟩, h3m⟩ := hm
            have hodd' := Nat.odd_iff.mp hodd
            have hm3 : 3 ≤ m := by omega
            have hS3 : S (3 * m + 1) := h3 m hm3 hodd hSm
            have hS3' : S (2 * ((3 * m + 1) / 2)) := by
              rw [show 2 * ((3 * m + 1) / 2) = 3 * m + 1 by omega]
              exact hS3
            exact ⟨⟨by omega, by omega⟩, hS ((3 * m + 1) / 2) (by omega) hS3', by omega⟩
          · intro _ _ _
            positivity
  have hU : ∑ v ∈ (Finset.Ico (1 : ℕ) (2 * X)).filter (fun v => S v ∧ ¬ 3 ∣ v), (1 : ℚ) / v ≤
      2 * ∑ r ∈ (Finset.Ico (1 : ℕ) (2 * X)).filter (fun r => (r % 6 = 1 ∨ r % 6 = 5) ∧ S r),
        (1 : ℚ) / r := by
    have hcl : ∀ n : ℕ, 1 ≤ n → (S (2 * n) ∧ ¬ 3 ∣ 2 * n) → (S n ∧ ¬ 3 ∣ n) := by
      intro n hn h
      exact ⟨hS n hn h.1, fun hd => h.2 (Dvd.dvd.mul_left hd 2)⟩
    have hh := halve (fun v => S v ∧ ¬ 3 ∣ v) hcl (2 * X)
    have hsub : ∑ n ∈ (Finset.Ico (1 : ℕ) (2 * X)).filter (fun n => Odd n ∧ (S n ∧ ¬ 3 ∣ n)),
        (1 : ℚ) / n ≤
        ∑ r ∈ (Finset.Ico (1 : ℕ) (2 * X)).filter (fun r => (r % 6 = 1 ∨ r % 6 = 5) ∧ S r),
          (1 : ℚ) / r := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
        obtain ⟨⟨h1, h2⟩, hodd, hSn, h3n⟩ := hn
        rw [Nat.odd_iff] at hodd
        exact ⟨⟨h1, h2⟩, by omega, hSn⟩
      · intro _ _ _
        positivity
    linarith
  have hR : (0 : ℚ) ≤ ∑ r ∈ (Finset.Ico (1 : ℕ) (2 * X)).filter
      (fun r => (r % 6 = 1 ∨ r % 6 = 5) ∧ S r), (1 : ℚ) / r :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  linarith

end CollatzProof
