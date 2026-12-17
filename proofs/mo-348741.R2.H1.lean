import OMAReductions.R_mo_348741_R2

-- Credit: @bigdegenenergy.

open OMA.S_mo_348741 (Good sumAB)
open scoped BigOperators

private lemma jacobi_abs_le_one (x : ℤ) : |jacobiSym x 3| ≤ 1 := by
  by_cases h : x.gcd 3 = 1
  · rcases jacobiSym.eq_one_or_neg_one (b := 3) h with h' | h' <;> rw [h'] <;> norm_num
  · rw [jacobiSym.eq_zero_iff.mpr ⟨by decide, h⟩]
    norm_num

theorem OMA.solution : OMA.R_mo_348741_R2.H1 := by
  classical
  intro N K
  let P : ℕ × ℕ → Prop := fun x =>
    x.2 < x.1 ∧ 0 < x.2 ∧ Good N (x.1 ^ 2 + x.1 * x.2 + x.2 ^ 2) ∧ x.1 - x.2 ≤ K
  let s := ((Finset.range (N + 1)).product (Finset.range (N + 1))).filter P
  have hs {x : ℕ × ℕ} (hx : x ∈ s) : P x := (Finset.mem_filter.mp hx).2
  have heq : (∑ x ∈ s, jacobiSym ((x.1 : ℤ) - x.2) 3) =
      sumAB N (fun a b => if a - b ≤ K then jacobiSym ((a : ℤ) - b) 3 else 0) := by
    unfold s sumAB
    rw [Finset.sum_filter]
    refine (Finset.sum_product (Finset.range (N + 1)) (Finset.range (N + 1))
      (fun x : ℕ × ℕ => if P x then jacobiSym ((x.1 : ℤ) - x.2) 3 else 0)).trans ?_
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    have hp : P (a, b) ↔ (b < a ∧ 0 < b ∧ Good N (a ^ 2 + a * b + b ^ 2)) ∧ a - b ≤ K := by
      simp only [P, and_assoc]
    by_cases hab : b < a ∧ 0 < b ∧ Good N (a ^ 2 + a * b + b ^ 2) <;>
      by_cases hgap : a - b ≤ K <;> simp [hp, hab, hgap]
  have hsum : |∑ x ∈ s, jacobiSym ((x.1 : ℤ) - x.2) 3| ≤ (s.card : ℤ) := by
    calc
      _ ≤ ∑ x ∈ s, |jacobiSym ((x.1 : ℤ) - x.2) 3| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ s, (1 : ℤ) := Finset.sum_le_sum fun x _ => jacobi_abs_le_one _
      _ = _ := by simp
  have hc : s.card ≤ K * Nat.sqrt N := by
    -- A pair is determined by its positive gap and its smaller coordinate.
    calc
      s.card ≤ ((Finset.range K).product (Finset.range (Nat.sqrt N))).card := by
        apply Finset.card_le_card_of_injOn (fun x : ℕ × ℕ => (x.1 - x.2 - 1, x.2))
        · intro x hx
          obtain ⟨hlt, _, hp, hgap⟩ := hs hx
          have hsq : x.1 ^ 2 ≤ N := by
            have hN := hp.2.2
            omega
          have hroot : x.1 ≤ Nat.sqrt N := Nat.le_sqrt'.2 hsq
          have hgap' : x.1 - x.2 - 1 < K := by omega
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hgap',
            Finset.mem_range.mpr (hlt.trans_le hroot)⟩
        · intro x hx y hy hxy
          have hltx := (hs hx).1
          have hlty := (hs hy).1
          have hfst := congrArg Prod.fst hxy
          have hsnd := congrArg Prod.snd hxy
          change x.1 - x.2 - 1 = y.1 - y.2 - 1 at hfst
          change x.2 = y.2 at hsnd
          exact Prod.ext (by omega) hsnd
      _ = K * Nat.sqrt N := by simp
  have hroot : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' N
  rw [← heq]
  calc
    _ ≤ (s.card : ℝ) := by exact_mod_cast hsum
    _ ≤ (K : ℝ) * (Nat.sqrt N : ℝ) := by exact_mod_cast hc
    _ ≤ (K : ℝ) * Real.sqrt (N : ℝ) := mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg K)
