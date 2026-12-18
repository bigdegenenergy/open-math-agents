import OMAReductions.R_Erdos931_erdos_931_variants_additional_condition_R3
import Mathlib

/- The separated-prime reduction is credited to @bigdegenenergy. -/

open scoped BigOperators

private theorem doubling_in_later_block {k₁ k₂ n₁ n₂ p : ℕ}
    (hlarge : 2 * k₁ + k₂ < n₁) (hdisjoint : n₁ + k₁ ≤ n₂)
    (hupper : n₂ ≤ 2 * (n₁ + k₁))
    (heq : (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
      (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors)
    (hp : p.Prime) (hlo : n₁ + 1 ≤ p) (hhi : p ≤ n₁ + k₁) :
    ∃ j ∈ Finset.Icc 1 k₂, n₂ + j = 2 * p := by
  have hi : p - n₁ ∈ Finset.Icc 1 k₁ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hd : p ∣ ∏ i ∈ Finset.Icc 1 k₁, (n₁ + i) := by
    have h := Finset.dvd_prod_of_mem (fun i : ℕ => n₁ + i) hi
    have hsum : n₁ + (p - n₁) = p := by omega
    rwa [hsum] at h
  have hnz : (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi'
    have := (Finset.mem_Icc.mp hi').1
    omega
  have hm := hp.mem_primeFactors hd hnz
  rw [heq] at hm
  obtain ⟨j, hj, hdiv⟩ :=
    ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun j : ℕ => n₂ + j)).mp
      (Nat.dvd_of_mem_primeFactors hm)
  have hj' := Finset.mem_Icc.mp hj
  obtain ⟨m, hm⟩ := hdiv
  have hm_lo : 2 ≤ m := by
    by_contra! h
    have hle := Nat.mul_le_mul_left p (show m ≤ 1 by omega)
    rw [Nat.mul_one] at hle
    omega
  have hm_hi : m ≤ 2 := by
    by_contra! h
    have hle := Nat.mul_le_mul_left p (show 3 ≤ m by omega)
    rw [← hm, mul_comm p 3] at hle
    omega
  have hm_two : m = 2 := by omega
  exact ⟨j, hj, by simpa [hm_two, mul_comm] using hm⟩

theorem OMA.solution : OMA.R_Erdos931_erdos_931_variants_additional_condition_R3.H1 := by
  intro k₁ k₂ n₁ n₂ _ _ hdisjoint hupper heq hpair
  by_contra! hlarge
  obtain ⟨p, q, hp, hq, hp_lo, hpq, hq_hi, hgap⟩ := hpair
  obtain ⟨j, hj, hdoublep⟩ :=
    doubling_in_later_block hlarge hdisjoint hupper heq hp hp_lo (by omega)
  obtain ⟨l, hl, hdoubleq⟩ :=
    doubling_in_later_block hlarge hdisjoint hupper heq hq (by omega) hq_hi
  have hj' := Finset.mem_Icc.mp hj
  have hl' := Finset.mem_Icc.mp hl
  omega
