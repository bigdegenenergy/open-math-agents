import OMAReductions.R_oeis_a099143_R1_H2_R1
import Mathlib

/-!
`k + 6` is square-free, so `kempner (k + 6)` is its largest prime factor `P`. If
`kempner k = P`, then `P ∣ k`: otherwise `k` is coprime to `P`, and `k ∣ P!` gives
`k ∣ (P - 1)!`, against minimality. So `P ∣ 6`. `P = 2` contradicts `k` odd. If `P = 3`,
every prime factor of the odd square-free number `k + 6` is `3`, so `k + 6 = 3`.
-/

open OMA.S_oeis_a099143 in
theorem OMA.solution : OMA.R_oeis_a099143_R1_H2_R1.H1 := by
  intro k hk ho _ hk6 _ hsq6 heq
  have h62 : 1 < k + 6 := by omega
  have hne : (k + 6).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr h62
  have hK := OMA.R_oeis_a099143_R1_H2_R1.kempner_of_squarefree h62 hsq6
  set P := (k + 6).primeFactors.max' hne with hPdef
  have hmem : P ∈ (k + 6).primeFactors := Finset.max'_mem _ hne
  have hP : P.Prime := (Nat.mem_primeFactors.mp hmem).1
  have hPk6 : P ∣ k + 6 := (Nat.mem_primeFactors.mp hmem).2.1
  have hPk : P ∣ k := by
    by_contra hnd
    have hcop : Nat.Coprime k P :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hP).2 hnd)
    exact OMA.R_oeis_a099143_R1.dvd_of_kempner_eq hk hP (heq.trans hK) hcop
  have hP6 : P ∣ 6 := by
    have h : P ∣ 6 + k := by rw [Nat.add_comm]; exact hPk6
    exact (Nat.dvd_add_iff_left hPk).mpr h
  have hle6 : P ≤ 6 := Nat.le_of_dvd (by norm_num) hP6
  have hko : k % 2 = 1 := Nat.odd_iff.mp ho
  have hP3 : P = 3 := by
    have h2 : 2 ≤ P := hP.two_le
    interval_cases P
    · omega
    · rfl
    · exact absurd hP (by decide)
    · norm_num at hP6
    · exact absurd hP (by decide)
  have hsub : (k + 6).primeFactors ⊆ {3} := by
    intro q hq
    have hqP : q.Prime := (Nat.mem_primeFactors.mp hq).1
    have hqd : q ∣ k + 6 := (Nat.mem_primeFactors.mp hq).2.1
    have hqle : q ≤ 3 := by
      have := Finset.le_max' (k + 6).primeFactors q hq
      rw [← hPdef] at this
      omega
    have hq2 : 2 ≤ q := hqP.two_le
    interval_cases q
    · omega
    · simp
  have hprod : ∏ p ∈ (k + 6).primeFactors, p = k + 6 :=
    Nat.prod_primeFactors_of_squarefree hsq6
  rcases Finset.subset_singleton_iff.mp hsub with h | h
  · rw [h] at hprod; simp at hprod
  · rw [h] at hprod
    simp at hprod
