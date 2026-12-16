import OMAStatements.S_oeis_a002123
import Mathlib

open OMA.S_oeis_a002123

private def aVal : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | n + 3 =>
    ((if Nat.Prime (n + 3) then n + 3 else 0 : ℕ) : ℤ) -
      ∑ q ∈ ((Finset.range (n + 3)).filter (fun q => Nat.Prime q ∧ 3 ≤ q)).attach,
        aVal (n + 3 - q.1)
termination_by n => n
decreasing_by
  have hq := (Finset.mem_filter.mp q.2).2.2
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a002123.main := by
  have ha0 : aVal 0 = 0 := by simp [aVal]
  have ha1 : aVal 1 = 0 := by simp [aVal]
  have ha2 : aVal 2 = 0 := by simp [aVal]
  have harec : ∀ n : ℕ, 2 < n →
      aVal n + (∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), aVal (n - q)) =
        ((if Nat.Prime n then n else 0 : ℕ) : ℤ) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [aVal]
    have hsum :
        (∑ q ∈ ((Finset.range (m + 3)).filter (fun q => Nat.Prime q ∧ 3 ≤ q)).attach,
          aVal (m + 3 - q.1)) =
        ∑ q ∈ (Finset.range (m + 3)).filter (fun q => Nat.Prime q ∧ 3 ≤ q), aVal (m + 3 - q) := by
      simpa using Finset.sum_attach
        ((Finset.range (m + 3)).filter (fun q => Nat.Prime q ∧ 3 ≤ q))
        (fun q => aVal (m + 3 - q))
    rw [hsum]
    ring
  refine ⟨aVal, ⟨ha0, ha1, ha2, harec⟩, ?_⟩
  intro b hb
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases hb with ⟨hb0, hb1, hb2, hbrec⟩
    match n with
    | 0 => rw [hb0, ha0]
    | 1 => rw [hb1, ha1]
    | 2 => rw [hb2, ha2]
    | m + 3 =>
      have h1 := hbrec (m + 3) (by omega)
      have h2 := harec (m + 3) (by omega)
      have hsum_eq :
          (∑ q ∈ (Finset.range (m + 3)).filter (fun q => Nat.Prime q ∧ 3 ≤ q),
            b (m + 3 - q)) =
          ∑ q ∈ (Finset.range (m + 3)).filter (fun q => Nat.Prime q ∧ 3 ≤ q),
            aVal (m + 3 - q) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2.2
        exact ih (m + 3 - q) (by omega)
      linarith
