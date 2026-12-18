import OMAReductions.R_Erdos288_erdos_288_variants_k_intervals_R3
import Mathlib

open scoped BigOperators

-- Credit: @bigdegenenergy.
theorem OMA.solution : OMA.R_Erdos288_erdos_288_variants_k_intervals_R3.H1 := by
  classical
  intro k hk
  let top : ℕ+ := ⟨k, hk⟩
  let f : ℕ+ → (Fin k → ℕ+ × ℕ+) := fun a _ => (a, a)
  apply ((Set.finite_Icc (a := (1 : ℕ+)) (b := top)).image f).subset
  intro I hI
  rcases hI with ⟨⟨a, ha⟩, n, hn⟩
  have hs : (k : ℚ) * (a : ℚ)⁻¹ = (n : ℚ) := by
    simpa [ha, Finset.sum_const, nsmul_eq_mul] using hn
  have ha0 : (0 : ℚ) < (a : ℚ) := by
    exact_mod_cast a.pos
  have hn1 : (1 : ℚ) ≤ (n : ℚ) := by
    exact_mod_cast (Nat.succ_le_of_lt n.pos)
  have hmul : (k : ℚ) = (n : ℚ) * (a : ℚ) := by
    rw [← div_eq_mul_inv] at hs
    exact (div_eq_iff (ne_of_gt ha0)).mp hs
  have hbound : (a : ℚ) ≤ (k : ℚ) := by
    rw [hmul]
    simpa using mul_le_mul_of_nonneg_right hn1 ha0.le
  have hak : (a : ℕ) ≤ k := by exact_mod_cast hbound
  exact ⟨a, ⟨Nat.succ_le_of_lt a.pos, hak⟩, funext fun j => (ha j).symm⟩
