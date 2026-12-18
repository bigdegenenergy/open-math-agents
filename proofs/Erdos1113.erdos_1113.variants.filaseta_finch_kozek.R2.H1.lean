import OMAReductions.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R2
import Mathlib

-- Credit: @bigdegenenergy.

private def selfridgePrimes : Finset ℕ := {3, 5, 7, 13, 19, 37, 73}

private theorem primeDivisors :
    ∀ p ∈ selfridgePrimes, p.Prime ∧ p ∣ 70050435 := by decide

private theorem residueCover :
    ∀ r : Fin 36, ∃ p ∈ selfridgePrimes, p ∣ 78557 * 2 ^ (r : ℕ) + 1 := by decide

private theorem powerPeriod (n : ℕ) :
    2 ^ n ≡ 2 ^ (n % 36) [MOD 70050435] := by
  have h : 2 ^ 36 ≡ 1 [MOD 70050435] := by decide
  have hq := h.pow (n / 36)
  rw [← pow_mul, one_pow] at hq
  calc
    2 ^ n = 2 ^ (n % 36) * 2 ^ (36 * (n / 36)) := by
      rw [← pow_add, Nat.mod_add_div]
    _ ≡ 2 ^ (n % 36) * 1 [MOD 70050435] := (Nat.ModEq.refl _).mul hq
    _ = 2 ^ (n % 36) := mul_one _

theorem OMA.solution : OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R2.H1 := by
  intro k hk
  change (∀ p ∈ selfridgePrimes, p.Prime) ∧
    (∀ n : ℕ, ∃ p ∈ selfridgePrimes, p ∣ k * 2 ^ n + 1)
  refine ⟨fun p hp => (primeDivisors p hp).1, ?_⟩
  intro n
  obtain ⟨p, hp, hd⟩ := residueCover ⟨n % 36, Nat.mod_lt _ (by decide)⟩
  have he : k * 2 ^ n + 1 ≡ 78557 * 2 ^ (n % 36) + 1 [MOD 70050435] :=
    (hk.mul (powerPeriod n)).add (Nat.ModEq.refl 1)
  exact ⟨p, hp, (he.dvd_iff (primeDivisors p hp).2).mpr hd⟩
