import OMAReductions.R_Erdos373_erdos_373_variants_suranyi_R3
import Mathlib

open scoped Nat

-- Credit: @bigdegenenergy.

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checkSmallFactor :
    ∀ (n : Fin 28) (a : Fin 26) (b : Fin 7),
      (1 < b.val ∧ b.val ≤ a.val ∧ a.val + 2 ≤ n.val ∧
        n.val ! = a.val ! * b.val !) → (n.val, a.val, b.val) = (10, 7, 6) := by
  decide

theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_suranyi_R3.H1 := by
  intro n a b _ha₁ ha hb hba hgap hb6 heq
  have halt : a < n := by
    apply (Nat.factorial_lt (n := a) (by omega)).mp
    rw [heq]
    have hm := Nat.mul_lt_mul_of_pos_left (Nat.one_lt_factorial.mpr hb) (Nat.factorial_pos a)
    simpa only [Nat.mul_one] using hm
  have hgap₂ : a + 2 ≤ n := by omega
  -- Cancel (n - 2)! to bound the product of the last two factors of n!.
  let k := n - 2
  have hk : k + 2 = n := by dsimp [k]; omega
  have hak : a ≤ k := by dsimp [k]; omega
  have hprod : (k + 2) * (k + 1) ≤ 720 := by
    apply le_of_mul_le_mul_of_pos_right _ (Nat.factorial_pos k)
    calc
      (k + 2) * (k + 1) * k ! = (k + 2)! := by
        rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k, Nat.mul_assoc]
      _ = a ! * b ! := hk ▸ heq
      _ ≤ k ! * (6 : ℕ)! := Nat.mul_le_mul (Nat.monotone_factorial hak)
        (Nat.monotone_factorial hb6)
      _ = 720 * k ! := by rw [Nat.mul_comm]; rfl
  have hn28 : n < 28 := by
    by_contra! h
    have hh := Nat.mul_le_mul (show 28 ≤ k + 2 by omega) (show 27 ≤ k + 1 by omega)
    omega
  exact checkSmallFactor ⟨n, hn28⟩ ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨hb, hba, hgap₂, heq⟩
