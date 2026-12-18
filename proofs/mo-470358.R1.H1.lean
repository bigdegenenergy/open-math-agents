import OMAReductions.R_mo_470358_R1
import Mathlib.Tactic

/-! Credit: @bigdegenenergy -/

open OMA.S_mo_470358 (representations correlation)

private lemma sq_mod_four (z : ℤ) : (z ^ 2) % 4 = 0 ∨ (z ^ 2) % 4 = 1 := by
  have hz : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
  rw [pow_two, Int.mul_emod]
  rcases hz with h | h | h | h <;> rw [h] <;> decide

private lemma no_representations (n : ℕ) (hn : n % 4 = 3) : representations n = 0 := by
  have hempty : IsEmpty {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)} := ⟨by
    intro ⟨⟨x, y⟩, h⟩
    change x ^ 2 + y ^ 2 = (n : ℤ) at h
    have hm : (x ^ 2 + y ^ 2) % 4 = 3 := by
      rw [h]
      omega
    rw [Int.add_emod] at hm
    rcases sq_mod_four x with hx | hx <;> rcases sq_mod_four y with hy | hy <;>
      rw [hx, hy] at hm <;> norm_num at hm⟩
  unfold representations
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

theorem OMA.solution : OMA.R_mo_470358_R1.H1 := by
  intro q _ a hq ha X
  unfold correlation
  apply Finset.sum_eq_zero
  intro n hn
  have hna : n % q = a.val := (Finset.mem_filter.mp hn).2
  have hm : n % 4 = a.val % 4 := by
    rw [← hna, Nat.mod_mod_of_dvd n hq]
  rcases ha with ha | ha
  · have hn₁ : (n + 1) % 4 = 3 := by omega
    simp [no_representations (n + 1) hn₁]
  · have hn₀ : n % 4 = 3 := hm.trans ha
    simp [no_representations n hn₀]
