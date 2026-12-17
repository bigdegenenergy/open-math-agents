import OMAReductions.R_mo_302465_R2
import Mathlib.NumberTheory.SumTwoSquares

-- Credit: @bigdegenenergy.

theorem OMA.solution : OMA.R_mo_302465_R2.H1 := by
  intro n hn h
  rcases h with h | ⟨a, m, ha, hnm, hm⟩
  · obtain ⟨a, b, hab⟩ := Nat.eq_sq_add_sq_iff.mpr h
    have habZ : (n : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
      exact_mod_cast hab
    by_cases hb : b = 0
    · subst b
      have ha : a ≠ 0 := by
        intro ha
        subst a
        simp at hab
        omega
      refine ⟨0, a, 0, 0, by exact_mod_cast ha, ?_⟩
      simpa using habZ
    · refine ⟨a, b, 0, 0, by exact_mod_cast hb, ?_⟩
      simpa using habZ
  · obtain ⟨y, z, hyz⟩ := Nat.eq_sq_add_sq_iff.mpr hm
    have hyzZ : (m : ℤ) = (y : ℤ) ^ 2 + (z : ℤ) ^ 2 := by
      exact_mod_cast hyz
    have hnZ : (n : ℤ) = (a : ℤ) ^ 2 * (1 + 2 * (m : ℤ)) := by
      exact_mod_cast hnm
    refine ⟨0, a, y, z, by exact_mod_cast (ne_of_gt ha), ?_⟩
    rw [hnZ, hyzZ]
    ring
