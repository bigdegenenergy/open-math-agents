import OMAStatements.S_mo_322397
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity

open OMA.S_mo_322397

theorem OMA.solution : type_of% @OMA.S_mo_322397.main := by
  classical
  intro E A f hsep
  have positive (j k : E) (h : j ≠ k) : 0 < sepDist f hsep j k := by
    unfold sepDist
    rw [dif_neg h]
    positivity
  have nonneg (j k : E) : 0 ≤ sepDist f hsep j k := by
    by_cases h : j = k
    · simp [sepDist, h]
    · exact (positive j k h).le
  have bound (j k : E) (h : j ≠ k) (n : ℕ) (hn : f n j ≠ f n k) :
      (1 : ℝ) / ((n : ℝ) + 1) ≤ sepDist f hsep j k := by
    have hfind : Nat.find (hsep j k h) ≤ n := Nat.find_min' _ hn
    have hcast : (Nat.find (hsep j k h) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hfind
    unfold sepDist
    rw [dif_neg h]
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left hcast 1)
  refine ⟨nonneg, ?_, ?_, ?_⟩
  · intro j k
    constructor
    · intro hz
      by_contra h
      exact (positive j k h).ne' hz
    · intro h
      simp [sepDist, h]
  · intro j k
    by_cases h : j = k
    · subst k
      rfl
    · apply le_antisymm
      · conv_lhs => rw [sepDist, dif_neg h]
        exact bound k j (Ne.symm h) _ (Ne.symm (Nat.find_spec (hsep j k h)))
      · conv_lhs => rw [sepDist, dif_neg (Ne.symm h)]
        exact bound j k h _ (Ne.symm (Nat.find_spec (hsep k j (Ne.symm h))))
  · intro j k l
    by_cases h : j = l
    · rw [sepDist, dif_pos h]
      exact (nonneg j k).trans (le_max_left _ _)
    · let n := Nat.find (hsep j l h)
      have hdiff : f n j ≠ f n l := Nat.find_spec (hsep j l h)
      rw [sepDist, dif_neg h]
      change (1 : ℝ) / ((n : ℝ) + 1) ≤ max (sepDist f hsep j k) (sepDist f hsep k l)
      by_cases heq : f n j = f n k
      · have hn : f n k ≠ f n l := fun hkl => hdiff (heq.trans hkl)
        exact (bound k l (fun hkl => hn (congrArg (f n) hkl)) n hn).trans (le_max_right _ _)
      · exact (bound j k (fun hjk => heq (congrArg (f n) hjk)) n heq).trans (le_max_left _ _)
