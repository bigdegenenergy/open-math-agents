import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R2
import Mathlib.Order.Interval.Set.Nat

/-!
# Exact fork-free maximum in the quarter cutoff

Credit: @bigdegenenergy.
-/

open Erdos1062

private theorem topThird_free (n : ℕ) : ForkFree (Set.Ioc (n / 3) n) := by
  intro a ha
  have ha' : n / 3 < a := ha.1
  apply Set.subsingleton_of_forall_eq (a * 2)
  rintro b ⟨⟨hb, hne⟩, k, rfl⟩
  have hb' : a * k ≤ n := hb.2
  have hne' : a * k ≠ a := by simpa using hne
  have hk : k < 3 := by
    by_contra! hk
    have h := Nat.mul_le_mul_left a hk
    omega
  have hk0 : k ≠ 0 := by
    intro he
    have hh : n / 3 < a * k := hb.1
    simp [he] at hh
  have hk1 : k ≠ 1 := by
    intro he
    exact hne' (by simp [he])
  have : k = 2 := by omega
  rw [this]

/-- Each base in the bottom band contributes a missing element, and the three
bands for those missing elements do not overlap. -/
theorem OMA.solution : OMA.R_Erdos1062_erdos_1062_parts_ii_R2.H1 := by
  classical
  intro n
  refine ⟨⟨Set.Ioc (n / 3) n, ?_, topThird_free n, Set.ncard_Ioc_nat _ _⟩, ?_⟩
  · intro a ha
    have h : n / 3 < a := ha.1
    exact ⟨by omega, ha.2⟩
  · rintro k ⟨A, hA, hfree, rfl⟩
    let miss (a : ℕ) := if a ∉ A then a else if 2 * a ∉ A then 2 * a else 3 * a
    have hform (a : ℕ) : miss a = a ∨ miss a = 2 * a ∨ miss a = 3 * a := by
      unfold miss
      split_ifs <;> simp
    have hmaps : Set.MapsTo miss (Set.Ioc (n / 4) (n / 3)) (Set.Ioc (n / 4) n \ A) := by
      intro a ha
      have hlo : n / 4 < a := ha.1
      have hhi : a ≤ n / 3 := ha.2
      refine ⟨?_, ?_⟩
      · rw [Set.mem_Ioc]
        rcases hform a with h | h | h <;> rw [h] <;> omega
      · by_cases haA : a ∈ A
        · by_cases htwo : 2 * a ∈ A
          · simp only [miss, if_neg (not_not_intro haA), if_neg (not_not_intro htwo)]
            intro hthree
            have e : 2 * a = 3 * a := hfree a haA
              ⟨⟨htwo, by simp only [Set.mem_singleton_iff]; omega⟩, ⟨2, by omega⟩⟩
              ⟨⟨hthree, by simp only [Set.mem_singleton_iff]; omega⟩, ⟨3, by omega⟩⟩
            omega
          · simpa only [miss, if_neg (not_not_intro haA), if_pos htwo] using htwo
        · simpa only [miss, if_pos haA] using haA
    have hinj : Set.InjOn miss (Set.Ioc (n / 4) (n / 3)) := by
      intro a ha b hb he
      have alo : n / 4 < a := ha.1
      have ahi : a ≤ n / 3 := ha.2
      have blo : n / 4 < b := hb.1
      have bhi : b ≤ n / 3 := hb.2
      rcases hform a with e | e | e <;> rcases hform b with e' | e' | e' <;> omega
    have hfin : (Set.Ioc (n / 4) n).Finite := Set.finite_Ioc _ _
    have hcount := Set.ncard_le_ncard_of_injOn miss hmaps hinj
      (hfin.subset Set.sdiff_subset)
    have hsize := Set.ncard_le_ncard hA hfin
    rw [Set.ncard_sdiff' hA hfin, Set.ncard_Ioc_nat, Set.ncard_Ioc_nat] at hcount
    rw [Set.ncard_Ioc_nat] at hsize
    omega
