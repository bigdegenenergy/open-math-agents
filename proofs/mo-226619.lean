import OMAStatements.S_mo_226619
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

open OMA.S_mo_226619
open scoped BigOperators Matrix

namespace OMA.P_mo_226619

lemma row {n : ℕ} (hn : 2 ≤ n) (v : ZMod (n + 1) → ℝ) (i : ZMod (n + 1)) :
    (affineCartanA n *ᵥ v) i = 2 * v i - v (i + 1) - v (i - 1) := by
  have h1 : (1 : ZMod (n + 1)) ≠ 0 := by
    intro h
    have h' : ((1 : ℕ) : ZMod (n + 1)) = ((0 : ℕ) : ZMod (n + 1)) := by simpa using h
    have := (ZMod.natCast_eq_natCast_iff' 1 0 (n + 1)).mp h'
    rw [Nat.mod_eq_of_lt (show 1 < n + 1 by omega), Nat.zero_mod] at this
    omega
  have h2 : (2 : ZMod (n + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (n + 1)) = ((0 : ℕ) : ZMod (n + 1)) := by simpa using h
    have := (ZMod.natCast_eq_natCast_iff' 2 0 (n + 1)).mp h'
    rw [Nat.mod_eq_of_lt (show 2 < n + 1 by omega), Nat.zero_mod] at this
    omega
  have hp : i ≠ i + 1 := fun h => h1 (by linear_combination -h)
  have hm : i ≠ i - 1 := fun h => h1 (by linear_combination h)
  have hpm : i + 1 ≠ i - 1 := fun h => h2 (by linear_combination h)
  change (∑ j, affineCartanA n i j * v j) = _
  calc
    _ = ∑ j, ((if j = i then 2 * v j else 0) -
        (if j = i + 1 then v j else 0) - (if j = i - 1 then v j else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp [affineCartanA, hp, hm]
      by_cases hjp : j = i + 1
      · subst j
        simp [affineCartanA, hp, Ne.symm hp, hpm]
      by_cases hjm : j = i - 1
      · subst j
        simp [affineCartanA, hm, Ne.symm hm, Ne.symm hpm]
      simp [affineCartanA, hj, Ne.symm hj, hjp, hjm]
    _ = _ := by simp [Finset.sum_sub_distrib]

lemma energy {n : ℕ} (hn : 2 ≤ n) (v : ZMod (n + 1) → ℝ) :
    dotProduct v (affineCartanA n *ᵥ v) = ∑ i, (v i - v (i + 1)) ^ 2 := by
  let e : ZMod (n + 1) ≃ ZMod (n + 1) :=
    ⟨fun i => i + 1, fun i => i - 1, by intro i; simp, by intro i; simp⟩
  have hs : (∑ i, v (i + 1) ^ 2) = ∑ i, v i ^ 2 :=
    Equiv.sum_comp e (fun i => v i ^ 2)
  have hc : (∑ i, v i * v (i + 1)) = ∑ i, v i * v (i - 1) := by
    have he := Equiv.sum_comp e (fun i => v i * v (i - 1))
    change (∑ i, v (i + 1) * v (i + 1 - 1)) = _ at he
    simpa only [add_sub_cancel_right, mul_comm (v (_ + 1))] using he
  calc
    dotProduct v (affineCartanA n *ᵥ v) =
        ∑ i, (2 * v i ^ 2 - v i * v (i + 1) - v i * v (i - 1)) := by
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro i _
      rw [row hn]
      ring
    _ = ∑ i, (v i ^ 2 + v (i + 1) ^ 2 - 2 * (v i * v (i + 1))) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, ← hc]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      ring

end OMA.P_mo_226619

open OMA.P_mo_226619

theorem OMA.solution : type_of% @OMA.S_mo_226619.main := by
  intro n hn
  have hk : LinearMap.ker (Matrix.toLin' (affineCartanA n)) =
      Submodule.span ℝ ({fun _ => (1 : ℝ)} : Set (ZMod (n + 1) → ℝ)) := by
    ext v
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Submodule.mem_span_singleton]
    constructor
    · intro hv
      have hz : (∑ i, (v i - v (i + 1)) ^ 2) = 0 := by
        rw [← energy hn, hv, dotProduct]
        simp
      have hs (i : ZMod (n + 1)) : v (i + 1) = v i := by
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i - v (i + 1)))).mp
          hz i (Finset.mem_univ i)
        nlinarith [hi]
      have hnat (k : ℕ) : v (k : ZMod (n + 1)) = v 0 := by
        induction k with
        | zero => simp
        | succ k ih => simpa only [Nat.cast_succ, hs] using ih
      refine ⟨v 0, ?_⟩
      funext i
      change v 0 * 1 = v i
      rw [mul_one, ← ZMod.natCast_zmod_val i, hnat]
    · rintro ⟨a, rfl⟩
      funext i
      rw [row hn]
      change 2 * (a * 1) - a * 1 - a * 1 = 0
      ring
  refine ⟨Matrix.IsSymm.ext (fun i j => ?_), fun v => ?_, hk, ?_⟩
  · have h : (i = j + 1 ∨ i = j - 1) ↔ (j = i + 1 ∨ j = i - 1) := by
      constructor <;> intro hj <;> rcases hj with hj | hj
      · exact Or.inr (by linear_combination -hj)
      · exact Or.inl (by linear_combination -hj)
      · exact Or.inr (by linear_combination -hj)
      · exact Or.inl (by linear_combination -hj)
    simp only [affineCartanA, eq_comm (a := j) (b := i), h]
  · rw [energy hn]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · rw [hk]
    apply finrank_span_singleton
    intro h
    have hz := congrFun h (0 : ZMod (n + 1))
    change (1 : ℝ) = 0 at hz
    exact one_ne_zero hz
