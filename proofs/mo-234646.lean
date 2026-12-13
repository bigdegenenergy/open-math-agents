import OMAStatements.S_mo_234646
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open OMA.S_mo_234646

namespace OMA.P_mo_234646

lemma summableCoordinate {c : ℝ} (hc : 0 < c) :
    Summable (fun z : ℤ => Real.exp (-c * (z : ℝ) ^ 2)) := by
  have h : Summable (fun k : ℕ => Real.exp (-c * (k : ℝ) ^ 2)) := by
    apply Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr hc)
    intro k
    cases k with
    | zero => simp
    | succ k =>
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      push_cast
      nlinarith [sq_nonneg (k : ℝ)]
  apply summable_int_iff_summable_nat_and_neg.mpr
  exact ⟨by simpa using h, by simpa using h⟩

lemma summableTuple {f : ℤ → ℝ} (hf : Summable f) (h0 : 0 ≤ f) (n : ℕ) :
    Summable (fun x : Fin n → ℤ => ∏ i, f (x i)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    apply (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).summable_iff.mp
    have hp : 0 ≤ (fun x : Fin n → ℤ => ∏ i, f (x i)) :=
      fun x => Finset.prod_nonneg (fun i _ => h0 (x i))
    simpa [Function.comp_def, Fin.prod_univ_succ] using hf.mul_of_nonneg ih h0 hp

end OMA.P_mo_234646

theorem OMA.solution : type_of% @OMA.S_mo_234646.main := by
  intro n M h
  obtain ⟨c, hc, hbound⟩ := h
  refine (OMA.P_mo_234646.summableTuple (OMA.P_mo_234646.summableCoordinate hc)
    (fun z => Real.exp_nonneg _) n).of_nonneg_of_le (fun x => Real.exp_nonneg _) ?_
  intro x
  rw [← Real.exp_sum, ← Finset.mul_sum]
  exact Real.exp_monotone (by
    rw [neg_mul]
    exact neg_le_neg (hbound fun i => (x i : ℝ)))
