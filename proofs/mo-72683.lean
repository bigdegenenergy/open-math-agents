import OMAStatements.S_mo_72683
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

open OMA.S_mo_72683

namespace OMA.P_mo_72683

theorem telescope {n : ℕ} (X₀ : ℝ) (Δ : Fin n → ℝ) (f : ℝ → ℝ)
    (s : Finset (Fin n)) :
    f (X₀ + ∑ i ∈ s, Δ i) - f X₀ =
      ∑ i ∈ s, (
        f (X₀ + (∑ j ∈ s.filter (· < i), Δ j) + Δ i) -
        f (X₀ + ∑ j ∈ s.filter (· < i), Δ j)) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert k s hmax ih =>
    have hk : k ∉ s := fun h => (lt_irrefl k) (hmax k h)
    have hlast : (insert k s).filter (· < k) = s := by
      rw [Finset.filter_insert, if_neg (lt_irrefl k)]
      exact Finset.filter_eq_self.mpr hmax
    have hprev (i : Fin n) (hi : i ∈ s) :
        (insert k s).filter (· < i) = s.filter (· < i) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge (hmax i hi).le)]
    rw [Finset.sum_insert hk, Finset.sum_insert hk, hlast]
    have hrest :
        (∑ i ∈ s, (
          f (X₀ + (∑ j ∈ (insert k s).filter (· < i), Δ j) + Δ i) -
          f (X₀ + ∑ j ∈ (insert k s).filter (· < i), Δ j))) =
        f (X₀ + ∑ i ∈ s, Δ i) - f X₀ := by
      rw [ih]
      exact Finset.sum_congr rfl (fun i hi => by rw [hprev i hi])
    rw [hrest, add_left_comm X₀ (Δ k), add_comm (Δ k)]
    ring

end OMA.P_mo_72683

theorem OMA.solution : type_of% @OMA.S_mo_72683.main := by
  intro n X₀ t Δ ht
  have hjump (k : Fin n) :
      jumpPath X₀ t Δ (t k) = jumpPathLeft X₀ t Δ (t k) + Δ k := by
    have heq : (Finset.univ.filter fun i => t i ≤ t k) =
        insert k (Finset.univ.filter fun i => t i < t k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      rw [le_iff_lt_or_eq, or_comm]
      exact or_congr_left ⟨fun h => ht.injective h, congrArg t⟩
    unfold jumpPath jumpPathLeft
    rw [heq, Finset.sum_insert (by simp)]
    ring
  have htel (f : ℝ → ℝ) (T : ℝ) :
      f (jumpPath X₀ t Δ T) - f X₀ =
        ∑ i ∈ Finset.univ.filter (fun i => t i ≤ T),
          (f (jumpPathLeft X₀ t Δ (t i) + Δ i) -
            f (jumpPathLeft X₀ t Δ (t i))) := by
    unfold jumpPath
    rw [OMA.P_mo_72683.telescope X₀ Δ f]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hiT : t i ≤ T := (Finset.mem_filter.mp hi).2
    have hfilter :
        ((Finset.univ.filter fun j => t j ≤ T).filter (· < i)) =
          Finset.univ.filter (fun j => t j < t i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ht h.2, fun h => ⟨h.le.trans hiT, ht.lt_iff_lt.mp h⟩⟩
    rw [hfilter, jumpPathLeft]
  refine ⟨hjump, ?_, ?_⟩
  · intro f f' T
    unfold jumpMeasureInt
    rw [htel, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  · intro T
    have hex :
        Real.exp (jumpPath X₀ t Δ T) - Real.exp X₀ =
          jumpMeasureInt t Δ T
            (fun s x => Real.exp (jumpPathLeft X₀ t Δ s) * (Real.exp x - 1)) := by
      unfold jumpMeasureInt
      rw [htel]
      exact Finset.sum_congr rfl (fun i _ => by rw [Real.exp_add]; ring)
    refine ⟨hex, ?_⟩
    unfold jumpMeasureInt at hex ⊢
    rw [hex, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
