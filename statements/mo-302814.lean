import Mathlib

/-!
Source: https://mathoverflow.net/questions/302814

The question asks whether the following three estimates for the backward Dirichlet heat
equation are equivalent: control of the squared L² norm at time zero, control of the
squared L² norm at time T, and control of the integral over the middle half of the time
interval. In all three estimates the right side is a constant times the full-time
observation integral. The observation set ω is the spatial region on both sides of the
third estimate, as displayed in the question.

The source comment requests squared integrands, which are used here. For each positive
time T, bounded open connected spatial domain Ω and nonempty open observation set
ω ⊆ Ω, the claim is that the estimates are equivalent. Each estimate has its own
positive constant independent of the solution and its terminal datum. Solutions
are classical in the interior and continuous on the closed cylinder, with zero
Dirichlet trace. The terminal datum is arbitrary, so evaluation at T already supplies
that datum. The displayed iterated integrals are expressed as product integrals.
-/

namespace OMA.S_mo_302814

open Set MeasureTheory

abbrev Space (d : ℕ) := Fin d → ℝ

def IsSolution {d : ℕ} (Ω : Set (Space d)) (T : ℝ) (u : Space d → ℝ → ℝ) : Prop :=
  ContinuousOn (fun z : Space d × ℝ => u z.1 z.2) (closure Ω ×ˢ Icc 0 T) ∧
    (∀ x ∈ frontier Ω, ∀ t ∈ Ioo 0 T, u x t = 0) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T,
      DifferentiableAt ℝ (u x) t ∧
      (∀ i, ContDiffAt ℝ 2 (fun y => u (Function.update x i y) t) (x i)) ∧
      deriv (u x) t +
          (∑ i : Fin d, deriv (deriv (fun y => u (Function.update x i y) t)) (x i)) = 0)

noncomputable def sliceEnergy {d : ℕ} (Ω : Set (Space d)) (u : Space d → ℝ → ℝ)
    (t : ℝ) : ℝ :=
  ∫ x in Ω, u x t ^ 2

noncomputable def observation {d : ℕ} (ω : Set (Space d)) (u : Space d → ℝ → ℝ)
    (a b : ℝ) : ℝ :=
  ∫ z in ω ×ˢ Ioo a b, u z.1 z.2 ^ 2

def EndpointEstimate {d : ℕ} (Ω ω : Set (Space d)) (T s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u, IsSolution Ω T u →
    sliceEnergy Ω u s ≤ C * observation ω u 0 T

def MiddleEstimate {d : ℕ} (Ω ω : Set (Space d)) (T : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u, IsSolution Ω T u →
    observation ω u (T / 4) (3 * T / 4) ≤ C * observation ω u 0 T

theorem main :
    ∀ (d : ℕ), 0 < d → ∀ (Ω ω : Set (Space d)) (T : ℝ),
      IsOpen Ω → IsConnected Ω → IsCompact (closure Ω) →
      IsOpen ω → ω.Nonempty → ω ⊆ Ω → 0 < T →
      (EndpointEstimate Ω ω T 0 ↔ EndpointEstimate Ω ω T T) ∧
      (EndpointEstimate Ω ω T T ↔ MiddleEstimate Ω ω T) := by
  sorry

end OMA.S_mo_302814
