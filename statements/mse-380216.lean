import Mathlib

/-!
# Contractibility of the space of equivariant maps to EG

Source: https://math.stackexchange.com/questions/380216/the-classifying-space-of-a-gauge-group

We formalize the first question. If P is a principal G-bundle over a closed Riemann
surface and EG is the total space of a universal principal G-bundle, then the space
of continuous G-equivariant maps from P to EG is contractible. The mapping space
carries the subspace topology from the compact-open topology on continuous maps.

In fact the proof only uses the compact Hausdorff base, the locally compact total
space P, the equivariant local trivializations of P, and the contractibility of EG
with its continuous G-action. A right action is written as a left action via inversion.
-/

namespace OMA.S_mse_380216

/-- A principal bundle described by equivariant local product charts. In the
coordinates of a chart, the action on the second coordinate is left translation. -/
structure IsPrincipal {G B P : Type} [Group G] [MulAction G P]
    [TopologicalSpace G] [TopologicalSpace B] [TopologicalSpace P]
    (π : P → B) : Prop where
  continuous_proj : Continuous π
  invariant : ∀ (g : G) (p : P), π (g • p) = π p
  charts : ∀ b, ∃ e : Bundle.Trivialization G π, b ∈ e.baseSet ∧
    ∀ (g : G) (p : P), p ∈ e.source → (e (g • p)).2 = g * (e p).2

/-- Continuous equivariant maps with their compact-open subspace topology. -/
abbrev EquivariantMaps (G P E : Type) [Group G] [MulAction G P] [MulAction G E]
    [TopologicalSpace P] [TopologicalSpace E] :=
  {f : C(P, E) // ∀ (g : G) (p : P), f (g • p) = g • f p}

theorem main : ∀ {G B P E : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [TopologicalSpace P] [LocallyCompactSpace P] [MulAction G P]
    [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E] [ContractibleSpace E]
    (π : P → B), IsPrincipal (G := G) π →
    ContractibleSpace (EquivariantMaps G P E) := by
  sorry

end OMA.S_mse_380216
