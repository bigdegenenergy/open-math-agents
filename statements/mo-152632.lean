import Mathlib

/-!
# Integration on compact semirings

Source: https://mathoverflow.net/questions/152632

The question asks for a kind of compact commutative semiring for which every
continuous function is integrable under the tagged clopen partition definition.
A sufficient condition is that the semiring embed, as a topological semiring,
in a product of finite discrete commutative semirings. This includes profinite
commutative semirings. For every finitely additive clopen measure and every
continuous function, all tagged sums over sufficiently fine partitions lie
in any given neighborhood of the integral.

Each sum uses the measure of each cell times the function value at that cell's
tag. All cells are nonempty. The statement allows any topological domain `X`
because the finite coordinate fibers themselves give the needed clopen partitions.
-/

namespace OMA.S_mo_152632

open Filter TopologicalSpace
open scoped BigOperators Topology

/-- The order on these finite clopen partitions is refinement. -/
abbrev ClopenPartition (X : Type) [TopologicalSpace X] :=
  Finpartition (⊤ : Clopens X)

/-- A tag is a point of its cell. -/
abbrev Tags {X : Type} [TopologicalSpace X] (P : ClopenPartition X) :=
  ∀ C : P.parts, {x : X // x ∈ (C.val : Set X)}

/-- Finite additivity on the Boolean algebra of clopen sets. -/
def IsClopenMeasure {X G : Type} [TopologicalSpace X] [Add G] [Zero G]
    (μ : Clopens X → G) : Prop :=
  μ ⊥ = 0 ∧ ∀ A B, Disjoint A B → μ (A ⊔ B) = μ A + μ B

/-- The tagged sum of the products of cell measures and function values. -/
def taggedSum {X G : Type} [TopologicalSpace X] [CommSemiring G]
    (μ : Clopens X → G) (f : X → G) {P : ClopenPartition X} (t : Tags P) : G :=
  ∑ C : P.parts, μ C.val * f (t C).val

/-- Every tagged sum over a refinement of one partition belongs to each neighborhood. -/
def HasIntegral {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [CommSemiring G]
    (μ : Clopens X → G) (f : X → G) (L : G) : Prop :=
  ∀ U ∈ 𝓝 L, ∃ P : ClopenPartition X,
    ∀ (Q : ClopenPartition X), Q ≤ P → ∀ t : Tags Q, taggedSum μ f t ∈ U

theorem main :
    ∀ {X G I : Type} [TopologicalSpace X] [TopologicalSpace G]
    [CompactSpace G] [CommSemiring G] {R : I → Type}
    [∀ i, CommSemiring (R i)] [∀ i, Finite (R i)]
    [∀ i, TopologicalSpace (R i)] [∀ i, DiscreteTopology (R i)]
    (φ : ∀ i, G →+* R i)
    (hφ : Topology.IsEmbedding (fun g i => φ i g))
    (μ : Clopens X → G) (hμ : IsClopenMeasure μ)
    (f : X → G) (hf : Continuous f),
    ∃ L, HasIntegral μ f L := by
  sorry

end OMA.S_mo_152632
