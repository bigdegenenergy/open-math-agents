import Mathlib

/-!
# Local negative Sobolev convergence for measure-valued fluxes

Source: https://mathoverflow.net/questions/227870

Let Ω be open in ℝⁿ, let φ be a Carathéodory flux with locally square-integrable
maximal norm on each bounded parameter interval, and let νᵏ be a bounded sequence
of measure-valued functions. For every real p assume that the divergences
of ∫ from p to ∞ of (φ(x, λ) − φ(x, p)) dνᵏₓ(λ) are precompact in H⁻¹_loc(Ω).
If νᵏʳ converges weakly to ν⁰ against continuous functions of λ and L¹ functions
of x, then the divergences of the same flux integrated against νᵏʳ − ν⁰
converge to zero in H⁻¹_loc(Ω) for each p.

We use Panov's conventions (https://www.math.ntnu.no/conservation/2007/009.pdf,
§§ 2 and 4). The measures are weakly measurable probability measures with a
common essential bounded support along the sequence. The weak limit inherits
that support bound. The Carathéodory bound is expressed by
an equivalent locally L² majorant. We write the divergence pairing as an
iterated scalar integral, putting the spatial derivative on the test function.
The flux difference equals φ(x, max p λ) − φ(x, p), including at λ = p.

The local H⁻¹ seminorms use H¹-normalized smooth tests supported in compact
subsets of Ω. Such seminorms give the same topology as the cutoff definition
of H⁻¹_loc. Precompactness means finite nets in these seminorms. Finite unions
of compact sets give the simultaneous finite-net condition. Precompactness
alone permits a constant sequence with nonzero divergence, so it supplies
neither convergence to zero of the original sequence nor a decay rate.
-/

namespace OMA.S_mo_227870

open MeasureTheory Filter Set
open scoped ContDiff Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Family (n : ℕ) := Space n → ProbabilityMeasure ℝ

/-- Weak measurability against every continuous function of the parameter. -/
def WeakMeasurable {n : ℕ} (Ω : Set (Space n)) (ν : Family n) : Prop :=
  ∀ f : C(ℝ, ℝ), AEMeasurable
    (fun x => ∫ l, f l ∂(ν x : Measure ℝ)) (volume.restrict Ω)

/-- The measures are carried by the specified interval, almost everywhere. -/
def Supported {n : ℕ} (Ω : Set (Space n)) (M : ℝ) (ν : Family n) : Prop :=
  ∀ᵐ x ∂(volume.restrict Ω), (ν x : Measure ℝ) (Icc (-M) M)ᶜ = 0

/-- Carathéodory flux with a locally square-integrable bound on bounded parameter intervals. -/
def FluxCondition {n : ℕ} (Ω : Set (Space n)) (φ : Space n → ℝ → Space n) : Prop :=
  (∀ l, AEMeasurable (fun x => φ x l) (volume.restrict Ω)) ∧
  (∀ᵐ x ∂(volume.restrict Ω), Continuous (φ x)) ∧
  ∀ M > (0 : ℝ), ∃ a : Space n → ℝ,
    (∀ K ⊆ Ω, IsCompact K → MemLp a 2 (volume.restrict K)) ∧
    ∀ᵐ x ∂(volume.restrict Ω), ∀ l ∈ Icc (-M) M, ‖φ x l‖ ≤ a x

/-- Distributional divergence tested against ψ supported in K. -/
noncomputable def pairing {n : ℕ} (K : Set (Space n)) (φ : Space n → ℝ → Space n)
    (p : ℝ) (ν : Family n) (ψ : Space n → ℝ) : ℝ :=
  ∫ x in K, ∫ l, -(fderiv ℝ ψ x (φ x (max p l) - φ x p)) ∂(ν x : Measure ℝ)

/-- Smooth tests supported in K with H¹ norm at most one. -/
def UnitTest {n : ℕ} (K : Set (Space n)) (ψ : Space n → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ K ∧
  (∫ x in K, (ψ x)^2 + ‖fderiv ℝ ψ x‖^2) ≤ 1

/-- Finite nets for the divergence sequence in all local negative Sobolev seminorms. -/
def Precompact {n : ℕ} (Ω : Set (Space n)) (φ : Space n → ℝ → Space n)
    (ν : ℕ → Family n) : Prop :=
  ∀ (p : ℝ) (K : Set (Space n)), K ⊆ Ω → IsCompact K →
    ∀ ε > (0 : ℝ), ∃ J : Finset ℕ, ∀ k, ∃ j ∈ J,
      ∀ ψ, UnitTest K ψ → |pairing K φ p (ν k) ψ - pairing K φ p (ν j) ψ| ≤ ε

/-- Weak convergence of the parameter moments in the duality with L¹(Ω). -/
def WeakConverges {n : ℕ} (Ω : Set (Space n)) (ν : ℕ → Family n)
    (ν₀ : Family n) : Prop :=
  ∀ (f : C(ℝ, ℝ)) (g : Space n → ℝ), Integrable g (volume.restrict Ω) →
    Tendsto (fun r => ∫ x in Ω, (∫ l, f l ∂(ν r x : Measure ℝ)) * g x)
      atTop (𝓝 (∫ x in Ω, (∫ l, f l ∂(ν₀ x : Measure ℝ)) * g x))

/-- The weakly convergent subsequence converges in local negative Sobolev norm after centering. -/
def CenteredConvergence : Prop := ∀ {n : ℕ} (Ω : Set (Space n)) (_hΩ : IsOpen Ω)
    (φ : Space n → ℝ → Space n) (hφ : FluxCondition Ω φ)
    (ν : ℕ → Family n) (ν₀ : Family n)
    (hν : ∀ k, WeakMeasurable Ω (ν k)) (hν₀ : WeakMeasurable Ω ν₀)
    (hbound : ∃ M > (0 : ℝ), ∀ k, Supported Ω M (ν k))
    (hcompact : Precompact Ω φ ν) (s : ℕ → ℕ) (_hs : StrictMono s)
    (hweak : WeakConverges Ω (ν ∘ s) ν₀),
    ∀ (p : ℝ) (K : Set (Space n)), K ⊆ Ω → IsCompact K →
      ∀ ε > (0 : ℝ), ∀ᶠ r in atTop, ∀ ψ, UnitTest K ψ →
        |pairing K φ p (ν (s r)) ψ - pairing K φ p ν₀ ψ| ≤ ε

/-- A fixed nonzero pairing witnesses failure of decay even for a constant sequence. -/
def RawCounterexample : Prop :=
  ∃ (Ω : Set (Space 1)) (φ : Space 1 → ℝ → Space 1) (ν : Family 1),
    IsOpen Ω ∧ FluxCondition Ω φ ∧ WeakMeasurable Ω ν ∧
    (∃ M > (0 : ℝ), Supported Ω M ν) ∧ Precompact Ω φ (fun _ => ν) ∧
    ∃ (p : ℝ) (K : Set (Space 1)) (ψ : Space 1 → ℝ),
      K ⊆ Ω ∧ IsCompact K ∧ UnitTest K ψ ∧ pairing K φ p ν ψ ≠ 0

theorem main : RawCounterexample ∧ CenteredConvergence := by
  sorry

end OMA.S_mo_227870
