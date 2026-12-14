import Mathlib

/-!
Source: https://mathoverflow.net/questions/175747/measures-orthogonal-to-holomorphic-functions

The question asks for all Radon measures `μ` on a domain `G ⊆ ℂ^d` for which
`∫_G f dμ = 0` for every holomorphic function `f` on `G`.

We give a characterization by finite lists of real-differentiable test functions.
For each list of integrable test functions, take the vector of their integrals and
apply any real-linear functional `q : ℂ → ℝ` to each entry. The resulting real vector
must be in the real span of the following local data: at one point `x ∈ G` and
one direction `v ∈ ℂ^d`, evaluate the Cauchy–Riemann defects of the listed functions
and apply a common real-linear functional to those defects.

Here a domain is open and connected, and a complex Radon measure is a complex
vector measure with regular total variation. Functions on the domain are given
by ambient representatives and are only evaluated or differentiated on the domain.
We require integrability of every holomorphic function on both sides so that the
integral condition has its usual meaning even without a compact support hypothesis.
-/

namespace OMA.S_mo_175747

open MeasureTheory

/-- Integration against the complex measure uses complex multiplication. -/
noncomputable def pairing {d : ℕ} {G : Set (Fin d → ℂ)}
    (μ : VectorMeasure G ℂ) (f : (Fin d → ℂ) → ℂ) : ℂ :=
  μ.integral (fun x : G => f x) (ContinuousLinearMap.mul ℝ ℂ)

/-- Vanishing of this defect in all directions means that the real derivative
commutes with multiplication by the imaginary unit. -/
noncomputable def defect {d : ℕ} (f : (Fin d → ℂ) → ℂ)
    (x v : Fin d → ℂ) : ℂ :=
  fderiv ℝ f x (Complex.I • v) - Complex.I • fderiv ℝ f x v

/-- The span of simultaneous point evaluations of the defects for a finite list. -/
def defectSpan {d n : ℕ} (G : Set (Fin d → ℂ)) (f : Fin n → (Fin d → ℂ) → ℂ) :
    Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range fun p : G × (Fin d → ℂ) × (ℂ →ₗ[ℝ] ℝ) =>
    fun i => p.2.2 (defect (f i) p.1 p.2.1))

theorem main :
    ∀ (d : ℕ) (G : Set (Fin d → ℂ)), IsOpen G → IsConnected G →
    ∀ (μ : VectorMeasure G ℂ), μ.variation.Regular →
    ((∀ f : (Fin d → ℂ) → ℂ, DifferentiableOn ℂ f G →
      μ.Integrable (fun x : G => f x) ∧ pairing μ f = 0) ↔
    (∀ f : (Fin d → ℂ) → ℂ, DifferentiableOn ℂ f G →
      μ.Integrable (fun x : G => f x)) ∧
    (∀ (n : ℕ) (f : Fin n → (Fin d → ℂ) → ℂ),
      (∀ i, DifferentiableOn ℝ (f i) G) →
      (∀ i, μ.Integrable (fun x : G => f i x)) →
      ∀ q : ℂ →ₗ[ℝ] ℝ, (fun i => q (pairing μ (f i))) ∈ defectSpan G f)) := by
  sorry

end OMA.S_mo_175747
