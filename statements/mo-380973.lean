import Mathlib

/-!
Source: https://mathoverflow.net/questions/380973/holomorphic-anomaly-at-genus-1

The question asks for the zero-instanton term and the Dirac masses of the
genus-one torus lattice sum in its holomorphic limit. We use the original
Kähler parameter of equation (1) and BCOV equation (9). The two complex
moduli lie in the upper half-plane. The parameter t is fixed with positive
real part. The independent parameter called bar t in equation (1), written
b here, tends to positive infinity along the real axis.

The zero lattice vector contributes exactly (t + b) / (4π Im τ).
Pair the remaining lattice sum with a continuous test function compactly
supported in the upper half-plane, using planar Lebesgue measure. The
limit is the sum of masses (Im z) exp(-t |D|) / |D| at
z = (m + rρ) / (n + sρ), where D = nr - ms and Im z > 0.
In this matrix convention these centers correspond exactly to D > 0.
Following BCOV's equation (10), the matrix sum includes all such integer
matrices, including those of degree greater than one. Multiplication by
Im τ gives the squared imaginary part of the mass in equation (3).
The question asks for the limiting terms. We state weak convergence
without a quantitative error rate.
-/

namespace OMA.S_mo_380973

open MeasureTheory Filter
open scoped Topology

abbrev Lattice := (ℤ × ℤ) × (ℤ × ℤ)

noncomputable def period (ρ : ℂ) (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * ρ

def determinant (p : Lattice) : ℤ :=
  p.2.1 * p.1.2 - p.1.1 * p.2.2

noncomputable def center (ρ : ℂ) (p : Lattice) : ℂ :=
  period ρ p.1 / period ρ p.2

noncomputable def energy (ρ τ z : ℂ) (p : Lattice) : ℝ :=
  ‖period ρ p.1 - z * period ρ p.2‖ ^ 2 / (4 * τ.im * ρ.im)

noncomputable def term (ρ t : ℂ) (b : ℝ) (p : Lattice) (τ : ℂ) : ℂ :=
  (t + (b : ℂ)) / (4 * (Real.pi : ℂ) * (τ.im : ℂ)) *
    Complex.exp (-t * (energy ρ τ (star τ) p : ℂ) -
      (b : ℂ) * (energy ρ τ τ p : ℂ))

noncomputable def atom (ρ t : ℂ) (φ : ℂ → ℂ) (p : Lattice) : ℂ :=
  if 0 < determinant p then
    ((center ρ p).im : ℂ) / (determinant p : ℂ) *
      Complex.exp (-t * (determinant p : ℂ)) * φ (center ρ p)
  else 0

theorem main :
    (∀ (ρ τ t : ℂ) (b : ℝ), 0 < ρ.im → 0 < τ.im →
        term ρ t b 0 τ = (t + (b : ℂ)) / (4 * (Real.pi : ℂ) * (τ.im : ℂ))) ∧
    ∀ (ρ t : ℂ), 0 < ρ.im → 0 < t.re →
      ∀ (φ : ℂ → ℂ) (δ R : ℝ), Continuous φ → 0 < δ →
        (∀ z : ℂ, φ z ≠ 0 → δ ≤ z.im ∧ ‖z‖ ≤ R) →
        Summable (atom ρ t φ) ∧
        (∀ b : ℝ, 0 < b → Summable (fun p : Lattice =>
          if p = 0 then 0 else ∫ z : ℂ, term ρ t b p z * φ z)) ∧
        Tendsto (fun b : ℝ => ∑' p : Lattice,
          if p = 0 then 0 else ∫ z : ℂ, term ρ t b p z * φ z)
          atTop (𝓝 (∑' p : Lattice, atom ρ t φ p)) := by
  sorry

end OMA.S_mo_380973
