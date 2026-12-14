import Mathlib

/-!
Source: https://mathoverflow.net/questions/256504

We answer the first question, which asks which unimodular lattices in the complex plane
have a closed orbit for some rotation of the modular flow. A closed orbit here means a
return to the same lattice at a nonzero time. The rotated flows are the rotation conjugates
of the displayed flow diag(exp(t), exp(-t)). The expanding unit direction is (c,s) and
the contracting direction is (-s,c).

For any positively oriented basis (u,v) of a unimodular lattice, let G be its Gram
matrix. The lattice has such an orbit if and only if there are integers p,q,r with
positive nonsquare discriminant q²-4pr such that r G₀₀ + q G₀₁ + p G₁₁ = 0.
For the corresponding complex torus with modulus τ = v/u in the upper half-plane,
this is the condition p |τ|² + q Re(τ) + r = 0 with the same discriminant restriction.

The later questions involve closing nonperiodic arcs and are outside this statement.
-/

namespace OMA.S_mo_256504
open scoped Matrix

abbrev Mat2 (R : Type) := Matrix (Fin 2) (Fin 2) R

def lattice (B : Mat2 ℝ) : Set (Fin 2 → ℝ) :=
  Set.range fun z : Fin 2 → ℤ => B *ᵥ fun i => (z i : ℝ)

/-- Scalar factors x and y along the directions (c,s) and (-s,c), respectively,
when c²+s² = 1. -/
def stretch (x y c s : ℝ) : Mat2 ℝ :=
  !![y + (x - y) * c ^ 2, (x - y) * c * s;
    (x - y) * c * s, y + (x - y) * s ^ 2]

noncomputable def flow (c s t : ℝ) : Mat2 ℝ :=
  stretch (Real.exp t) (Real.exp (-t)) c s

theorem main : ∀ (B : Mat2 ℝ), B.det = 1 →
    ((∃ c s t : ℝ, c ^ 2 + s ^ 2 = 1 ∧ t ≠ 0 ∧
      (fun v => flow c s t *ᵥ v) '' lattice B = lattice B) ↔
    (∃ p q r : ℤ, 0 < q ^ 2 - 4 * p * r ∧ ¬ IsSquare (q ^ 2 - 4 * p * r) ∧
      (let G := Bᵀ * B
      (r : ℝ) * G 0 0 + (q : ℝ) * G 0 1 + (p : ℝ) * G 1 1 = 0))) := by
  sorry

end OMA.S_mo_256504
