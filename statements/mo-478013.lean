import Mathlib

/-!
# Coordinate integrands for the second Vassiliev invariant

Source: https://mathoverflow.net/questions/478013
Formula to expand: Polyak–Viro, https://arxiv.org/abs/math/9903158, Corollary 5.D (16).

For a smooth oriented knot parametrized with period one, put `x_i = γ(t_i)` and
`v_i = γ'(t_i)` at parameters ordered strictly between zero and one. Write
`A = x_1-x_2`, `B = x_2-x_3`, and `C = x_3-x_1`.
The question asks for the coordinate version of the displayed four integrals of
wedges of pulled-back area forms. The direction pairs are
`(x_1-x_3,x_4-x_2)`, `(A,B+sA)`, `(B,A+sB)`, and `(C,A+sC)`.
The last three pairs use three knot parameters and a scalar `s`. The first two
scalar domains are `(0,1)`. The third is `(-∞,0) ∪ (1,∞)`.
The orientations use the knot parameters in order followed by `s`.
We use the area form as printed in the corollary, with no sphere-area rescaling.
Where a direction vanishes, the pullback is undefined and the density is extended
by zero, as on the complement of the domain of the direction map.

The claim is equality of the displayed integral expression and its expansion
using scalar triple products of chords and tangent vectors. Each of the three
integrals over knot triples has coefficient `1/2`. The knot-theoretic
identification of the given integral expression with the invariant is the input
from the paper. The question asks to expand that expression in coordinates.
-/

namespace OMA.S_mo_478013

open MeasureTheory

abbrev Space := Fin 3 → ℝ
abbrev Parameters := Fin 4 → ℝ

/-- A lift of a smooth embedding of the oriented period-one circle. -/
def SmoothKnot (γ : ℝ → Space) : Prop :=
  ContDiff ℝ ⊤ γ ∧ Function.Periodic γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) ∧
    ∀ t, deriv γ t ≠ 0

def quadruples : Set Parameters :=
  {q | 0 < q 0 ∧ q 0 < q 1 ∧ q 1 < q 2 ∧ q 2 < q 3 ∧ q 3 < 1}

def triples : Set (Fin 3 → ℝ) :=
  {q | 0 < q 0 ∧ q 0 < q 1 ∧ q 1 < q 2 ∧ q 2 < 1}

noncomputable def radius (x : Space) : ℝ :=
  Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

/-- The radial pullback of the sphere area form, evaluated on two vectors. -/
noncomputable def area (x u v : Space) : ℝ :=
  (x 0 * (u 1 * v 2 - u 2 * v 1) + x 1 * (u 2 * v 0 - u 0 * v 2) +
    x 2 * (u 0 * v 1 - u 1 * v 0)) / radius x ^ 3

noncomputable def partialDeriv (F : Parameters → Space) (q : Parameters) (i : Fin 4) : Space :=
  deriv (fun t => F (Function.update q i t)) (q i)

noncomputable def coeff (F : Parameters → Space) (q : Parameters) (i j : Fin 4) : ℝ :=
  area (F q) (partialDeriv F q i) (partialDeriv F q j)

/-- The coefficient of the exterior product on the ordered coordinate basis. -/
noncomputable def wedgeCoeff (F G : Parameters → Space) (q : Parameters) : ℝ :=
  coeff F q 0 1 * coeff G q 2 3 - coeff F q 0 2 * coeff G q 1 3 +
  coeff F q 0 3 * coeff G q 1 2 + coeff F q 1 2 * coeff G q 0 3 -
  coeff F q 1 3 * coeff G q 0 2 + coeff F q 2 3 * coeff G q 0 1

def chord (γ : ℝ → Space) (i j : Fin 4) (q : Parameters) : Space :=
  γ (q i) - γ (q j)

def shiftedChord (γ : ℝ → Space) (i j k l : Fin 4) (q : Parameters) : Space :=
  chord γ i j q + q 3 • chord γ k l q

noncomputable def tripleIntegral (S : Set ℝ) (f : Parameters → ℝ) : ℝ :=
  ∫ q in triples, ∫ s in S, f ![q 0, q 1, q 2, s]

noncomputable def displayedIntegral (γ : ℝ → Space) : ℝ :=
  (∫ q in quadruples, wedgeCoeff (chord γ 0 2) (chord γ 3 1) q) +
  (1 / 2) * tripleIntegral (Set.Ioo 0 1)
    (wedgeCoeff (chord γ 0 1) (shiftedChord γ 1 2 0 1)) +
  (1 / 2) * tripleIntegral (Set.Ioo 0 1)
    (wedgeCoeff (chord γ 1 2) (shiftedChord γ 0 1 1 2)) +
  (1 / 2) * tripleIntegral (Set.Iio 0 ∪ Set.Ioi 1)
    (wedgeCoeff (chord γ 2 0) (shiftedChord γ 0 1 2 0))

/-- The determinant with the three displayed vectors in its rows. -/
noncomputable def tripleProduct (a u v : Space) : ℝ :=
  Matrix.det (Matrix.of ![a, u, v])

noncomputable def kernel (a u v : Space) : ℝ :=
  tripleProduct a u v / radius a ^ 3

noncomputable def coordinates4 (γ : ℝ → Space) (q : Parameters) : ℝ :=
  kernel (γ (q 2) - γ (q 0)) (deriv γ (q 2)) (deriv γ (q 0)) *
  kernel (γ (q 3) - γ (q 1)) (deriv γ (q 3)) (deriv γ (q 1))

noncomputable def coordinates31 (γ : ℝ → Space) (q : Parameters) : ℝ :=
  let A := γ (q 0) - γ (q 1)
  let B := γ (q 1) - γ (q 2)
  kernel A (deriv γ (q 0)) (deriv γ (q 1)) *
    (tripleProduct B (deriv γ (q 2)) A /
      radius (B + q 3 • A) ^ 3)

noncomputable def coordinates32 (γ : ℝ → Space) (q : Parameters) : ℝ :=
  let A := γ (q 0) - γ (q 1)
  let B := γ (q 1) - γ (q 2)
  kernel B (deriv γ (q 2)) (deriv γ (q 1)) *
    (tripleProduct A (deriv γ (q 0)) B /
      radius (A + q 3 • B) ^ 3)

noncomputable def coordinates33 (γ : ℝ → Space) (q : Parameters) : ℝ :=
  let A := γ (q 0) - γ (q 1)
  let C := γ (q 2) - γ (q 0)
  kernel C (deriv γ (q 2)) (deriv γ (q 0)) *
    (tripleProduct A (deriv γ (q 1)) C /
      radius (A + q 3 • C) ^ 3)

theorem main : ∀ γ : ℝ → Space, SmoothKnot γ →
    displayedIntegral γ =
      (∫ q in quadruples, coordinates4 γ q) +
      (1 / 2) * tripleIntegral (Set.Ioo 0 1) (coordinates31 γ) +
      (1 / 2) * tripleIntegral (Set.Ioo 0 1) (coordinates32 γ) +
      (1 / 2) * tripleIntegral (Set.Iio 0 ∪ Set.Ioi 1) (coordinates33 γ) := by
  sorry

end OMA.S_mo_478013
