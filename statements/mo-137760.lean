import Mathlib

/-!
# The Young diagram equality in the MathOverflow post

Source: https://mathoverflow.net/questions/137760/the-integral-trick-and-an-equality-in-nakajimas-lecture

Part (2) gives an exponential identity for the boxes of a nonempty Young diagram.
Write `ν_β` for the length of row `β` and `ν'_α` for the length of column `α`.
In the one-based coordinates of the post, the weight of box `(α, β)` is
`φ(α, β) = (α - 1) E₁ + (β - 1) E₂`, and `φᵢⱼ = φᵢ - φⱼ`.
The left side sums
`exp(φᵢⱼ) + exp(φᵢⱼ + E₁ + E₂) - exp(φᵢⱼ - E₁) - exp(φᵢⱼ - E₂)`
over all ordered pairs of boxes, including the diagonal. It then subtracts
the sum of `exp(-φᵢ) + exp(φᵢ + E₁ + E₂)` over the boxes.
The right side is the negative sum of the two hook-weight exponentials per box,
with the overall minus sign applied to both terms as in the cited MNS formula.

The displayed minus shifts in the double sum are transcribed from MathOverflow.
Equation (6.10) of https://arxiv.org/pdf/hep-th/9803265 has plus shifts there.
Part (1) asks about a residue method for an integral with an unspecified contour.

Mathlib stores a box as the zero-based pair `(β - 1, α - 1)`, with the row first.
Parameters and all exponent arithmetic are complex, including the subtractions.
-/

namespace OMA.S_mo_137760

/-- Weight of a box in zero-based row and column coordinates. -/
def boxWeight (E₁ E₂ : ℂ) (c : ℕ × ℕ) : ℂ :=
  (c.2 : ℂ) * E₁ + (c.1 : ℂ) * E₂

/-- Arm length of a box, expressed in the field of the exponential weights. -/
def arm (D : YoungDiagram) (c : ℕ × ℕ) : ℂ :=
  (D.rowLen c.1 : ℂ) - (c.2 : ℂ) - 1

/-- Leg length of a box, expressed in the field of the exponential weights. -/
def leg (D : YoungDiagram) (c : ℕ × ℕ) : ℂ :=
  (D.colLen c.2 : ℂ) - (c.1 : ℂ) - 1

theorem main :
    ∀ (D : YoungDiagram), D.cells.Nonempty → ∀ (E₁ E₂ : ℂ),
      (∑ i ∈ D.cells, ∑ j ∈ D.cells,
        let d := boxWeight E₁ E₂ i - boxWeight E₁ E₂ j
        Complex.exp d + Complex.exp (d + E₁ + E₂) -
          Complex.exp (d - E₁) - Complex.exp (d - E₂)) -
      (∑ i ∈ D.cells,
        (Complex.exp (-boxWeight E₁ E₂ i) + Complex.exp (boxWeight E₁ E₂ i + E₁ + E₂))) =
      -(∑ c ∈ D.cells,
        (Complex.exp ((arm D c + 1) * E₁ - leg D c * E₂) +
          Complex.exp (-(arm D c) * E₁ + (leg D c + 1) * E₂))) := by
  sorry

end OMA.S_mo_137760
