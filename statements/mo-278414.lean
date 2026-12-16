import Mathlib

/-!
# Relation between elliptic curves and hypergeometric functions

Source: https://mathoverflow.net/questions/278414

For the real-root elliptic curve `y² = (x - e₁)(x - e₂)(x - e₃)`, with
`e₁ > e₂ > e₃`, can the ordered roots be recovered from the three
Gauss hypergeometric parameters `a,b,c` of the period formulas?

Use the Legendre parameter `z = (e₂ - e₃)/(e₁ - e₃)` and the differential
`dx/(2y)`. Choose the signs so the real and imaginary periods have
positive real and imaginary components, respectively. In the usual pair
of formulas the first argument is `z`, the second is `1-z`, and the
common real factor is `π/√(e₁ - e₃)`.

Put `d = e₁ - e₃`. The substitution `x = e₃ + (e₂ - e₃)t`
in the real period integral gives the Euler integrand
`1/√(d t(1-t)(1-zt))` on `0 < t < 1`. On the second branch
interval use `x = e₁ - (e₁ - e₂)t`, which gives the corresponding
integrand with `1-z` in place of `z` and the imaginary factor.
The Euler integral at `a = b = 1/2, c = 1` gives the formulas below.
Any recovery function for the source question must work for this pair of formulas.
See https://dlmf.nist.gov/15.6.E1 and https://dlmf.nist.gov/19.5.E1.
-/

namespace OMA.S_mo_278414

/-- Ordered real roots of the monic cubic defining the curve. -/
structure Roots where
  e₁ : ℝ
  e₂ : ℝ
  e₃ : ℝ
  upper : e₂ < e₁
  lower : e₃ < e₂

/-- The two expressions with parameters `a,b,c` in the Legendre period formulas.
The root ordering puts both series arguments in `(0,1)`. -/
noncomputable def periodExpressions (r : Roots) (a b c : ℂ) : ℂ × ℂ :=
  let z := (r.e₂ - r.e₃) / (r.e₁ - r.e₃)
  let scale : ℂ := ↑(Real.pi / Real.sqrt (r.e₁ - r.e₃))
  (scale * ordinaryHypergeometric a b c (z : ℂ),
    Complex.I * scale * ordinaryHypergeometric a b c ((1 - z : ℝ) : ℂ))

/-- The standard real and dual periods of the curve. -/
noncomputable def periods (r : Roots) : ℂ × ℂ :=
  periodExpressions r (1 / 2) (1 / 2) 1

/-- Can a single function recover the ordered roots using only the three
hypergeometric parameters, whenever those parameters represent both periods? -/
theorem main :
    ∃ recover : ℂ → ℂ → ℂ → Roots,
      ∀ (a b c : ℂ) (r : Roots),
        (∀ n : ℕ, c ≠ -(n : ℂ)) →
        periodExpressions r a b c = periods r →
        recover a b c = r := by
  sorry

end OMA.S_mo_278414
