import Mathlib

/-!
# Bounding an integral by total variation

Source: https://mathoverflow.net/questions/425441

For a positive dimension `n`, a compactly supported real function `f ∈ L∞(ℝⁿ)`,
and `g ∈ BV(ℝⁿ; ℝⁿ)`, consider the signed Lebesgue integral of
`f(x) f(y) ⟪g(x) - g(y), x - y⟫ / ‖x - y‖^(n+2)` over
`ε ≤ ‖x - y‖ ≤ 1/2`. The displayed bound asks whether this is at most
a constant times `TV(g)`. Here the constant may depend on `n` and on the fixed
`f`, and must work for every positive cutoff `ε` and every such `g`.
The post also asks about allowing cutoff dependence.

Functions are represented by actual functions on Euclidean space. Compact support
is expressed for the chosen representative. Total variation is the supremum of the
distributional divergence pairing over smooth, compactly supported matrix fields
with pointwise Frobenius norm at most one. BV requires integrability and finite
total variation, as in the post. Cutoffs above (1/2) give an empty integration
region. The denominator is nonzero everywhere on the region for positive cutoffs.
-/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace OMA.S_mo_425441

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Smooth matrix fields with compact support and pointwise Frobenius norm at most one. -/
def TestField {n : ℕ} (φ : Fin n → Fin n → Space n → ℝ) : Prop :=
  (∀ i j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ i j) ∧ HasCompactSupport (φ i j)) ∧
  ∀ x, (∑ i, ∑ j, φ i j x ^ 2) ≤ 1

/-- Distributional total variation. Taking the supremum in the extended
nonnegative reals makes finiteness an explicit condition. -/
noncomputable def totalVariation {n : ℕ} (g : Space n → Space n) : ℝ≥0∞ :=
  ⨆ φ : {φ : Fin n → Fin n → Space n → ℝ // TestField φ},
    ENNReal.ofReal
      (∫ x, ∑ i, g x i * ∑ j, fderiv ℝ (φ.val i j) x (PiLp.single 2 j 1))

def IsBV {n : ℕ} (g : Space n → Space n) : Prop :=
  Integrable g ∧ totalVariation g < ∞

noncomputable def kernel {n : ℕ} (f : Space n → ℝ) (g : Space n → Space n)
    (ε : ℝ) (x y : Space n) : ℝ :=
  if ε ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ 1 / 2 then
    f x * f y * ⟪g x - g y, x - y⟫_ℝ / ‖x - y‖ ^ (n + 2)
  else 0

noncomputable def truncatedIntegral {n : ℕ} (f : Space n → ℝ) (g : Space n → Space n)
    (ε : ℝ) : ℝ :=
  ∫ x, ∫ y, kernel f g ε x y

theorem main :
    ∀ n : ℕ, 0 < n → ∀ f : Space n → ℝ,
      MemLp f ∞ volume → HasCompactSupport f →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ g : Space n → Space n, IsBV g →
        truncatedIntegral f g ε ≤ C * (totalVariation g).toReal := by
  sorry

end OMA.S_mo_425441
