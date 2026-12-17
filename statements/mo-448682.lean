import Mathlib

/-!
Source: https://mathoverflow.net/questions/448682

The question asks where the argument identifying the free-monoid log chart
with the moduli of curves in a fixed zero-dimensional stratum goes wrong.
We use its permitted case of a log point over a field `k`.

The chart is `Spec(k[P])`, where `P` is the free commutative monoid on
the `n` nodes and `k[P]` is the polynomial ring in their coordinates.
The fixed stratum is the origin in these chart coordinates. A length map
`P → M` to the global log monoid gives a unique underlying `k`-point of
the chart. That point factors through the origin exactly when the structure
map `M → k` sends each chosen length to zero. If there is a node, some
length map gives a point outside the origin. Thus the unrestricted chart
Hom formula used in the question also counts maps outside the fixed stratum.
-/

namespace OMA.S_mo_448682

abbrev NodeMonoid (n : ℕ) := Multiplicative (Fin n →₀ ℕ)

noncomputable def nodeGenerator {n : ℕ} (i : Fin n) : NodeMonoid n :=
  Multiplicative.ofAdd (Finsupp.single i 1)

/-- The structure map of a log point identifies its elements over units with the units of the field. -/
def IsLogPoint {k M : Type} [Field k] [CommMonoid M] (α : M →* k) : Prop :=
  Function.Bijective (fun m : {m : M // IsUnit (α m)} =>
    (⟨α m, m.property⟩ : {x : k // IsUnit x}))

/-- Compatibility of a field-valued point of the affine chart with its map on log generators. -/
def Compatible {k M : Type} [Field k] [CommMonoid M] {n : ℕ}
    (α : M →* k) (lengths : NodeMonoid n →* M)
    (f : MvPolynomial (Fin n) k →ₐ[k] k) : Prop :=
  ∀ i, f (MvPolynomial.X i) = α (lengths (nodeGenerator i))

noncomputable def origin (k : Type) [Field k] (n : ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] k :=
  MvPolynomial.aeval (fun _ : Fin n => (0 : k))

theorem main :
    ∀ (k M : Type) [Field k] [CommMonoid M] (α : M →* k), IsLogPoint α →
    ∀ n : ℕ,
    (∀ lengths : NodeMonoid n →* M, ∃! f, Compatible α lengths f) ∧
    (∀ (lengths : NodeMonoid n →* M) (f : MvPolynomial (Fin n) k →ₐ[k] k),
      Compatible α lengths f → (f = origin k n ↔
        ∀ i : Fin n, α (lengths (nodeGenerator i)) = 0)) ∧
    (0 < n → ∃ (lengths : NodeMonoid n →* M) (f : MvPolynomial (Fin n) k →ₐ[k] k),
      Compatible α lengths f ∧ f ≠ origin k n) := by
  sorry

end OMA.S_mo_448682
