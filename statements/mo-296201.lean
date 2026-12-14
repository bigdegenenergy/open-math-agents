import Mathlib

/-!
# The type of the Gibbs state of the Bost–Connes system

Source: https://mathoverflow.net/questions/296201

For inverse temperature `β > 1`, the state
`φβ(a) = Tr(π(a) exp(-β H)) / Tr(exp(-β H))` in the question is a factor state
of type I∞. Its GNS representation is the countable direct sum of copies of `π`.

We work in the concrete image of the representation `π`. Pulling a cyclic vector
representation back along the surjection onto this image preserves both its
vector state and cyclicity. We allow any unital star subalgebra of the operators
on the indicated Hilbert space containing the specified multiplication shifts:
the source image contains these shifts, and its other generators and its time
evolution are unnecessary for the asserted type at `β > 1`.

Coordinate `k : ℕ` labels the source vector `ε_(k+1)`. Accordingly the shift
`π(μ_n)` sends coordinate `k` to `n*k + (n-1)` for positive `n`, and the diagonal
entry of the Gibbs operator there is `(k+1)^(-β)`. The trace is expressed as
the sum of its diagonal entries. The exhibited cyclic vector and its vector
state specify a GNS realization. The von Neumann closure in that realization
is the double commutant, and its identification with all bounded operators
on the infinite-dimensional Hilbert space gives type I∞.
-/

namespace OMA.S_mo_296201

open scoped InnerProductSpace

noncomputable abbrev Hilbert := lp (fun _ : ℕ => ℂ) 2
noncomputable abbrev SumHilbert := lp (fun _ : ℕ => Hilbert) 2
noncomputable abbrev Op := Hilbert →L[ℂ] Hilbert
noncomputable abbrev SumOp := SumHilbert →L[ℂ] SumHilbert

noncomputable def basis (k : ℕ) : Hilbert := lp.single 2 k (1 : ℂ)

noncomputable def weight (β : ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ (-β)

noncomputable def partition (β : ℝ) : ℝ := ∑' k, weight β k

noncomputable def gibbs (β : ℝ) (T : Op) : ℂ :=
  (∑' k, (weight β k : ℂ) * ⟪basis k, T (basis k)⟫_ℂ) / (partition β : ℂ)

theorem main :
    ∀ (β : ℝ), 1 < β → ∀ (M : StarSubalgebra ℂ Op),
    (∀ n : ℕ, 0 < n → ∃ T ∈ M,
      ∀ k : ℕ, T (basis k) = basis (n * k + (n - 1))) →
    ∃ (ρ : M →⋆ₐ[ℂ] SumOp) (Ω : SumHilbert),
      (∀ (T : M) (x : SumHilbert) (k : ℕ), ρ T x k = (T : Op) (x k)) ∧
      ‖Ω‖ = 1 ∧ DenseRange (fun T : M => ρ T Ω) ∧
      (∀ T : M, ⟪Ω, ρ T Ω⟫_ℂ = gibbs β (T : Op)) ∧
      Nonempty (Op ≃⋆ₐ[ℂ] StarSubalgebra.centralizer ℂ
        (StarSubalgebra.centralizer ℂ (Set.range ρ) : Set SumOp)) := by
  sorry

end OMA.S_mo_296201
