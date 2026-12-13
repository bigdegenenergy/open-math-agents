import Mathlib

/-!
# Commutative spectral triples as algebras of functions

Source: https://mathoverflow.net/questions/191724

We formalize the first structural question, which asks whether the algebra of every
commutative spectral triple embeds into the continuous functions on a compact space.

In the unital convention, identify the algebra of the triple with its faithful
representation as a commutative unital complex star subalgebra of the bounded
operators on a complex Hilbert space. Its operator-norm closure is isometrically
star isomorphic to the algebra of continuous complex-valued functions on some
compact Hausdorff space. The restriction to the original algebra is an isometric
unital star algebra embedding with dense range.

The statement holds for every such represented algebra, so it requires no
conditions on the Dirac operator.
-/

namespace OMA.S_mo_191724

/-- The operator-norm closure of the represented algebra. -/
noncomputable def representedClosure {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : StarSubalgebra ℂ (H →L[ℂ] H)) :
    StarSubalgebra ℂ (H →L[ℂ] H) :=
  A.topologicalClosure

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A : StarSubalgebra ℂ (H →L[ℂ] H)), (∀ a b : A, a * b = b * a) →
    ∃ (X : Type) (t : TopologicalSpace X) (c : @CompactSpace X t) (h : @T2Space X t),
      letI : TopologicalSpace X := t
      letI : CompactSpace X := c
      letI : T2Space X := h
      ∃ e : representedClosure A ≃⋆ₐ[ℂ] C(X, ℂ),
        Isometry e ∧
          DenseRange (e ∘ StarSubalgebra.inclusion (A.le_topologicalClosure)) := by
  sorry

end OMA.S_mo_191724
