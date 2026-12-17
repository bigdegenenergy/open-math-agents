import Mathlib

/-!
# Fiber bundle with a perfect bilinear map

Source: https://mathoverflow.net/questions/207544

For a double cover of Riemann surfaces with involution `σ` and an `SLₙ`-bundle `E`,
the question asks whether a perfect `𝒪_Y`-bilinear pairing on `π_*E` with values in
`π_*𝒪_X` is equivalent to a perfect bilinear form on `E`. It imposes
`ψ(av,w) = ψ(v,σ(a)w)` and `ψ(v,w) = σ(ψ(w,v))`, and asks for a
description in terms of the transition functions.

We use the meaning of perfection specified in Matthias Wendt's comment:
the adjoint to the pairing is an isomorphism into the full linear Hom over
the base ring. At any unramified point choose frames over both sheets.
Here `R` is the base stalk, `A` is the pushforward algebra stalk (free of
rank two over `R`), and the pushforward bundle stalk is `Aⁿ`. A perfect
sheaf pairing would give a perfect pairing on this stalk. Its adjoint
would identify modules of respective ranks `2n` and `4n`, so it cannot
exist for positive `n`. The ordinary dot product on the trivial
`SLₙ`-bundle is perfect over `𝒪_X`, giving a counterexample to equivalence.

On an overlap, let `G` convert column vectors in the second frame to
column vectors in the first. The two local pairing expressions must
satisfy `q(v,w) = p(Gv,Gw)`. This rule preserves both displayed
identities, and there are no transition functions that can make the
resulting pairing perfect in the specified sense.
-/

namespace OMA.S_mo_207544

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ}

abbrev PushforwardPairing (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    (n : ℕ) := (Fin n → A) →ₗ[R] (Fin n → A) →ₗ[R] A

def Compatible (σ : A ≃ₐ[R] A) (p : PushforwardPairing R A n) : Prop :=
  (∀ (a : A) v w, p (a • v) w = p v (σ a • w)) ∧
    (∀ v w, p v w = σ (p w v))

def changeFrame (G : Matrix.SpecialLinearGroup (Fin n) A)
    (p : PushforwardPairing R A n) : PushforwardPairing R A n :=
  let g := (G.toLin'.restrictScalars R).toLinearMap
  (p.compl₂ g).comp g

theorem main : ∀ [Nontrivial R], (A ≃ₗ[R] (Fin 2 → R)) → 0 < n →
    ∀ σ : A ≃ₐ[R] A, Function.Involutive σ →
    (¬ ∃ p : PushforwardPairing R A n, Compatible σ p ∧ Function.Bijective p) ∧
    (∃ p : (Fin n → A) →ₗ[A] (Fin n → A) →ₗ[A] A, Function.Bijective p) ∧
    (∀ G (p q : PushforwardPairing R A n),
      (q = changeFrame G p ↔ ∀ v w, q v w = p (G.toLin' v) (G.toLin' w)) ∧
      (Compatible σ (changeFrame G p) ↔ Compatible σ p)) := by
  sorry

end OMA.S_mo_207544
