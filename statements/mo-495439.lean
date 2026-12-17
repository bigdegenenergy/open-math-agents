import Mathlib

/-!
# The mixed second-order structure function of a type-1 G-structure

Source: https://mathoverflow.net/questions/495439

Question 2 asks whether the intrinsic mixed term [S] always vanishes for the normalization
by a fixed complement C from the question. We state this assertion for type 1, the case
in which the question defines S by the second structure equation. In type 1 the first
prolongation is zero, so the mixed term itself is its intrinsic class.

Here is the pointwise description of the claim. Use a faithful matrix representation
of the real Lie algebra g on V = ℝⁿ. Write δb(u,v) = b(u)v - b(v)u for the first Spencer
map. Type 1 means δ is injective. The complement C is taken inside the alternating
bilinear maps from V × V to V. For each normalized torsion c in C and each A in g,
the mixed term S(A,-) is the unique b such that A·c - δb belongs to C, where
(A·c)(u,v) = A(c(u,v)) - c(Au,v) - c(u,Av). The claim is that this b is always zero.

Indeed, the first structure equation is dθ = c(θ,θ) - ω ∧ θ. Taking its Lie derivative
along the vertical fundamental field A_* and using the mixed second structure equation
gives A_*c = -A·c + δ(S(A,-)). Since c stays in the fixed subspace C, so does A_*c.
Thus the equation defining b here uses precisely the normalization of the question.
There is no restriction on the value c at one frame. Locally on V, the coframe
αₓ(v) = v + c(x,v)/2 has α₀ = id and dα₀ = c. Its dual frame generates a local
G-structure, and at the origin its section tangent is already C-normalized.
-/

namespace OMA.S_mo_495439

abbrev Coord (n : ℕ) := Fin n → ℝ
abbrev Endomorphism (n : ℕ) := Coord n →ₗ[ℝ] Coord n
abbrev TorsionSpace (n : ℕ) := Coord n →ₗ[ℝ] Endomorphism n

/-- Alternating V-valued bilinear forms. -/
def alternatingSpace (n : ℕ) : Submodule ℝ (TorsionSpace n) where
  carrier := {t | ∀ u, t u u = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change ∀ u, a u u = 0 at ha
    change ∀ u, b u u = 0 at hb
    change ∀ u, (a + b) u u = 0
    intro u
    simp [ha u, hb u]
  smul_mem' := by
    intro r a ha
    change ∀ u, a u u = 0 at ha
    change ∀ u, (r • a) u u = 0
    intro u
    simp [ha u]

/-- The image is a matrix Lie algebra when it is closed under commutators. -/
def ClosedUnderBracket {m n : ℕ} (ρ : Coord m →ₗ[ℝ] Endomorphism n) : Prop :=
  ∀ a b, ∃ z, ρ z = (ρ a).comp (ρ b) - (ρ b).comp (ρ a)

/-- First Spencer differential, using the given representation to evaluate g on V. -/
def spencer {m n : ℕ} (ρ : Coord m →ₗ[ℝ] Endomorphism n)
    (b : Coord n →ₗ[ℝ] Coord m) : TorsionSpace n :=
  ρ.comp b - (ρ.comp b).flip

/-- Infinitesimal action of a matrix on torsion tensors. -/
def torsionAction {n : ℕ} (A : Endomorphism n) (c : TorsionSpace n) : TorsionSpace n :=
  c.compr₂ₛₗ A - c.comp A - c.compl₂ A

/-- A complement to the Spencer image in the alternating space, in the type-1 case.
Existence and uniqueness are stated for the Spencer preimage of the image component. -/
def IsNormalization {m n : ℕ} (ρ : Coord m →ₗ[ℝ] Endomorphism n)
    (C : Submodule ℝ (TorsionSpace n)) : Prop :=
  C ≤ alternatingSpace n ∧
    ∀ t ∈ alternatingSpace n, ∃! b : Coord n →ₗ[ℝ] Coord m, t - spencer ρ b ∈ C

theorem main :
    ∀ (m n : ℕ) (ρ : Coord m →ₗ[ℝ] Endomorphism n),
      Function.Injective ρ → ClosedUnderBracket ρ → Function.Injective (spencer ρ) →
      ∀ C : Submodule ℝ (TorsionSpace n), IsNormalization ρ C →
      ∀ (c : TorsionSpace n), c ∈ C → ∀ (a : Coord m) (b : Coord n →ₗ[ℝ] Coord m),
        torsionAction (ρ a) c - spencer ρ b ∈ C → b = 0 := by
  sorry

end OMA.S_mo_495439
