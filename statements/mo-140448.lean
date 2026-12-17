import Mathlib

/-!
# Plane trees with a given passport and the mirror of the first pictured tree

Source: https://mathoverflow.net/questions/140448

Question 3 asks whether all bicolored plane trees of a given passport can be
drawn from the passport and why the first tree shown for
`[3,3,1,1; 2,2,2,1,1; 8]` does not need a separate mirror image.

Use the monodromy description from the question. On the edges, a cycle of the
black or white permutation lists the incident edges in counterclockwise order
at a vertex of that color. A fixed point represents a leaf. A single cycle of
the product gives one face and ensures connectedness. In genus zero the total
number of black and white cycles is then the number of edges plus one, by
Euler's formula. The cycle of the inverse product has the same length.

The claims are that a finite enumeration from the passport gives exactly the
edge-labeled realizations (equal trees can occur with different labels), and
that the first pictured tree has the stated passport and is isomorphic to
its mirror by an edge relabeling preserving the colors. Reflection reverses
both cyclic orders. The other questions concern drawing software and style.
-/

namespace OMA.S_mo_140448

abbrev RotationPair (n : ℕ) := Equiv.Perm (Fin n) × Equiv.Perm (Fin n)

/-- The two vertex degree multisets include fixed points. The product has one
cycle of length `n`, and the cycle counts give the Euler relation for a tree. -/
def HasPassport {n : ℕ} (black white : Multiset ℕ) (p : RotationPair n) : Prop :=
  p.1.partition.parts = black ∧
  p.2.partition.parts = white ∧
  (p.1 * p.2).partition.parts = {n} ∧
  black.card + white.card = n + 1

/-- Number the first pictured tree's edges as follows: upper and lower left
arms (0, 1), the two central edges from left to right (2, 3), the two
upper right edges from inside to outside (4, 5), and the two lower right edges
from inside to outside (6, 7). -/
def firstTree : RotationPair 8 :=
  (List.formPerm [2, 0, 1] * List.formPerm [4, 3, 6],
    Equiv.swap 2 3 * Equiv.swap 4 5 * Equiv.swap 6 7)

theorem main :
    (∃ enumerate : (n : ℕ) → Multiset ℕ → Multiset ℕ → Finset (RotationPair n),
      ∀ n black white p, p ∈ enumerate n black white ↔ HasPassport black white p) ∧
    HasPassport ([3, 3, 1, 1] : Multiset ℕ) ([2, 2, 2, 1, 1] : Multiset ℕ) firstTree ∧
    (∃ relabel : Equiv.Perm (Fin 8),
      relabel * firstTree.1 * relabel⁻¹ = firstTree.1⁻¹ ∧
      relabel * firstTree.2 * relabel⁻¹ = firstTree.2⁻¹) := by
  sorry

end OMA.S_mo_140448
