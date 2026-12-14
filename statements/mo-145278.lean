import Mathlib

/-!
# A sixth parametric solvable septic

Source: https://mathoverflow.net/questions/145278
Witness: https://mathoverflow.net/a/255424

The question asks for a further parametric solvable septic, constructed independently
of its five listed families. The answer supplies the Hashimoto–Hoshi polynomial.
Here the parameter is an indeterminate over the rationals. The displayed family is
monic and irreducible of degree seven over the rational function field, and its
splitting field has cyclic Galois group of order seven.
-/

open Polynomial

namespace OMA.S_mo_145278

noncomputable def family {R : Type*} [CommRing R] (a : R) : R[X] :=
  X ^ 7 - C (a ^ 3 + a ^ 2 + 5 * a + 6) * X ^ 6
    + C (3 * (3 * a ^ 3 + 3 * a ^ 2 + 8 * a + 4)) * X ^ 5
    + C (a ^ 7 + a ^ 6 + 9 * a ^ 5 - 5 * a ^ 4 - 15 * a ^ 3 - 22 * a ^ 2 -
        36 * a - 8) * X ^ 4
    - C (a * (a ^ 7 + 5 * a ^ 6 + 12 * a ^ 5 + 24 * a ^ 4 - 6 * a ^ 3 +
        2 * a ^ 2 - 20 * a - 16)) * X ^ 3
    + C (a ^ 2 * (2 * a ^ 6 + 7 * a ^ 5 + 19 * a ^ 4 + 14 * a ^ 3 +
        2 * a ^ 2 + 8 * a - 8)) * X ^ 2
    - C (a ^ 4 * (a ^ 4 + 4 * a ^ 3 + 8 * a ^ 2 + 4)) * X
    + C (a ^ 7)

theorem main :
    let p := family (RatFunc.X : RatFunc ℚ)
    p.Monic ∧ p.natDegree = 7 ∧ Irreducible p ∧ IsCyclic p.Gal ∧ Nat.card p.Gal = 7 := by
  sorry

end OMA.S_mo_145278
