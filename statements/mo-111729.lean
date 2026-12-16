import Mathlib

/-!
# High-order perturbations of determinantal ideals

Source: https://mathoverflow.net/questions/111729

We formalize the general sufficiency question about high-order perturbations. Let
`(R, m)` be a complete local algebra over a characteristic-zero field `K`. Let
`A` be an `r × c` matrix and let `1 ≤ t ≤ min r c`. The ideal of its
`t × t` minors has expected codimension when its height is
`(r - t + 1) (c - t + 1)`. If it has this height, does there exist an integer
`N ≥ 0`, depending on `A` and `t`, such that for every matrix `B` with
entries in `m^N`, the quotient of `R[ε]/(ε²)` by the corresponding minors
of `A + εB` is flat over `K[ε]/(ε²)`?

The minor size specifies the Fitting ideal directly. The square-zero parameter
implements the first-order deformation in the question.
-/

namespace OMA.S_mo_111729

noncomputable def minors {R : Type} [CommRing R] {r c : ℕ} (t : ℕ)
    (A : Matrix (Fin r) (Fin c) R) : Ideal R :=
  Ideal.span {d | ∃ (i : Fin t ↪ Fin r) (j : Fin t ↪ Fin c),
    (A.submatrix i j).det = d}

def dualBase (K R : Type) [Field K] [CommRing R] [Algebra K R] :
    DualNumber K →+* DualNumber R where
  toFun x := ⟨algebraMap K R x.fst, algebraMap K R x.snd⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add (algebraMap K R) x.fst y.fst
    · exact map_add (algebraMap K R) x.snd y.snd
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul (algebraMap K R) x.fst y.fst
    · change algebraMap K R (x.fst * y.snd + x.snd * y.fst) =
        algebraMap K R x.fst * algebraMap K R y.snd +
          algebraMap K R x.snd * algebraMap K R y.fst
      simp only [map_add, map_mul]

def deformation {R : Type} [CommRing R] {r c : ℕ}
    (A B : Matrix (Fin r) (Fin c) R) : Matrix (Fin r) (Fin c) (DualNumber R) :=
  fun i j => ⟨A i j, B i j⟩

def flatDeformation {K R : Type} [Field K] [CommRing R] [Algebra K R] {r c : ℕ}
    (t : ℕ) (A B : Matrix (Fin r) (Fin c) R) : Prop :=
  let J := minors t (deformation A B)
  letI : Algebra (DualNumber K) (DualNumber R ⧸ J) :=
    ((Ideal.Quotient.mk J).comp (dualBase K R)).toAlgebra
  Module.Flat (DualNumber K) (DualNumber R ⧸ J)

theorem main :
    ∀ (K R : Type) [Field K] [CharZero K] [CommRing R] [Algebra K R]
    [IsLocalRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (r c t : ℕ) (ht : 0 < t) (hr : t ≤ r) (hc : t ≤ c)
    (A : Matrix (Fin r) (Fin c) R),
    (minors t A).height = ((r - t + 1) * (c - t + 1) : ℕ) →
    ∃ N : ℕ, ∀ B : Matrix (Fin r) (Fin c) R,
      (∀ i j, B i j ∈ IsLocalRing.maximalIdeal R ^ N) → flatDeformation (K := K) t A B := by
  sorry

end OMA.S_mo_111729
