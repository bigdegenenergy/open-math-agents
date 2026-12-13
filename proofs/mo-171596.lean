import OMAStatements.S_mo_171596
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_171596

namespace OMA.P_mo_171596

lemma mk_ne_zero_of_map_ne_zero {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (a b p : A) (ha : f a = 0) (hb : f b = 0)
    (hp : f p ≠ 0) :
    Ideal.Quotient.mk (Ideal.span ({a, b} : Set A)) p ≠ 0 := by
  intro h
  apply hp
  apply (RingHom.mem_ker (f := f)).mp
  apply (Ideal.span_le.mpr ?_ : Ideal.span ({a, b} : Set A) ≤ RingHom.ker f)
    (Ideal.Quotient.eq_zero_iff_mem.mp h)
  intro q hq
  apply (RingHom.mem_ker (f := f)).mpr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl
  · exact ha
  · exact hb

end OMA.P_mo_171596

open OMA.P_mo_171596

theorem OMA.solution : type_of% @OMA.S_mo_171596.main := by
  let X : Polynomial ℤ := Polynomial.X
  let C := Ideal.span ({2 * X, X ^ 4} : Set (Polynomial ℤ))
  let K := Ideal.span ({X ^ 2 + 2 * X, X ^ 4} : Set (Polynomial ℤ))
  let c := Ideal.Quotient.mk C
  let k := Ideal.Quotient.mk K
  let x := c X
  let y := k X
  change x ≠ 0 ∧ (1 + x) ^ 4 = 1 ∧ y ^ 2 = -2 * y ∧
    y ^ 4 = 0 ∧ 8 * y = 0 ∧ 4 * y ≠ 0
  have hc (p : Polynomial ℤ) (hp : p ∈ ({2 * X, X ^ 4} : Set (Polynomial ℤ))) :
      c p = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)
  have hk (p : Polynomial ℤ) (hp : p ∈ ({X ^ 2 + 2 * X, X ^ 4} : Set (Polynomial ℤ))) :
      k p = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)
  have hx2 : 2 * x = 0 := by
    simpa only [map_mul, map_ofNat, x] using hc (2 * X) (by simp)
  have hx4 : x ^ 4 = 0 := by
    exact (c.map_pow X 4).symm.trans (hc (X ^ 4) (by simp))
  have hy2sum : y ^ 2 + 2 * y = 0 := by
    have h := hk (X ^ 2 + 2 * X) (by simp)
    rw [k.map_add, k.map_pow, k.map_mul, map_ofNat] at h
    exact h
  have hy2 : y ^ 2 = -2 * y := by
    linear_combination hy2sum
  have hy4 : y ^ 4 = 0 := by
    exact (k.map_pow X 4).symm.trans (hk (X ^ 4) (by simp))
  refine ⟨?_, ?_, hy2, hy4, ?_, ?_⟩
  · apply mk_ne_zero_of_map_ne_zero
      (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 4)) 2) (2 * X) (X ^ 4) X
    all_goals
      simp only [map_mul, map_pow, map_ofNat, X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      decide
  · linear_combination (2 + 3 * x + 2 * x ^ 2) * hx2 + hx4
  · have h : y ^ 4 = -8 * y := by
      linear_combination (y ^ 2 - 2 * y + 4) * hy2
    linear_combination h - hy4
  · rw [show 4 * y = k (4 * X) by simp only [map_mul, map_ofNat, y]]
    apply mk_ne_zero_of_map_ne_zero
      (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 16)) (-2))
      (X ^ 2 + 2 * X) (X ^ 4) (4 * X)
    all_goals
      simp only [map_add, map_mul, map_pow, map_ofNat, X,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      decide
