import OMAStatements.S_mo_245071
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

open OMA.S_mo_245071

namespace OMA.P_mo_245071

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def pairEquiv : PairExt K ≃ QuadraticAlgebra K (-1) 0 where
  toFun z := ⟨z.re, z.im⟩
  invFun z := ⟨z.re, z.im⟩

theorem squareCoords (h : ∀ t : K, 0 ≤ t → ∃ s : K, s * s = t)
    (a b : K) : ∃ u v : K, u * u - v * v = a ∧ u * v + v * u = b := by
  by_cases hb : b = 0
  · subst b
    by_cases ha : 0 ≤ a
    · obtain ⟨u, hu⟩ := h a ha
      exact ⟨u, 0, by simpa using hu, by simp⟩
    · obtain ⟨v, hv⟩ := h (-a) (by linarith)
      exact ⟨0, v, by simp [hv], by simp⟩
  · obtain ⟨r, hr⟩ := h (a * a + b * b) (add_nonneg (mul_self_nonneg a) (mul_self_nonneg b))
    let d := |r|
    have hd0 : 0 ≤ d := abs_nonneg _
    have hd : d * d = a * a + b * b := by
      dsimp [d]
      rw [← abs_mul, abs_of_nonneg (mul_self_nonneg r), hr]
    have hprod : (d + a) * (d - a) = b * b := by nlinarith only [hd]
    have hp : 0 < d + a := by
      by_contra! hn
      have hm : 0 ≤ d - a := by linarith
      have hz := mul_nonpos_of_nonpos_of_nonneg hn hm
      rw [hprod] at hz
      exact (not_lt_of_ge hz) (mul_self_pos.mpr hb)
    obtain ⟨u, hu⟩ := h ((d + a) / 2) (by positivity)
    have hu0 : u ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hu
      linarith
    let v := b / (2 * u)
    have hcross : u * v + v * u = b := by
      dsimp [v]
      field_simp
      <;> ring
    have hv : v * v = (d - a) / 2 := by
      dsimp [v]
      have hden : (2 : K) * u ≠ 0 := mul_ne_zero (by norm_num) hu0
      rw [div_mul_div_comm]
      apply (div_eq_iff (mul_ne_zero hden hden)).2
      calc
        b * b = (d + a) * (d - a) := hprod.symm
        _ = (d - a) / 2 * ((2 * u) * (2 * u)) := by
          calc
            (d + a) * (d - a) = (2 * (u * u)) * (d - a) := by rw [hu]; ring
            _ = _ := by ring
    exact ⟨u, v, by linarith, hcross⟩

end OMA.P_mo_245071

open OMA.P_mo_245071

theorem OMA.solution : type_of% @OMA.S_mo_245071.main := by
  intro K _ _ _
  letI : Fact (∀ r : K, r ^ 2 ≠ (-1 : K) + (0 : K) * r) := ⟨by
    intro r hr
    nlinarith only [sq_nonneg r, hr]⟩
  letI : Field (PairExt K) := (pairEquiv (K := K)).field
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro z w
    exact ⟨rfl, by
      change (⟨z.re * w.re + -1 * z.im * w.im,
        z.re * w.im + z.im * w.re + 0 * z.im * w.im⟩ : PairExt K) = _
      simp [sub_eq_add_neg, neg_mul]⟩
  · change (⟨0 * 0 + -1 * 1 * 1, 0 * 1 + 1 * 0 + 0 * 1 * 1⟩ : PairExt K) =
      ⟨-(1 : K), -(0 : K)⟩
    simp
  · intro h z
    obtain ⟨u, v, hre, him⟩ := squareCoords h z.re z.im
    refine ⟨⟨u, v⟩, ?_⟩
    change (⟨u * u + -1 * v * v, u * v + v * u + 0 * v * v⟩ : PairExt K) = z
    simpa [neg_mul, ← sub_eq_add_neg, hre, him] using (show (⟨z.re, z.im⟩ : PairExt K) = z from rfl)
