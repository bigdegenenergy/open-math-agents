import OMAStatements.S_mo_133947
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic

open OMA.S_mo_133947
open Polynomial

namespace OMA.P_mo_133947

lemma rational_zero {K : Type} [Field K] {p : ℕ} [CharP K p]
    (hp : 2 < p) (x y : RatFunc K)
    (h : y ^ p = x - RatFunc.X * x ^ p) : x = 0 ∧ y = 0 := by
  let f := algebraMap (Polynomial K) (RatFunc K)
  let a := x.num
  let b := x.denom
  let c := y.num
  let d := y.denom
  have hb : f b ≠ 0 := RatFunc.algebraMap_ne_zero x.denom_ne_zero
  have hd : f d ≠ 0 := RatFunc.algebraMap_ne_zero y.denom_ne_zero
  have hx : x * f b = f a := (eq_div_iff hb).mp x.num_div_denom.symm
  have hy : y * f d = f c := (eq_div_iff hd).mp y.num_div_denom.symm
  have hbpow : f b ^ p = f b * f b ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega]
    rw [pow_succ']
  have hclear : c ^ p * b ^ p = (a * b ^ (p - 1) - X * a ^ p) * d ^ p := by
    apply RatFunc.algebraMap_injective
    change f _ = f _
    simp only [map_mul, map_pow, map_sub]
    rw [show f X = RatFunc.X from RatFunc.algebraMap_X, ← hx, ← hy, mul_pow]
    calc
      y ^ p * f d ^ p * f b ^ p =
          (x - RatFunc.X * x ^ p) * f b ^ p * f d ^ p := by rw [h]; ring
      _ = (x * f b * f b ^ (p - 1) - RatFunc.X * (x * f b) ^ p) * f d ^ p := by
        rw [sub_mul, mul_pow]
        congr 1
        congr 1
        · rw [hbpow]; ring
        · ring
  have deriv_pow (q : Polynomial K) : derivative (q ^ p) = 0 := by
    simp [derivative_pow, CharP.cast_eq_zero K p]
  have hderiv := congrArg derivative hclear
  simp only [derivative_mul, derivative_sub, deriv_pow, derivative_X, zero_mul, mul_zero,
    zero_add, add_zero, one_mul] at hderiv
  have hdiff : derivative (a * b ^ (p - 1)) = a ^ p := by
    rw [derivative_mul]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hderiv.symm).resolve_right
      (pow_ne_zero _ y.denom_ne_zero))
  have hdvd : b ∣ a ^ p := by
    rw [← hdiff]
    apply (dvd_pow_self b (show p - 1 - 1 ≠ 0 by omega)).trans
    apply pow_sub_one_dvd_derivative_of_pow_dvd
    exact dvd_mul_left _ _
  have hb1 : b = 1 := x.monic_denom.eq_one_of_isUnit
    ((x.isCoprime_num_denom.symm.pow_right).isUnit_of_dvd hdvd)
  have hdiff' : derivative a = a ^ p := by simpa [hb1] using hdiff
  have ha : a = 0 := by
    by_contra ha
    have hdiv : a ∣ derivative a := by
      rw [hdiff']
      exact dvd_pow_self a (by omega)
    exact (pow_ne_zero p ha) (hdiff' ▸
      eq_zero_of_dvd_of_degree_lt hdiv (degree_derivative_lt ha))
  have hx0 : x = 0 := RatFunc.num_eq_zero_iff.mp ha
  refine ⟨hx0, ?_⟩
  have hy0 : y ^ p = 0 := by simpa [hx0, zero_pow (show p ≠ 0 by omega)] using h
  exact (pow_eq_zero_iff'.mp hy0).1

end OMA.P_mo_133947

theorem OMA.solution : type_of% @OMA.S_mo_133947.main := by
  intro K _ p _ _ hp
  refine ⟨fun x y h => OMA.P_mo_133947.rational_zero hp x y h, ?_⟩
  intro L _ _ α hα
  letI : CharP (RatFunc K) p := charP_of_injective_algebraMap' K p
  letI : CharP L p := charP_of_injective_algebraMap' (RatFunc K) p
  have power (q : {q : L × L // q.2 ^ p = q.1 -
      algebraMap (RatFunc K) L RatFunc.X * q.1 ^ p}) :
      (q.val.2 + α * q.val.1) ^ p = q.val.1 := by
    rw [add_pow_char _ _ p, mul_pow, hα, q.property]
    ring
  refine ⟨{
    toFun := fun u => ⟨(u ^ p, u - α * u ^ p), ?_⟩
    invFun := fun q => q.val.2 + α * q.val.1
    left_inv := ?_
    right_inv := ?_ }⟩
  · change (u - α * u ^ p) ^ p = _
    rw [sub_pow_char, mul_pow, hα]
  · intro u
    change u - α * u ^ p + α * u ^ p = u
    ring
  · intro q
    apply Subtype.ext
    change ((q.val.2 + α * q.val.1) ^ p,
      q.val.2 + α * q.val.1 - α * (q.val.2 + α * q.val.1) ^ p) = q.val
    rw [power]
    simp
