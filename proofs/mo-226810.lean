import OMAStatements.S_mo_226810
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.NormNum

open OMA.S_mo_226810

namespace OMA.P_mo_226810

open LaurentPolynomial

lemma unit_monomial {k : Type} [CommRing k] [IsDomain k] (u : (LaurentPolynomial k)ˣ) :
    ∃ a : k, ∃ n : ℤ, (u : LaurentPolynomial k) = C a * T n := by
  obtain ⟨i, p, hp⟩ := exists_T_pow (u : LaurentPolynomial k)
  obtain ⟨j, q, hq⟩ := exists_T_pow ((u⁻¹ : (LaurentPolynomial k)ˣ) : LaurentPolynomial k)
  have hpq : p * q = Polynomial.X ^ (i + j) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hp, hq, Polynomial.toLaurent_X_pow, Nat.cast_add, T_add]
    calc
      _ = ((u : LaurentPolynomial k) * ↑u⁻¹) * (T (i : ℤ) * T (j : ℤ)) := by ac_rfl
      _ = _ := by rw [Units.mul_inv, one_mul]
  obtain ⟨m, _, hm⟩ := (dvd_prime_pow Polynomial.prime_X (i + j)).mp ⟨q, hpq.symm⟩
  obtain ⟨v, hv⟩ := hm.symm
  obtain ⟨a, _, ha⟩ := Polynomial.isUnit_iff.mp v.isUnit
  have hu : T (m : ℤ) * C a = (u : LaurentPolynomial k) * T (i : ℤ) := by
    rw [← Polynomial.toLaurent_X_pow, ← Polynomial.toLaurent_C, ← map_mul, ha, hv, hp]
  refine ⟨a, (m : ℤ) + -(i : ℤ), ?_⟩
  have h := congrArg (fun t : LaurentPolynomial k => t * T (-(i : ℤ))) hu
  change (T (m : ℤ) * C a) * T (-(i : ℤ)) =
    ((u : LaurentPolynomial k) * T (i : ℤ)) * T (-(i : ℤ)) at h
  rw [mul_comm (T (m : ℤ)) (C a), mul_T_assoc, mul_T_assoc, add_neg_cancel, T_zero, mul_one] at h
  exact h.symm

noncomputable def tUnits (k : Type) [CommRing k] : Multiplicative ℤ →* (LaurentPolynomial k)ˣ where
  toFun n := ⟨T n.toAdd, T (-n.toAdd),
    by rw [← T_add, add_neg_cancel, T_zero],
    by rw [← T_add, neg_add_cancel, T_zero]⟩
  map_one' := Units.ext T_zero
  map_mul' _ _ := Units.ext (T_add _ _)

lemma t_zpow (k : Type) [CommRing k] (n : ℤ) :
    ((tUnits k (Multiplicative.ofAdd 1) ^ n : (LaurentPolynomial k)ˣ) :
      LaurentPolynomial k) = T n := by
  rw [← map_zpow]
  change T (n • (1 : ℤ)) = T n
  rw [zsmul_eq_mul, mul_one]
  rfl

noncomputable def evalAlg {k R : Type} [CommRing k] [CommRing R] [Algebra k R] (x : Rˣ) :
    LaurentPolynomial k →ₐ[k] R where
  toRingHom := eval₂ (algebraMap k R) x
  commutes' a := by
    change eval₂ (algebraMap k R) x (C a) = _
    exact eval₂_C _ _ _

lemma char_class (k : Type) [CommRing k] [IsDomain k]
    (ξ : ∀ (R : Type) [CommRing R] [Algebra k R], Rˣ →* Rˣ) (h : IsAlgChar k ξ) :
    ∃! n : ℤ, ∀ (R : Type) [CommRing R] [Algebra k R] (x : Rˣ), ξ R x = x ^ n := by
  let t := tUnits k (Multiplicative.ofAdd 1)
  obtain ⟨a, n, hn⟩ := unit_monomial (ξ (LaurentPolynomial k) t)
  have eval {R : Type} [CommRing R] [Algebra k R] (x : Rˣ) :
      (ξ R x : R) = algebraMap k R a * (↑(x ^ n) : R) := by
    have hx : Units.map (evalAlg (k := k) x).toMonoidHom t = x := by
      apply Units.ext
      change eval₂ (algebraMap k R) x (T 1) = ↑x
      simp
    have he := h (LaurentPolynomial k) R (evalAlg x) t
    rw [hx] at he
    rw [he]
    change eval₂ (algebraMap k R) x (↑(ξ (LaurentPolynomial k) t)) = _
    rw [hn, eval₂_C_mul_T]
  have ha : a = 1 := by simpa using (eval (R := k) 1).symm
  refine ⟨n, fun R _ _ x => Units.ext (by simpa [ha] using eval x), ?_⟩
  intro m hm
  have he : (ξ (LaurentPolynomial k) t : LaurentPolynomial k) = T m :=
    (congrArg Units.val (hm (LaurentPolynomial k) t)).trans (t_zpow k m)
  have hh : (T m : LaurentPolynomial k) = T n := by
    rw [ha, map_one, one_mul] at hn
    exact he.symm.trans hn
  simpa using congrArg LaurentPolynomial.degree hh

noncomputable def twoReal : ℝˣ := Units.mk0 2 (by norm_num)

lemma two_inj (n : ℤ)
    (h : (Units.map Complex.ofRealHom.toMonoidHom twoReal) ^ n =
      Units.map Complex.ofRealHom.toMonoidHom twoReal) : n = 1 := by
  rw [← map_zpow] at h
  have hr := Units.map_injective (f := Complex.ofRealHom.toMonoidHom)
    Complex.ofReal_injective h
  have hv := congrArg Units.val hr
  rw [Units.val_zpow_eq_zpow_val] at hv
  change (2 : ℝ) ^ n = 2 at hv
  exact zpow_right_injective₀ (a := (2 : ℝ)) (by norm_num) (by norm_num)
    (show (2 : ℝ) ^ n = 2 ^ (1 : ℤ) by simpa using hv)

end OMA.P_mo_226810

open OMA.P_mo_226810

theorem OMA.solution : type_of% @OMA.S_mo_226810.main := by
  refine ⟨?_, ?_, char_class, ?_, ?_⟩
  · intro k A _ _ _ ξ
    constructor
    · intro h
      refine ⟨ξ A (AlgHom.id k A), fun R _ _ φ => ?_, ?_⟩
      · simpa only [AlgHom.comp_id] using h A R φ (AlgHom.id k A)
      · intro u hu
        simpa using (hu A (AlgHom.id k A)).symm
    · rintro ⟨u, hu, _⟩ R S _ _ _ _ f φ
      rw [hu, hu]
      rfl
  · intro k _ n R S _ _ _ _ f x
    exact (map_zpow (Units.map f.toMonoidHom) x n).symm
  · rintro ⟨ξ, h, hc⟩
    obtain ⟨n, hn, _⟩ := char_class ℂ ξ h
    have htwo := hn ℂ (Units.map Complex.ofRealHom.toMonoidHom twoReal)
    rw [hc] at htwo
    have ht : n = 1 := two_inj n (htwo.symm.trans (Units.ext (Complex.conj_ofReal _)))
    let x : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
    have hi := hn ℂ x
    rw [hc, ht, zpow_one] at hi
    have him := congrArg (fun u : ℂˣ => (u : ℂ).im) hi
    change (starRingEnd ℂ Complex.I).im = Complex.I.im at him
    norm_num at him
  · rintro ⟨ξ, h, hc⟩
    obtain ⟨n, hn, _⟩ := char_class ℂ ξ h
    have htwo := hn ℂ (Units.map Complex.ofRealHom.toMonoidHom twoReal)
    rw [hc] at htwo
    have ht : n = 1 := two_inj n (htwo.symm.trans (Units.ext (by
      change ((|(2 : ℝ)| : ℝ) : ℂ) = ((2 : ℝ) : ℂ)
      rw [abs_of_pos (by norm_num)])))
    have hm := hn ℂ (Units.map Complex.ofRealHom.toMonoidHom (-1 : ℝˣ))
    rw [hc, ht, zpow_one] at hm
    have hv := congrArg (fun u : ℂˣ => (u : ℂ).re) hm
    norm_num [absCharC] at hv
