import OMAStatements.S_mo_146931
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_146931 MvPolynomial

namespace OMA.P_mo_146931

abbrev P (n : ℕ) := MvPolynomial (Fin n) ℚ

theorem difference_dvd {n : ℕ} (i j : Fin n) (f : P n) :
    (X i - X j) ∣ f - rename (Equiv.swap i j) f := by
  have variable_dvd (k : Fin n) :
      (X i - X j) ∣ (X k : P n) - rename (Equiv.swap i j) (X k) := by
    rw [rename_X]
    by_cases hi : k = i
    · subst k
      rw [Equiv.swap_apply_left]
    by_cases hj : k = j
    · subst k
      rw [Equiv.swap_apply_right]
      exact ⟨-1, by ring⟩
    rw [Equiv.swap_apply_of_ne_of_ne hi hj, sub_self]
    exact dvd_zero _
  refine MvPolynomial.induction_on (motive := fun p =>
    (X i - X j) ∣ p - rename (Equiv.swap i j) p) f ?_ ?_ ?_
  · intro r
    rw [rename_C, sub_self]
    exact dvd_zero _
  · intro p q hp hq
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  · intro p k hp
    rw [map_mul]
    exact dvd_mul_sub_mul hp (variable_dvd k)

theorem difference_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    (X i - X j : P n) ≠ 0 :=
  sub_ne_zero.mpr (fun e => h (X_injective e))

theorem braid_numerator {R : Type*} [CommRing R]
    (s t : R →+* R) (A B : R → R) (a b c : R)
    (hc : c = a + b) (hsb : s b = c) (hta : t a = c) (hsta : s (t a) = b)
    (ha : ∀ u, a * A u = u - s u) (hb : ∀ u, b * B u = u - t u)
    (hfix : ∀ u, s (A u) = A u) (f : R) :
    a * b * c * A (B (A f)) = f - s f - t f + t (s f) + s (t f) - s (t (s f)) := by
  have h₁ : c * s (B (A f)) = A f - s (t (A f)) := by
    simpa only [map_mul, map_sub, hsb, hfix] using congrArg s (hb (A f))
  have h₂ : c * t (A f) = t f - t (s f) := by
    simpa only [map_mul, map_sub, hta] using congrArg t (ha f)
  have h₃ : b * s (t (A f)) = s (t f) - s (t (s f)) := by
    have hsc : s c = b := hta ▸ hsta
    simpa only [map_mul, map_sub, hsc] using congrArg s h₂
  linear_combination b * c * ha (B (A f)) + c * hb (A f) - b * h₁ +
    ha f - h₂ + h₃ + A f * hc

end OMA.P_mo_146931

open OMA.P_mo_146931

theorem OMA.solution : type_of% @OMA.S_mo_146931.main := by
  intro n
  let D (i j : Fin n) (f : P n) : P n := Classical.choose (difference_dvd i j f)
  have spec (i j : Fin n) (f : P n) :
      (X i - X j) * D i j f = f - rename (Equiv.swap i j) f :=
    (Classical.choose_spec (difference_dvd i j f)).symm
  have fixed (i j : Fin n) (h : i ≠ j) (f : P n) :
      rename (Equiv.swap i j) (D i j f) = D i j f := by
    have inv : rename (Equiv.swap i j) (rename (Equiv.swap i j) f) = f := by
      rw [rename_rename]
      have eq_id : (Equiv.swap i j) ∘ (Equiv.swap i j) = id :=
        funext (Equiv.swap_apply_self i j)
      rw [eq_id, rename_id_apply]
    have mapped := congrArg (rename (R := ℚ) (Equiv.swap i j)) (spec i j f)
    simp only [map_mul, map_sub, rename_X, Equiv.swap_apply_left,
      Equiv.swap_apply_right, inv] at mapped
    apply mul_left_cancel₀ (difference_ne h)
    linear_combination -mapped - spec i j f
  refine ⟨D, fun i j _ => spec i j, ?_, ?_, ?_⟩
  · intro i j hij f
    apply mul_left_cancel₀ (difference_ne hij)
    rw [spec, fixed i j hij, sub_self, mul_zero]
  · intro i j hij f g
    apply mul_left_cancel₀ (difference_ne hij)
    rw [spec, map_mul]
    linear_combination -g * spec i j f - rename (Equiv.swap i j) f * spec i j g
  · intro i j k hij hjk hik f
    let s := (rename (R := ℚ) (Equiv.swap i j)).toRingHom
    let t := (rename (R := ℚ) (Equiv.swap j k)).toRingHom
    let a : P n := X i - X j
    let b : P n := X j - X k
    let c : P n := X i - X k
    have hc : c = a + b := by dsimp [a, b, c]; ring
    have hsb : s b = c := by
      change rename (Equiv.swap i j) b = c
      simp only [b, c, map_sub, rename_X, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
    have hta : t a = c := by
      change rename (Equiv.swap j k) a = c
      simp only [a, c, map_sub, rename_X, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hij hik]
    have hsc : s c = b := by
      change rename (Equiv.swap i j) c = b
      simp only [c, b, map_sub, rename_X, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
    have htc : t c = a := by
      change rename (Equiv.swap j k) c = a
      simp only [c, a, map_sub, rename_X, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hij hik]
    have stst : s (t (s f)) = t (s (t f)) := by
      change rename (Equiv.swap i j) (rename (Equiv.swap j k) (rename (Equiv.swap i j) f)) =
        rename (Equiv.swap j k) (rename (Equiv.swap i j) (rename (Equiv.swap j k) f))
      simp only [rename_rename]
      congr 1
      congr 1
      funext x
      by_cases hx : x = i
      · subst x
        simp [Function.comp_def, Equiv.swap_apply_of_ne_of_ne hij hik,
          Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
      by_cases hxj : x = j
      · subst x
        simp [Function.comp_def, Equiv.swap_apply_of_ne_of_ne hij hik,
          Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
      by_cases hxk : x = k
      · subst x
        simp [Function.comp_def, Equiv.swap_apply_of_ne_of_ne hij hik,
          Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
      simp [Function.comp_def, Equiv.swap_apply_of_ne_of_ne hx hxj,
        Equiv.swap_apply_of_ne_of_ne hxj hxk]
    have left := braid_numerator s t (D i j) (D j k) a b c hc hsb hta
      (hta.symm ▸ hsc) (spec i j) (spec j k) (fixed i j hij) f
    have right := braid_numerator t s (D j k) (D i j) b a c (hc.trans (add_comm a b))
      hta hsb (hsb.symm ▸ htc) (spec j k) (spec i j) (fixed j k hjk) f
    apply mul_left_cancel₀ (a := a * b * c)
      (mul_ne_zero (mul_ne_zero (difference_ne hij) (difference_ne hjk)) (difference_ne hik))
    linear_combination left - right - stst
