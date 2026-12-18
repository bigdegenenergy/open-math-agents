import OMAStatements.S_mo_194409

open scoped ComplexConjugate

namespace OMA.P_mo_194409

open Complex

lemma shift_conj {w : ℂ} (hw : ‖w‖ = 1) (m j : ℕ) (hj : j ≤ m) :
    w ^ m * conj (w ^ j) = w ^ (m - j) := by
  have h : w * conj w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    norm_num
  calc
    w ^ m * conj (w ^ j) =
        w ^ (m - j) * (w ^ j * conj w ^ j) := by
          rw [map_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
    _ = w ^ (m - j) := by rw [← mul_pow, h, one_pow, mul_one]

lemma norm_from_product {p a : ℂ} {n : ℕ} (ha : a ≠ 0)
    (h : a * (p * conj p) = a * (n : ℂ)) : ‖p‖ ^ 2 = (n : ℝ) := by
  have hp := mul_left_cancel₀ ha h
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hp
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_natCast] using hp

end OMA.P_mo_194409

open OMA.P_mo_194409 Complex

theorem OMA.solution : type_of% @OMA.S_mo_194409.main := by
  constructor
  · intro w hw
    by_cases h : w = 1
    · subst w
      exact ⟨9, by norm_num [← Complex.ofReal_add]⟩
    have hwne : w ≠ 0 := by
      intro hz
      simp [hz] at hw
    have hn := Complex.norm_eq_one_of_pow_eq_one hw (by decide)
    have hs : w^6 + w^5 + w^4 + w^3 + w^2 + w + 1 = 0 := by
      apply (mul_eq_zero.mp (show (w - 1) *
        (w^6 + w^5 + w^4 + w^3 + w^2 + w + 1) = 0 by
          linear_combination hw)).resolve_left (sub_ne_zero.mpr h)
    refine ⟨2, norm_from_product (pow_ne_zero 3 hwne) ?_⟩
    have hr : w^3 * conj (w^3 + w + 1) = 1 + w^2 + w^3 := by
      simp only [map_add, map_one, mul_add, mul_one]
      rw [shift_conj hn 3 3 (by decide)]
      have h1 := shift_conj hn 3 1 (by decide)
      simp only [pow_one] at h1
      rw [h1]
      rfl
    calc
      _ = (w^3 + w + 1) * (w^3 * conj (w^3 + w + 1)) := by ac_rfl
      _ = w^3 * (2 : ℂ) := by rw [hr]; linear_combination hs
      _ = _ := by norm_num
  · intro w hw
    by_cases h : w = 1
    · subst w
      exact ⟨16, by norm_num [← Complex.ofReal_add]⟩
    have hwne : w ≠ 0 := by
      intro hz
      simp [hz] at hw
    have hn := Complex.norm_eq_one_of_pow_eq_one hw (by decide)
    have hs : w^12 + w^11 + w^10 + w^9 + w^8 + w^7 +
        w^6 + w^5 + w^4 + w^3 + w^2 + w + 1 = 0 := by
      apply (mul_eq_zero.mp (show (w - 1) *
        (w^12 + w^11 + w^10 + w^9 + w^8 + w^7 +
          w^6 + w^5 + w^4 + w^3 + w^2 + w + 1) = 0 by
          linear_combination hw)).resolve_left (sub_ne_zero.mpr h)
    refine ⟨3, norm_from_product (pow_ne_zero 6 hwne) ?_⟩
    have hr : w^6 * conj (w^6 + w^5 + w^2 + 1) = 1 + w + w^4 + w^6 := by
      simp only [map_add, map_one, mul_add, mul_one]
      rw [shift_conj hn 6 6 (by decide), shift_conj hn 6 5 (by decide),
        shift_conj hn 6 2 (by decide)]
      simp
    calc
      _ = (w^6 + w^5 + w^2 + 1) * (w^6 * conj (w^6 + w^5 + w^2 + 1)) := by ac_rfl
      _ = w^6 * (3 : ℂ) := by rw [hr]; linear_combination hs
      _ = _ := by norm_num
