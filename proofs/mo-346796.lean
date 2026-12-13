import OMAStatements.S_mo_346796
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

open OMA.S_mo_346796
open MeasureTheory
open scoped InnerProductSpace Real

namespace OMA.P_mo_346796

abbrev E := EuclideanSpace ℝ (Fin 3)

lemma scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (a : ℝ) (ha : 0 ≤ a) :
    (∫ x, f (a • x)) = (a ^ 3)⁻¹ • ∫ x, f x := by
  simpa only [finrank_euclideanSpace_fin] using
    Measure.integral_comp_smul_of_nonneg volume f a (hR := ha)

lemma scale_inv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (a : ℝ) (ha : 0 < a) :
    (∫ x, f x) = a ^ 3 • ∫ x, f (a • x) := by
  rw [scale f a ha.le, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_smul]

lemma sub_integral (f : E → ℝ) (x : E) :
    (∫ y, f (x - y)) = ∫ y, f y := by
  calc
    (∫ y, f (x - y)) = ∫ y, f (x + y) := by
      simpa [sub_eq_add_neg, finrank_euclideanSpace_fin] using
        Measure.integral_comp_smul volume (fun y => f (x + y)) (-1)
    _ = ∫ y, f y := integral_add_left_eq_self f x

end OMA.P_mo_346796

open OMA.P_mo_346796

theorem OMA.solution : type_of% @OMA.S_mo_346796.main := by
  intro α t hα ht K j
  let p : ℝ := 2 * α
  let a : ℝ := t ^ (-p⁻¹)
  have ha : 0 < a := Real.rpow_pos_of_pos ht _
  have hp : p ≠ 0 := (mul_pos (by norm_num) hα).ne'
  have hap : t * a ^ p = 1 := by
    dsimp [a]
    rw [← Real.rpow_mul ht.le, neg_mul, inv_mul_cancel₀ hp, Real.rpow_neg_one,
      mul_inv_cancel₀ ht.ne']
  let F (s : ℝ) (x ξ : E) : ℂ :=
    Complex.I * (ξ j : ℂ) * Complex.exp (-((s * ‖ξ‖ ^ p : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ))
  have hK (s : ℝ) (x : E) :
      K s j x = ((2 * (π : ℂ)) ^ 3)⁻¹ * ∫ ξ, F s x ξ := rfl
  have hF (x ξ : E) : F t x (a • ξ) = (a : ℂ) * F 1 (a • x) ξ := by
    have hn : t * ‖a • ξ‖ ^ p = 1 * ‖ξ‖ ^ p := by
      rw [norm_smul, Real.norm_of_nonneg ha.le, Real.mul_rpow ha.le (norm_nonneg ξ),
        ← mul_assoc, hap]
    have hi : ⟪a • ξ, x⟫_ℝ = ⟪ξ, a • x⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right]
    have hj : (a • ξ) j = a * ξ j := rfl
    simp only [F, hn, hi, hj]
    push_cast
    ring
  have hDil (x : E) : K t j x = (a : ℂ) ^ 4 * K 1 j (a • x) := by
    rw [hK, hK, scale_inv (F t x) a ha]
    simp_rw [hF x]
    rw [integral_const_mul, Complex.real_smul, Complex.ofReal_pow]
    ring
  have hNorm (x : E) : ‖K t j x‖ = a ^ 4 * ‖K 1 j (a • x)‖ := by
    rw [hDil, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hL1 : (∫ x : E, ‖K t j x‖) = a * ∫ x : E, ‖K 1 j x‖ := by
    simp_rw [hNorm]
    rw [integral_const_mul, scale (fun x => ‖K 1 j x‖) a ha.le, smul_eq_mul]
    field_simp [ha.ne']
  refine ⟨hDil, hL1, ?_⟩
  intro φ M hM hφ hInt x hConv
  have hIntT : Integrable (fun y : E => ‖K t j y‖) := by
    simpa only [hNorm] using (hInt.comp_smul ha.ne').const_mul (a ^ 4)
  have hIntSub : Integrable (fun y : E => ‖K t j (x - y)‖) := by
    simpa only [sub_eq_add_neg, neg_one_smul] using
      (hIntT.comp_add_left x).comp_smul (show (-1 : ℝ) ≠ 0 by norm_num)
  calc
    ‖∫ y, K t j (x - y) * φ y‖ ≤ ∫ y, ‖K t j (x - y) * φ y‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖K t j (x - y)‖ * M :=
      integral_mono hConv.norm (hIntSub.mul_const M) fun y => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hφ y) (norm_nonneg _)
    _ = (a * ∫ z : E, ‖K 1 j z‖) * M := by
      rw [integral_mul_const, sub_integral (fun z => ‖K t j z‖) x, hL1]
