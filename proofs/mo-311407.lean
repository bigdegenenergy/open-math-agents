import OMAStatements.S_mo_311407
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_311407
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_311407.main := by
  constructor
  · intro K _ h2
    have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by ring]
      exact mul_ne_zero h2 h2
    refine ⟨?_, ?_, ?_⟩
    · intro d q hd
      rcases hd with ⟨hb, hc⟩
      constructor
      · simp [discriminantTransform]
      · change (-discriminant q).natDegree ≤ 2 * d
        rw [natDegree_neg]
        unfold discriminant
        apply (natDegree_sub_le _ _).trans
        apply max_le
        · exact natDegree_mul_le.trans (by omega)
        · exact (natDegree_C_mul_le _ _).trans hc
    · intro q
      change (0 * 0 - C (4 : K) * (-discriminant q)) ≠ 0 ↔ _
      simp only [zero_mul, mul_neg, zero_sub, neg_neg]
      exact ⟨fun h hq => h (by rw [hq, mul_zero]),
        fun h => mul_ne_zero (C_ne_zero.mpr h4) h⟩
    · intro L _ φ q y
      have h2L : (2 : L) ≠ 0 := by
        simpa only [map_ofNat] using (map_ne_zero φ).mpr h2
      let b := q.1.eval₂ φ y
      have ev (x : L) :
          quadraticValue φ (discriminantTransform q) (2 * x + b) y =
            4 * quadraticValue φ q x y := by
        simp only [quadraticValue, discriminantTransform, discriminant, eval₂_zero,
          eval₂_neg, eval₂_sub, eval₂_mul, eval₂_C, eval₂_ofNat, map_ofNat, zero_mul, add_zero]
        dsimp [b]
        ring
      have inv (z : L) : 2 * ((z - b) / 2) + b = z := by
        field_simp
        <;> ring
      have inv' (x : L) : (2 * x + b - b) / 2 = x := by
        field_simp
        <;> ring
      have h4L : (4 : L) ≠ 0 := by
        simpa only [map_ofNat] using (map_ne_zero φ).mpr h4
      let e : fiber φ q y ≃ fiber φ (discriminantTransform q) y :=
        { toFun := fun x => ⟨2 * x.val + b, by
            rw [ev, x.property, mul_zero]⟩
          invFun := fun z => ⟨(z.val - b) / 2, by
            have h := ev ((z.val - b) / 2)
            rw [inv, z.property] at h
            exact (mul_eq_zero.mp h.symm).resolve_left h4L⟩
          left_inv := fun x => Subtype.ext (inv' x.val)
          right_inv := fun z => Subtype.ext (inv z.val) }
      exact ⟨e, fun _ => rfl, fun _ => rfl⟩
  · intro K _ h2
    constructor
    · intro q
      constructor
      · exact natDegree_C_mul (inv_ne_zero (pow_ne_zero _ q.property))
      · apply Subtype.ext
        simp [artinSchreierTransform]
    · intro L _ φ q y
      let a := φ q.val.1
      have ha : a ≠ 0 := (map_ne_zero φ).mpr q.property
      have h2L : (2 : L) = 0 := by
        simpa only [map_ofNat, map_zero] using congrArg φ h2
      have ev (x : L) :
          quadraticValue φ (asQuadratic (artinSchreierTransform q)) (a⁻¹ * x) y =
            a⁻¹ ^ 2 * quadraticValue φ (asQuadratic q) x y := by
        simp only [quadraticValue, asQuadratic, artinSchreierTransform, eval₂_C,
          eval₂_mul, eval₂_one, map_one, one_mul, map_inv₀, map_pow]
        change (a⁻¹ * x)^2 + a⁻¹ * x + (a^2)⁻¹ * q.val.2.eval₂ φ y =
          a⁻¹ ^ 2 * (x^2 + a*x + q.val.2.eval₂ φ y)
        field_simp
        <;> ring
      have inv (z : L) : a⁻¹ * (a * z) = z := by
        rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      have inv' (x : L) : a * (a⁻¹ * x) = x := by
        rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      let e : fiber φ (asQuadratic q) y ≃ fiber φ (asQuadratic (artinSchreierTransform q)) y :=
        { toFun := fun x => ⟨a⁻¹ * x.val, by
            rw [ev, x.property, mul_zero]⟩
          invFun := fun z => ⟨a * z.val, by
            have h := ev (a * z.val)
            rw [inv, z.property] at h
            exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (inv_ne_zero ha))⟩
          left_inv := fun x => Subtype.ext (inv' x.val)
          right_inv := fun z => Subtype.ext (inv z.val) }
      refine ⟨e, fun _ => rfl, fun _ => rfl, ?_⟩
      intro z
      constructor
      · intro h
        exact one_ne_zero (add_left_cancel (show z.val + 1 = z.val + 0 by simpa using h))
      · have hz := z.property
        simp only [quadraticValue, asQuadratic, artinSchreierTransform, eval₂_C,
          eval₂_mul, eval₂_one, map_one, one_mul] at hz ⊢
        linear_combination hz + (z.val + 1) * h2L
