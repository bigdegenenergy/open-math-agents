import OMAStatements.S_mo_458008

open OMA.S_mo_458008

namespace OMA.P_mo_458008

theorem mapped_z {T : Type} [CommRing T] [Algebra ℂ T] (p : A →ₐ[ℂ] T) :
    p (algebraMap B A z) = 1 + p a * p b := by
  simp only [z, a, b, map_add, map_one, map_mul]

theorem unit_z {T : Type} [CommRing T] [Algebra ℂ T] (p : A →ₐ[ℂ] T) :
    IsUnit (p (algebraMap B A z)) :=
  (IsLocalization.Away.algebraMap_isUnit (S := A) z).map p

noncomputable def point {T : Type} [CommRing T] [Algebra ℂ T] (x y : T)
    (h : IsUnit (1 + x * y)) : A →ₐ[ℂ] T :=
  IsLocalization.Away.liftAlgHom z
    (f := MvPolynomial.aeval (fun i : Bool => if i then y else x)) (by
      simpa only [z, map_add, map_one, map_mul, MvPolynomial.aeval_X, Bool.false_eq_true,
        if_false, if_true] using h)

theorem point_a {T : Type} [CommRing T] [Algebra ℂ T] (x y : T)
    (h : IsUnit (1 + x * y)) : point x y h a = x := by
  simp [point, a, MvPolynomial.aeval_X]

theorem point_b {T : Type} [CommRing T] [Algebra ℂ T] (x y : T)
    (h : IsUnit (1 + x * y)) : point x y h b = y := by
  simp [point, b, MvPolynomial.aeval_X]

theorem point_unique {T : Type} [CommRing T] [Algebra ℂ T] (p q : A →ₐ[ℂ] T)
    (ha : p a = q a) (hb : p b = q b) : p = q := by
  apply IsLocalization.algHom_ext (Submonoid.powers z)
  ext i
  cases i
  · exact ha
  · exact hb

theorem same_z (c p : A →ₐ[ℂ] ℂ) (f : A →ₐ[ℂ] Polynomial ℂ)
    (h : ∀ r, Polynomial.eval 0 (f r) = c r ∧ Polynomial.eval 1 (f r) = p r) :
    c (algebraMap B A z) = p (algebraMap B A z) := by
  obtain ⟨k, _, hk⟩ := Polynomial.isUnit_iff.mp (unit_z f)
  obtain ⟨h0, h1⟩ := h (algebraMap B A z)
  rw [← hk, Polynomial.eval_C] at h0 h1
  exact h0.symm.trans h1

end OMA.P_mo_458008

open OMA.P_mo_458008

theorem OMA.solution : type_of% @OMA.S_mo_458008.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro T _ _ x y
    constructor
    · constructor
      · intro h
        refine ⟨point x y h.1, ⟨point_a x y h.1, point_b x y h.1⟩, ?_⟩
        intro q hq
        exact point_unique q _ (hq.1.trans (point_a x y h.1).symm)
          (hq.2.trans (point_b x y h.1).symm)
      · rintro ⟨p, ⟨ha, hb⟩, _⟩
        have hu := unit_z p
        rw [mapped_z, ha, hb] at hu
        exact ⟨hu, by simpa only [mul_comm y x] using hu, by rw [mul_comm y x]⟩
    · intro g
      constructor
      · rw [mul_comm (g : T) x, mul_assoc]
        simp
      · rw [mul_comm (g : T) y, mul_assoc]
        simp
  · letI : Algebra.Smooth ℂ B := ⟨inferInstance, inferInstance⟩
    letI : Algebra.Smooth B A := Algebra.Smooth.of_isLocalization_Away z
    exact Algebra.Smooth.comp ℂ B A
  · rintro ⟨c, hc⟩
    have h₀ : IsUnit (1 + (0 : ℂ) * 0) := by simp
    have h₁ : IsUnit (1 + (1 : ℂ) * 1) := by
      apply isUnit_iff_ne_zero.mpr
      norm_num
    obtain ⟨f₀, hf₀⟩ := hc (point 0 0 h₀)
    obtain ⟨f₁, hf₁⟩ := hc (point 1 1 h₁)
    have he := (same_z c _ f₀ hf₀).symm.trans (same_z c _ f₁ hf₁)
    simp only [mapped_z, point_a, point_b] at he
    norm_num at he
