import OMAStatements.S_mo_432505

namespace OMA.P_mo_432505

open Polynomial OMA.S_mo_432505

private theorem reflect_twice : ((1 - X : ℂ[X]).comp (1 - X)) = X := by
  simp

noncomputable def reflect : ℂ[X] ≃ₐ[ℂ] ℂ[X] :=
  Polynomial.algEquivOfCompEqX (1 - X) (1 - X) reflect_twice reflect_twice

theorem reflect_apply (p : ℂ[X]) : reflect p = p.comp (1 - X) := rfl

theorem reflect_invol (p : ℂ[X]) : reflect (reflect p) = p := by
  rw [reflect_apply, reflect_apply, comp_assoc, reflect_twice, comp_X]

theorem reflect_C (z : ℂ) : reflect (C z) = C z := by
  rw [reflect_apply, C_comp]

theorem reflect_branch (r : Fin 5 → ℂ) :
    reflect (branchPolynomial r) = -branchPolynomial (fun i => 1 - r i) := by
  have hfactor (i : Fin 5) : reflect (X - C (r i)) = -(X - C (1 - r i)) := by
    rw [map_sub, reflect_C, map_sub, C_1, reflect_apply, X_comp]
    ring
  simp only [branchPolynomial, map_mul, map_prod, hfactor, Finset.prod_neg,
    Finset.card_univ, Fintype.card_fin]
  rw [map_sub, map_one, reflect_apply X, X_comp]
  ring

private theorem i_mul_i : (C Complex.I : ℂ[X]) * C Complex.I = -1 := by
  rw [← C_mul, Complex.I_mul_I, map_neg, C_1]

noncomputable def curveRingEquiv {A B : ℂ[X]} (h : reflect A = -B) :
    QuadraticAlgebra ℂ[X] A 0 ≃ₐ[ℂ] QuadraticAlgebra ℂ[X] B 0 where
  toFun z := ⟨reflect z.re, C Complex.I * reflect z.im⟩
  invFun z := ⟨reflect z.re, -(C Complex.I) * reflect z.im⟩
  left_inv z := by
    apply QuadraticAlgebra.ext
    · exact reflect_invol _
    · change -(C Complex.I) * reflect (C Complex.I * reflect z.im) = z.im
      rw [map_mul, reflect_C, reflect_invol, ← mul_assoc, neg_mul, i_mul_i]
      simp
  right_inv z := by
    apply QuadraticAlgebra.ext
    · exact reflect_invol _
    · change C Complex.I * reflect (-(C Complex.I) * reflect z.im) = z.im
      rw [map_mul, map_neg, reflect_C, reflect_invol, ← mul_assoc, mul_neg, i_mul_i]
      simp
  map_mul' z w := by
    apply QuadraticAlgebra.ext
    · change reflect (z.re * w.re + A * z.im * w.im) =
        reflect z.re * reflect w.re + B * (C Complex.I * reflect z.im) * (C Complex.I * reflect w.im)
      simp only [map_add, map_mul, h]
      rw [show B * (C Complex.I * reflect z.im) * (C Complex.I * reflect w.im) =
        (C Complex.I * C Complex.I) * B * reflect z.im * reflect w.im by ring, i_mul_i]
      ring
    · change C Complex.I * reflect (z.re * w.im + z.im * w.re + 0 * z.im * w.im) =
        reflect z.re * (C Complex.I * reflect w.im) +
        (C Complex.I * reflect z.im) * reflect w.re +
        0 * (C Complex.I * reflect z.im) * (C Complex.I * reflect w.im)
      simp only [zero_mul, add_zero, map_mul, map_add]
      ring
  map_add' z w := by
    apply QuadraticAlgebra.ext
    · exact map_add reflect _ _
    · change C Complex.I * reflect (z.im + w.im) =
        C Complex.I * reflect z.im + C Complex.I * reflect w.im
      rw [map_add, mul_add]
  commutes' z := by
    apply QuadraticAlgebra.ext
    · exact reflect_C z
    · change C Complex.I * reflect 0 = 0
      simp

noncomputable def curveFieldEquiv (r : Fin 5 → ℂ) :
    CurveField r ≃ₐ[ℂ] CurveField (fun i => 1 - r i) := by
  let s : Fin 5 → ℂ := fun i => 1 - r i
  let e : CurveRing r ≃ₐ[ℂ] CurveRing s := curveRingEquiv (reflect_branch r)
  let E : CurveField r ≃+* CurveField s := IsFractionRing.ringEquivOfRingEquiv e.toRingEquiv
  refine AlgEquiv.ofRingEquiv (f := E) (fun c => ?_)
  change E (algebraMap (CurveRing r) (CurveField r) (algebraMap ℂ (CurveRing r) c)) =
    algebraMap (CurveRing s) (CurveField s) (algebraMap ℂ (CurveRing s) c)
  rw [show E = IsFractionRing.ringEquivOfRingEquiv e.toRingEquiv from rfl,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  exact congrArg (algebraMap (CurveRing s) (CurveField s)) (e.commutes c)

end OMA.P_mo_432505

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432505.main) := by
  intro h
  let r : Fin 5 → ℂ := fun i => (i.val : ℂ) + 2
  let s : Fin 5 → ℂ := fun i => 1 - r i
  have hr : Function.Injective r := by
    intro i j hij
    apply Fin.ext
    have hc : (i.val : ℂ) = (j.val : ℂ) := add_right_cancel hij
    exact_mod_cast hc
  have hs : Function.Injective s := by
    intro i j hij
    apply hr
    exact sub_right_inj.mp hij
  have hrre (i : Fin 5) : 2 ≤ (r i).re := by
    simp [r]
  have hsre (i : Fin 5) : (s i).re ≤ -1 := by
    simp only [s, Complex.sub_re, Complex.one_re]
    linarith [hrre i]
  have hr0 (i : Fin 5) : r i ≠ 0 := by
    intro hi
    have hi' := hrre i
    rw [hi, Complex.zero_re] at hi'
    norm_num at hi'
  have hr1 (i : Fin 5) : r i ≠ 1 := by
    intro hi
    have hi' := hrre i
    rw [hi, Complex.one_re] at hi'
    norm_num at hi'
  have hs0 (i : Fin 5) : s i ≠ 0 := by
    intro hi
    have hi' := hsre i
    rw [hi, Complex.zero_re] at hi'
    norm_num at hi'
  have hs1 (i : Fin 5) : s i ≠ 1 := by
    intro hi
    have hi' := hsre i
    rw [hi, Complex.one_re] at hi'
    norm_num at hi'
  have hroots := h le_rfl le_rfl r s hr hs hr0 hr1 hs0 hs1
    ⟨OMA.P_mo_432505.curveFieldEquiv r⟩
  have hmem : r 0 ∈ Set.range s := hroots ▸ Set.mem_range_self 0
  obtain ⟨j, hj⟩ := hmem
  have hupper := hsre j
  rw [hj] at hupper
  linarith [hrre 0]
