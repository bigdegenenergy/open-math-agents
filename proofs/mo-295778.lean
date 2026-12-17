import OMAStatements.S_mo_295778

namespace OMA.P_mo_295778

open Polynomial OMA.S_mo_295778

private theorem factor_direction (p : ℂ[X]) (x : ℂ) (hx : p.derivative.eval x = 0) :
    (X - C x) * canonicalDirection p x = C ((p.derivative.derivative.eval x)⁻¹) * p.derivative := by
  have hf : (X - C x) * (p.derivative /ₘ (X - C x)) = p.derivative :=
    mul_divByMonic_eq_iff_isRoot.mpr hx
  unfold canonicalDirection
  rw [mul_left_comm, hf]

private theorem factor_first {p D : ℂ[X]} {x a : ℂ}
    (hf : (X - C x) * D = C a * p.derivative) (y : ℂ) :
    (y - x) * D.derivative.eval y + D.eval y = a * p.derivative.derivative.eval y := by
  have he := congrArg (fun f : ℂ[X] => f.derivative.eval y) hf
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
    one_mul, zero_mul, zero_add, eval_add, eval_mul, eval_sub, eval_X, eval_C] at he
  linear_combination he

private theorem factor_second {p D : ℂ[X]} {x a : ℂ}
    (hf : (X - C x) * D = C a * p.derivative) (y : ℂ) :
    (y - x) * D.derivative.derivative.eval y + 2 * D.derivative.eval y =
      a * p.derivative.derivative.derivative.eval y := by
  have he := congrArg (fun f : ℂ[X] => f.derivative.derivative.eval y) hf
  simp only [derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_C,
    sub_zero, one_mul, zero_mul, zero_add, eval_add, eval_mul, eval_sub,
    eval_X, eval_C] at he
  linear_combination he

private theorem direction_at_self {p : ℂ[X]} {x : ℂ}
    (hx : p.derivative.eval x = 0) (hr : p.derivative.derivative.eval x ≠ 0) :
    (canonicalDirection p x).eval x = 1 := by
  simpa [hr] using factor_first (factor_direction p x hx) x

private theorem direction_at_other {p : ℂ[X]} {x y : ℂ}
    (hx : p.derivative.eval x = 0) (hy : p.derivative.eval y = 0) (hxy : y ≠ x) :
    (canonicalDirection p x).eval y = 0 := by
  have he := congrArg (fun f : ℂ[X] => f.eval y) (factor_direction p x hx)
  simp only [eval_mul, eval_sub, eval_X, eval_C, hy, mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hxy)

private theorem hessian_at_other {p : ℂ[X]} {x y : ℂ}
    (hx : p.derivative.eval x = 0) (hy : p.derivative.eval y = 0) (hxy : y ≠ x)
    (hr : p.derivative.derivative.eval y ≠ 0) :
    hessianVariation p (canonicalDirection p x) y =
      -2 * p.derivative.derivative.eval y * (p.derivative.derivative.eval x)⁻¹ / (y - x)^2 := by
  let D := canonicalDirection p x
  let a := (p.derivative.derivative.eval x)⁻¹
  let b := p.derivative.derivative.eval y
  let c := p.derivative.derivative.derivative.eval y
  let d := y - x
  have hd : d ≠ 0 := sub_ne_zero.mpr hxy
  have hf : (X - C x) * D = C a * p.derivative := factor_direction p x hx
  have he : D.eval y = 0 := direction_at_other hx hy hxy
  have h₁ : d * D.derivative.eval y + D.eval y = a * b := factor_first hf y
  have h₂ : d * D.derivative.derivative.eval y + 2 * D.derivative.eval y = a * c :=
    factor_second hf y
  have hFirst : D.derivative.eval y = a * b / d := by
    apply (eq_div_iff hd).2
    linear_combination h₁ - he
  have hSecond : D.derivative.derivative.eval y = (a * c - 2 * D.derivative.eval y) / d := by
    apply (eq_div_iff hd).2
    linear_combination h₂
  change D.derivative.derivative.eval y - c * (D.derivative.eval y / b) =
    -2 * b * a / d^2
  have hb : b ≠ 0 := hr
  rw [hSecond, hFirst]
  field_simp
  ring

end OMA.P_mo_295778

open Polynomial OMA.S_mo_295778 OMA.P_mo_295778 in
theorem OMA.solution : type_of% @OMA.S_mo_295778.main := by
  intro n hn p _ hd _ q h hq hr hu hh
  have hDistinct {i j : Fin n} (hij : i ≠ j) : q i ≠ q j := by
    intro he
    exact hij (hu (congrArg (fun z => p.eval z) he))
  constructor
  · intro j
    constructor
    · unfold canonicalDirection
      apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
      rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
      have hd' := p.natDegree_derivative_le
      omega
    · intro i
      by_cases hij : i = j
      · subst i
        simpa using direction_at_self (hq j) (hr j)
      · simpa [hij] using direction_at_other (hq j) (hq i) (hDistinct hij)
  · intro i j
    by_cases hij : i = j
    · simp [deformationMatrix, hij]
    · simp only [deformationMatrix, if_neg hij, frameVariation]
      have hv := hessian_at_other (hq j) (hq i) (hDistinct hij) (hr i)
      have hqij : q i - q j ≠ 0 := sub_ne_zero.mpr (hDistinct hij)
      have hhj : h j ≠ 0 := by
        intro hz
        have hz' : (0 : ℂ) = (p.derivative.derivative.eval (q j))⁻¹ := by
          simpa [hz] using hh j
        exact inv_ne_zero (hr j) hz'.symm
      rw [hv, ← hh j]
      field_simp [hr i]
      <;> ring
