import OMAStatements.S_mo_307478

open OMA.S_mo_307478

theorem OMA.solution : type_of% @OMA.S_mo_307478.main := by
  intro A a b hA hab
  letI : DecidableEq K := Classical.decEq K
  let c := coefficient A
  have hc : c ≠ 0 := by
    intro h
    apply hA
    apply RatFunc.algebraMap_injective
    change algebraMap (Polynomial ℂ) K A = algebraMap (Polynomial ℂ) K 0
    simpa only [c, coefficient, map_zero] using h
  have hab' : algebraMap ℂ K a ^ 3 + 27 * algebraMap ℂ K b ^ 2 ≠ 0 := by
    simpa only [map_add, map_pow, map_mul, map_ofNat] using
      (map_ne_zero (algebraMap ℂ K) |>.2 hab)
  have hΔ : (model A a b).Δ ≠ 0 := by
    have hΔval : (model A a b).Δ =
        -4096 * c ^ 6 * (algebraMap ℂ K a ^ 3 + 27 * algebraMap ℂ K b ^ 2) := by
      simp only [model, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, c]
      ring
    rw [hΔval]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hc)) hab'
  have hscale (x y : K) : (model A a b).Nonsingular (4 * c * x) (4 * c ^ 2 * y) ↔
      c * y ^ 2 = 4 * x ^ 3 + algebraMap ℂ K a * x + algebraMap ℂ K b := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ,
      WeierstrassCurve.Affine.equation_iff']
    have hval :
        (4 * c ^ 2 * y) ^ 2 + (model A a b).a₁ * (4 * c * x) * (4 * c ^ 2 * y) +
          (model A a b).a₃ * (4 * c ^ 2 * y) -
          ((4 * c * x) ^ 3 + (model A a b).a₂ * (4 * c * x) ^ 2 +
            (model A a b).a₄ * (4 * c * x) + (model A a b).a₆) =
        16 * c ^ 3 * (c * y ^ 2 - (4 * x ^ 3 + algebraMap ℂ K a * x + algebraMap ℂ K b)) := by
      simp only [model, c]
      ring
    rw [hval, mul_eq_zero, or_iff_right (mul_ne_zero (by norm_num) (pow_ne_zero _ hc)),
      sub_eq_zero]
  have hx : 4 * c ≠ 0 := mul_ne_zero (by norm_num) hc
  have hy : 4 * c ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hc)
  let f : {p : K × K // coefficient A * p.2 ^ 2 =
      4 * p.1 ^ 3 + algebraMap ℂ K a * p.1 + algebraMap ℂ K b} ≃
      {p : K × K // (model A a b).Nonsingular p.1 p.2} :=
    { toFun := fun p => ⟨(4 * c * p.1.1, 4 * c ^ 2 * p.1.2), (hscale _ _).2 p.2⟩
      invFun := fun p => ⟨(p.1.1 / (4 * c), p.1.2 / (4 * c ^ 2)),
        (hscale _ _).1 (by simpa only [mul_div_cancel₀ _ hx, mul_div_cancel₀ _ hy] using p.2)⟩
      left_inv := fun p => Subtype.ext (Prod.ext
        (mul_div_cancel_left₀ _ hx) (mul_div_cancel_left₀ _ hy))
      right_inv := fun p => Subtype.ext (Prod.ext
        (mul_div_cancel₀ _ hx) (mul_div_cancel₀ _ hy)) }
  let e : Solutions A a b ≃ (model A a b).Point :=
    f.optionCongr.trans (model A a b).nonsingularPointEquiv.symm
  refine ⟨e.addCommGroup, e.addEquiv, rfl, ?_⟩
  intro p hp
  exact ⟨(hscale _ _).2 hp, rfl⟩
