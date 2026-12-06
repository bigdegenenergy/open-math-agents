import OMAStatements.S_mo_460539

open OMA.S_mo_460539 Polynomial CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_460539.main := by
  classical
  letI : Normal ℚ K := Polynomial.SplittingField.instNormal definingPolynomial
  letI : IsGalois ℚ K := ⟨⟩
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hsplit : Splits ((X ^ 2 + X + 1 : K[X]) * (X ^ 2 - C 13)) := by
    have hs := SplittingField.splits definingPolynomial
    change Splits (Polynomial.map (algebraMap ℚ K)
      ((X ^ 2 + X + 1 : ℚ[X]) * (X ^ 2 - C 13))) at hs
    simpa only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_sub, Polynomial.map_C,
      Polynomial.map_ofNat, map_ofNat] using hs
  have hd : (X ^ 2 + X + 1 : K[X]).degree = 2 := by
    compute_degree <;> norm_num
  have hd' : (X ^ 2 - C 13 : K[X]).degree = 2 := by
    compute_degree <;> norm_num
  have hp : (X ^ 2 + X + 1 : K[X]) ≠ 0 := by
    intro h
    rw [h, degree_zero] at hd
    simp at hd
  have hq : (X ^ 2 - C 13 : K[X]) ≠ 0 := by
    intro h
    rw [h, degree_zero] at hd'
    simp at hd'
  obtain ⟨x, hx⟩ := ((splits_mul hp hq).mp hsplit).1.exists_eval_eq_zero (by rw [hd]; norm_num)
  have hx' : x ^ 2 + x + 1 = 0 := by simpa using hx
  have hx0 : x ≠ 0 := by
    intro h
    rw [h] at hx'
    norm_num at hx'
  have hx1 : x ≠ 1 := by
    intro h
    rw [h] at hx'
    norm_num at hx'
  have hx3 : x ^ 3 = 1 := by
    linear_combination (x - 1) * hx'
  let ζ : Kˣ := Units.mk0 x hx0
  have hζ : IsPrimitiveRoot ζ 3 := by
    apply IsPrimitiveRoot.coe_units_iff.mp
    change IsPrimitiveRoot x 3
    apply isPrimitiveRoot_of_mem_nthRootsFinset (by decide : Nat.Prime 3) _ hx1
    exact (mem_nthRootsFinset (by decide : 0 < 3) 1).2 hx3
  have hmove : ∃ σ : G, σ x ≠ x := by
    by_contra h
    push_neg at h
    obtain ⟨r, hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) x).2 h
    have hr' : r ^ 2 + r + 1 = 0 := by
      apply (algebraMap ℚ K).injective
      simpa only [map_add, map_pow, map_one, map_zero, hr] using hx'
    nlinarith [sq_nonneg (r + 1 / 2)]
  obtain ⟨σ, hσ⟩ := hmove
  refine ⟨ζ, hζ, ⟨σ, hσ⟩, ?_⟩
  intro n ρ h
  obtain ⟨φ, hφ⟩ := h
  have heq := Rep.hom_comm_apply φ σ (1 : ZMod 3)
  have ht : (Rep.res ρ (Rep.trivial ℤ (SL n) (ZMod 3))).ρ σ (1 : ZMod 3) =
      (1 : ZMod 3) := rfl
  rw [ht, hφ] at heq
  change Additive.ofMul ζ = Additive.ofMul (σ • ζ) at heq
  apply hσ
  exact congrArg (fun a : Additive Kˣ => (a.toMul : K)) heq.symm
