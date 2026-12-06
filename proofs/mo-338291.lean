import OMAStatements.S_mo_338291

open OMA.S_mo_338291 Polynomial AdjoinRoot

theorem OMA.solution : type_of% @OMA.S_mo_338291.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let x := root firstPolynomial
    let y := root secondPolynomial
    have hx : x ^ 3 - x + 1 = 0 := by
      have h : aeval x firstPolynomial = 0 := by
        dsimp [x]
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      change firstPolynomial.eval₂ (algebraMap ℤ (AdjoinRoot firstPolynomial)) x = 0 at h
      norm_num [firstPolynomial, eval₂_add, eval₂_sub, eval₂_pow] at h
      exact h
    have hy : y ^ 3 - 2*y^2 + 3*y - 1 = 0 := by
      have h : aeval y secondPolynomial = 0 := by
        dsimp [y]
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      change secondPolynomial.eval₂ (algebraMap ℤ (AdjoinRoot secondPolynomial)) y = 0 at h
      norm_num [secondPolynomial, eval₂_add, eval₂_sub, eval₂_pow, eval₂_mul] at h
      exact h
    have hf : firstPolynomial.eval₂ (Algebra.ofId ℤ (AdjoinRoot secondPolynomial)) (2*y-y^2-2) = 0 := by
      norm_num [firstPolynomial, eval₂_add, eval₂_sub, eval₂_pow]
      linear_combination (-y^3+4*y^2-7*y+5)*hy
    have hg : secondPolynomial.eval₂ (Algebra.ofId ℤ (AdjoinRoot firstPolynomial)) (x^2+x) = 0 := by
      norm_num [secondPolynomial, eval₂_add, eval₂_sub, eval₂_pow, eval₂_mul]
      linear_combination (x^3+3*x^2+2*x-1)*hx
    let f := liftAlgHom firstPolynomial (Algebra.ofId ℤ (AdjoinRoot secondPolynomial)) (2*y-y^2-2) hf
    let g := liftAlgHom secondPolynomial (Algebra.ofId ℤ (AdjoinRoot firstPolynomial)) (x^2+x) hg
    have fx : f x = 2*y-y^2-2 := liftAlgHom_root _ _ _ _
    have gy : g y = x^2+x := liftAlgHom_root _ _ _ _
    refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_⟩
    · apply AdjoinRoot.algHom_ext
      change f (g y) = y
      rw [gy, map_add, map_pow, fx]
      linear_combination (y-2)*hy
    · apply AdjoinRoot.algHom_ext
      change g (f x) = x
      rw [fx, map_sub, map_sub, map_mul, map_pow, map_ofNat, gy]
      linear_combination (-x-2)*hx
  all_goals norm_num [leftCurve, rightCurve, WeierstrassCurve.Δ, WeierstrassCurve.c₄,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
