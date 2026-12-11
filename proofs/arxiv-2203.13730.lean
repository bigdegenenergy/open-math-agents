import OMAStatements.S_arxiv_2203_13730

open OMA.S_arxiv_2203_13730

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_13730.main := by
  intro G V _ _ _ _ ρ _
  let a := EuclideanSpace.basisFun G ℂ
  have action_basis (g h : G) : regularAction g (a h) = a (g * h) := by
    unfold regularAction a
    exact OrthonormalBasis.equiv_apply_basis _ _ _ _
  constructor
  · rintro ⟨v, b, hb⟩
    let U := a.equiv b (Equiv.refl G)
    have U_basis (h : G) : U (a h) = b h :=
      OrthonormalBasis.equiv_apply_basis _ _ _ _
    refine ⟨U, fun g x => ?_⟩
    have heq : U.toLinearEquiv.toLinearMap.comp
        (regularAction g).toLinearEquiv.toLinearMap =
        (ρ g).comp U.toLinearEquiv.toLinearMap := by
      apply a.toBasis.ext
      intro h
      change U (regularAction g (a h)) = ρ g (U (a h))
      rw [action_basis, U_basis, U_basis, hb, hb, map_mul]
      rfl
    exact LinearMap.congr_fun heq x
  · rintro ⟨U, hU⟩
    refine ⟨U (a 1), a.map U, fun g => ?_⟩
    rw [OrthonormalBasis.map_apply, ← hU, action_basis, mul_one]
