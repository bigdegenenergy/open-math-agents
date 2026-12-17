import OMAReductions.R_mo_361770_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_361770 (Mat IsCCP)

private theorem identity_isCCP (n : ℕ) :
    IsCCP (ContinuousLinearMap.id ℂ (Mat n)) := by
  refine ⟨ContinuousLinearMap.norm_id_le, ?_⟩
  intro m Y
  refine ⟨Y, ?_⟩
  apply Matrix.ext
  intro i j
  rfl

private noncomputable def diagonalStarAlgHom (n : ℕ) :
    (Fin n → ℂ) →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toAlgHom := Matrix.diagonalAlgHom ℂ
  map_star' f := by
    change Matrix.diagonal (star f) = (Matrix.diagonal f).conjTranspose
    rw [Matrix.diagonal_conjTranspose]

theorem OMA.solution : OMA.R_mo_361770_R1.H1 := by
  intro n
  constructor
  · intro F ε hε
    refine ⟨n, ContinuousLinearMap.id ℂ (Mat n), ContinuousLinearMap.id ℂ (Mat n),
      identity_isCCP n, identity_isCCP n, ?_⟩
    intro a ha
    simpa only [ContinuousLinearMap.id_apply, id_eq, sub_self, norm_zero] using hε
  · let e := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
    refine ⟨e.toStarAlgHom.comp (diagonalStarAlgHom n), ?_⟩
    intro f g h
    apply Matrix.diagonal_injective
    apply e.injective
    exact h
