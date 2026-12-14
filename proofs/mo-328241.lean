import OMAStatements.S_mo_328241
import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty

-- Credit: @bigdegenenergy

open CategoryTheory

namespace OMA.S_mo_328241

private theorem delta_orderHom (k : ℕ) (i : Fin (k + 2)) :
    (SimplexCategory.δ i).toOrderHom = coface k i := by
  apply OrderHom.ext
  funext x
  apply Fin.ext
  change (i.succAbove x).val = (coface k i x).val
  by_cases h : x.val < i.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ (show x.castSucc < i from h)]
    simp [coface, h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (show i ≤ x.castSucc from Nat.le_of_not_gt h)]
    simp [coface, h]

private theorem sigma_orderHom (k : ℕ) (j : Fin (k + 1)) :
    (SimplexCategory.σ j).toOrderHom = codegen k j := by
  apply OrderHom.ext
  funext x
  apply Fin.ext
  change Fin (k + 2) at x
  change (j.predAbove x).val =
    (if hx : x.val ≤ j.val then (⟨x.val, by omega⟩ : Fin (k + 1))
      else ⟨x.val - 1, by omega⟩).val
  by_cases h : x.val ≤ j.val
  · rw [Fin.predAbove_of_le_castSucc _ _ (show x ≤ j.castSucc from h), dif_pos h]
    rfl
  · rw [Fin.predAbove_of_castSucc_lt _ _ (show j.castSucc < x from Nat.lt_of_not_ge h), dif_neg h]
    rfl

private def generatedProperty : MorphismProperty SimplexCategory :=
  fun _ _ f => Generated f.toOrderHom

private theorem generatedProperty_eq_top : generatedProperty = ⊤ := by
  let : generatedProperty.IsMultiplicative :=
    { id_mem := fun X => Generated.id X.len
      comp_mem := fun _ _ hf hg => Generated.comp hg hf }
  apply SimplexCategory.morphismProperty_eq_top
  · intro k i
    change Generated (SimplexCategory.δ i).toOrderHom
    rw [delta_orderHom k i]
    exact Generated.coface k i
  · intro k j
    change Generated (SimplexCategory.σ j).toOrderHom
    rw [sigma_orderHom k j]
    exact Generated.codegen k j

end OMA.S_mo_328241

open OMA.S_mo_328241 in
theorem OMA.solution : type_of% @OMA.S_mo_328241.main := by
  intro m n f
  exact MorphismProperty.of_eq_top generatedProperty_eq_top (SimplexCategory.mkHom f)
