import OMAStatements.S_mo_270145
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

open OMA.S_mo_270145
open CategoryTheory CategoryTheory.Limits

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270145.main) := by
  rintro ⟨C, cat, preadditive, ⟨X, hX⟩, h⟩
  have eq : (𝟙 (𝟭 C) : 𝟭 C ⟶ 𝟭 C) = 0 := h.elim _ _
  exact hX ((IsZero.iff_id_eq_zero X).2 (NatTrans.congr_app eq X))
