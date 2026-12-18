import OMAStatements.S_mo_283633

open OMA.S_mo_283633
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_283633.main := by
  let B : Bimonad (Type _) :=
    { Monad.id (Type _), Comonad.id (Type _) with
      distributive := 𝟙 _
      distributive_unit := by intro X; rfl
      distributive_counit := by intro X; rfl
      distributive_mul := by intro X; rfl
      distributive_comul := by intro X; rfl
      unit_counit := by intro X; rfl
      mul_counit := by intro X; rfl
      unit_comul := by intro X; rfl
      mul_comul := by intro X; rfl }
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · change PreservesFiniteLimits (𝟭 (Type _))
    infer_instance
  · change PreservesFiniteColimits (𝟭 (Type _))
    infer_instance
  · exact preservesLimitsOfShape_of_natIso Functor.whiskeringLeftObjIdIso.symm
  · exact preservesLimitsOfShape_of_natIso Functor.whiskeringRightObjIdIso.symm
