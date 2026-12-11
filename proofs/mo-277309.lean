import OMAStatements.S_mo_277309

open OMA.S_mo_277309
open scoped Manifold ContDiff

namespace OMA.P_mo_277309

noncomputable abbrev pointModel := modelWithCornersSelf ℝ (PUnit : Type)

instance : ChartedSpace PUnit Bool := ChartedSpace.ofDiscreteTopology

instance : IsManifold pointModel ∞ Bool := IsManifold.of_discreteTopology ∞

def identityGroupoid : LieGroupoid pointModel pointModel Bool Bool where
  source := id
  target := id
  unit := id
  inv := id
  mul := fun g _ => g
  smooth_source := contMDiff_of_discreteTopology
  smooth_target := contMDiff_of_discreteTopology
  smooth_unit := contMDiff_of_discreteTopology
  smooth_inv := contMDiff_of_discreteTopology
  smooth_mul := by
    apply ContMDiff.contMDiffOn
    exact contMDiff_of_discreteTopology
  submersive_source := by
    intro g w
    exact ⟨0, @Subsingleton.elim PUnit _ _ _⟩
  source_unit := fun _ => rfl
  target_unit := fun _ => rfl
  source_inv := fun _ => rfl
  target_inv := fun _ => rfl
  source_mul := fun _ _ _ => rfl
  target_mul := fun _ _ h => h
  left_unit := fun _ => rfl
  right_unit := fun _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  mul_assoc := fun _ _ _ _ _ => rfl

end OMA.P_mo_277309

open OMA.P_mo_277309

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277309.main) := by
  intro h
  obtain ⟨g, hg, hh⟩ :=
    h pointModel pointModel Bool Bool identityGroupoid
      (fun x w => ⟨0, @Subsingleton.elim PUnit _ _ _, @Subsingleton.elim PUnit _ _ _⟩)
      false true
  have hf : g = false := hg
  have ht : g = true := hh
  exact Bool.noConfusion (hf.symm.trans ht)
