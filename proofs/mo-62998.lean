import OMAStatements.S_mo_62998

open OMA.S_mo_62998
open scoped Manifold ContDiff

namespace OMA.P_mo_62998

abbrev Point := EuclideanSpace ℝ (Fin 0)

local instance : Subsingleton Point :=
  ⟨fun _ _ => PiLp.ext fun i => Fin.elim0 i⟩

lemma pointAlternating_zero {k : ℕ} (a : Point [⋀^Fin (k + 1)]→L[ℝ] ℝ) : a = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  exact a.map_coord_zero 0 (Subsingleton.elim _ _)

lemma pointSmooth {k : ℕ} (a : Form Point Point (k + 1)) : Smooth a := by
  intro p
  have h : inChart a p = fun _ => 0 := funext fun y => pointAlternating_zero (inChart a p y)
  rw [h]
  exact contDiffOn_const

/-- Every 3-form on the point is the exterior derivative of the zero 2-form. -/
lemma pointExact (a : Form Point Point 3) : Exact a := by
  refine ⟨0, pointSmooth (k := 1) 0, ?_⟩
  intro p y _
  exact (pointAlternating_zero _).trans (pointAlternating_zero _).symm

lemma counterexample : ¬ (type_of% @OMA.S_mo_62998.main) := by
  intro h
  letI : Unique Point := uniqueOfSubsingleton (0 : Point)
  letI : Group Point := (Equiv.ofUnique Point PUnit.{1}).group
  haveI : LieGroup 𝓘(ℝ, Point) ∞ Point :=
    { contMDiff_mul := contMDiff_const.congr fun _ => Subsingleton.elim _ (0 : Point)
      contMDiff_inv := contMDiff_const.congr fun _ => Subsingleton.elim _ (0 : Point) }
  obtain ⟨a, _, ha, hgen⟩ :=
    h Point Point 0 (by simp) (by
      intro u hu
      exact (hu (Subsingleton.elim (α := Point) u 0)).elim) (by simp)
  obtain ⟨r, _, hr⟩ := hgen a ha
  exact zero_ne_one ((hr 0 (pointExact _)).trans (hr 1 (pointExact _)).symm)

end OMA.P_mo_62998

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62998.main) :=
  OMA.P_mo_62998.counterexample
