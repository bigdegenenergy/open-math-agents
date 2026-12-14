import OMAStatements.S_mo_501090

open OMA.S_mo_501090
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_501090.main := by
  have avoid (x : Sphere2) : (((Circle.exp Real.pi, 1), x) : M4) ∈ deletedSphereᶜ := by
    change ¬ ((Circle.exp Real.pi, (1 : Circle)) = (1, 1))
    exact fun h => Circle.exp_pi_ne_one (congrArg Prod.fst h)
  let i : C(Sphere2, Complement) :=
    ⟨fun x => ⟨((Circle.exp Real.pi, 1), x), avoid x⟩,
      (continuous_const.prodMk continuous_id).subtype_mk avoid⟩
  let r : C(Complement, Sphere2) :=
    ⟨fun x => x.val.2, continuous_snd.comp continuous_subtype_val⟩
  have hr : r.comp i = ContinuousMap.id Sphere2 := by
    ext x
    rfl
  refine ⟨i, r, hr, ?_, ?_, ?_⟩
  · apply ContinuousMap.Homotopic.symm
    refine ⟨{
      toFun := fun p : I × Sphere2 => ((Circle.exp ((p.1 : ℝ) * Real.pi), 1), p.2)
      continuous_toFun := ((Circle.exp.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).prodMk
        continuous_const).prodMk continuous_snd
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro x
      change ((Circle.exp (((0 : I) : ℝ) * Real.pi), (1 : Circle)), x) = ((1, 1), x)
      simp
    · intro x
      change ((Circle.exp (((1 : I) : ℝ) * Real.pi), (1 : Circle)), x) =
        ((Circle.exp Real.pi, 1), x)
      simp
  · intro Y _ g₁ g₂ h
    simpa only [← ContinuousMap.comp_assoc, hr, ContinuousMap.id_comp] using
      (ContinuousMap.Homotopic.refl r).comp h
  · intro x h
    simpa only [hr, ContinuousMap.comp_const] using
      (ContinuousMap.Homotopic.refl r).comp h
