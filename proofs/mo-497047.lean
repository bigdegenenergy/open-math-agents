import OMAStatements.S_mo_497047

open OMA.S_mo_497047

theorem OMA.solution : type_of% @OMA.S_mo_497047.main := by
  intro R _
  classical
  have eval (f : R ≃ₗ[R] R) (x : R) : f x = x * f 1 := by
    simpa [smul_eq_mul] using f.map_smul x (1 : R)
  have bijective : Function.Bijective (Units.mulLeftLinearEquiv R R) := by
    constructor
    · intro u v h
      apply Units.ext
      simpa using congrArg (fun f : R ≃ₗ[R] R => f 1) h
    · intro f
      have h : f.symm 1 * f 1 = 1 := (eval f (f.symm 1)).symm.trans
        (f.apply_symm_apply 1)
      let u : Rˣ := ⟨f 1, f.symm 1, (mul_comm _ _).trans h, h⟩
      refine ⟨u, LinearEquiv.ext fun x => ?_⟩
      change f 1 * x = f x
      rw [eval f x, mul_comm]
  let e := MulEquiv.ofBijective (Units.mulLeftLinearEquiv R R) bijective
  refine ⟨e.symm, fun f => ?_⟩
  have h : Units.mulLeftLinearEquiv R R (e.symm f) = f := e.apply_symm_apply f
  simpa using congrArg (fun g : R ≃ₗ[R] R => g 1) h
