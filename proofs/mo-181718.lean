import OMAStatements.S_mo_181718

open OMA.S_mo_181718

theorem OMA.solution : type_of% @OMA.S_mo_181718.main := by
  intro R _ I hz
  have hunit (x : R) (hx : x ∈ I) : (1 + x) * (1 - x) = 1 := by
    calc
      (1 + x) * (1 - x) = 1 - x * x := by ring
      _ = 1 := by rw [hz x hx x hx, sub_zero]
  let f (x : Multiplicative I) : onePlusSubgroup R I :=
    ⟨{ val := 1 + x.toAdd.val
       inv := 1 - x.toAdd.val
       val_inv := hunit _ x.toAdd.property
       inv_val := by rw [mul_comm]; exact hunit _ x.toAdd.property },
     by change (1 + x.toAdd.val) - 1 ∈ I
        rw [add_comm, add_sub_cancel_right]
        exact x.toAdd.property⟩
  let g (u : onePlusSubgroup R I) : Multiplicative I :=
    Multiplicative.ofAdd ⟨(u.val : R) - 1, u.property⟩
  refine ⟨hunit, ⟨{ toFun := f
                    invFun := g
                    left_inv := ?_
                    right_inv := ?_
                    map_mul' := ?_ }, ?_⟩⟩
  · intro x
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change (1 + x.toAdd.val) - 1 = x.toAdd.val
    ring
  · intro u
    apply Subtype.ext
    apply Units.ext
    change 1 + ((u.val : R) - 1) = (u.val : R)
    ring
  · intro x y
    apply Subtype.ext
    apply Units.ext
    change 1 + (x.toAdd.val + y.toAdd.val) = (1 + x.toAdd.val) * (1 + y.toAdd.val)
    calc
      _ = (1 + x.toAdd.val) * (1 + y.toAdd.val) - x.toAdd.val * y.toAdd.val := by ring
      _ = _ := by rw [hz _ x.toAdd.property _ y.toAdd.property, sub_zero]
  · intro x
    rfl
