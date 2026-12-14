import OMAStatements.S_mo_408083

open OMA.S_mo_408083

theorem OMA.solution : type_of% @OMA.S_mo_408083.main := by
  intro R L _ _ _ B hsym hinv
  let C : L → L → L → R := fun x y z => B ⁅x, y⁆ z
  have cyclic (x y z : L) : C x y z = C y z x :=
    (hinv x y z).trans (hsym x ⁅y, z⁆)
  have swap (x y z : L) : C y x z = -C x y z := by
    change B ⁅y, x⁆ z = -B ⁅x, y⁆ z
    rw [← lie_skew y x, map_neg, LinearMap.neg_apply]
  have repeat_first (x y : L) : C x x y = 0 := by
    change B ⁅x, x⁆ y = 0
    rw [lie_self, map_zero, LinearMap.zero_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    refine ⟨swap x y z, ?_, ?_, cyclic x y z, (cyclic x y z).trans (cyclic y z x)⟩
    · exact (cyclic x z y).trans
        ((swap y z x).trans (congrArg Neg.neg (cyclic x y z).symm))
    · exact (cyclic z y x).trans (swap x y z)
  · intro x y
    exact ⟨repeat_first x y, (cyclic x y y).trans (repeat_first y x),
      ((cyclic x y x).trans (cyclic y x x)).trans (repeat_first x y)⟩
  · intro x y z w
    have jac : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
      calc
        _ = -⁅z, ⁅x, y⁆⁆ + -⁅x, ⁅y, z⁆⁆ + -⁅y, ⁅z, x⁆⁆ := by
          rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y]
        _ = -(⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) := by
          rw [neg_add, neg_add]
          ac_rfl
        _ = 0 := by rw [lie_jacobi, neg_zero]
    simpa only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] using
      congrArg (fun v : L => B v w) jac
