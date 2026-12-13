import OMAStatements.S_mo_322475

open OMA.S_mo_322475

theorem OMA.solution : type_of% @OMA.S_mo_322475.main := by
  intro R L _ _ _ b
  apply and_congr
  · simp only [deformedBracket, lie_self, zero_add]
  · apply forall_congr'
    intro x
    apply forall_congr'
    intro y
    apply forall_congr'
    intro z
    have h :
        deformedBracket b x (deformedBracket b y z) +
        deformedBracket b y (deformedBracket b z x) +
        deformedBracket b z (deformedBracket b x y) =
        (⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) +
        ((⁅x, b y z⁆ + b x ⁅y, z⁆ + b x (b y z)) +
         (⁅y, b z x⁆ + b y ⁅z, x⁆ + b y (b z x)) +
         (⁅z, b x y⁆ + b z ⁅x, y⁆ + b z (b x y))) := by
      simp only [deformedBracket, lie_add, map_add]
      ac_rfl
    rw [h, lie_jacobi, zero_add]
