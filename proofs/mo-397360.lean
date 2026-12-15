import OMAStatements.S_mo_397360
import Mathlib.Tactic.Abel

open OMA.S_mo_397360

theorem OMA.solution : type_of% @OMA.S_mo_397360.main := by
  constructor
  · intro A V _ _ _ K
    have skew (X Y : V) : torsion K X Y = -torsion K Y X := by
      unfold torsion
      rw [K.br_antisymm X Y]
      abel
    have smulRight (f : A) (X Y : V) : torsion K X (f • Y) = f • torsion K X Y := by
      unfold torsion
      rw [K.nabla_smul_right, K.nabla_smul_left, K.br_smul_right]
      simp only [smul_sub]
      abel
    refine ⟨skew, ?_, smulRight, ?_, ?_⟩
    · intro f X Y
      rw [skew (f • X) Y, smulRight, ← smul_neg, ← skew X Y]
    · intro X Y hXY hYX
      simp [torsion, hXY, hYX]
    · intro X Y hbr hXY hYX
      simp [torsion, hbr, hXY, hYX]
  · intro n Γ
    constructor
    · intro h
      exact ⟨Γ, fun i j k => sub_eq_zero.mp (h i j k), fun i j k => sub_self _⟩
    · rintro ⟨Q, hsymm, hcancel⟩ i j k
      apply sub_eq_zero.mpr
      calc
        Γ i j k = Q i j k := sub_eq_zero.mp (hcancel i j k)
        _ = Q j i k := hsymm i j k
        _ = Γ j i k := (sub_eq_zero.mp (hcancel j i k)).symm
