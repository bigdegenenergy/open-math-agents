import OMAStatements.S_mo_388985

open OMA.S_mo_388985

namespace OMA.P_mo_388985

lemma curvature_closed {U : Set Spacetime} (hU : IsOpen U)
    {W : Form 1} (hW : ContDiffOn ℝ 2 W U) {x : Spacetime} (hx : x ∈ U) :
    extDerivWithin (extDerivWithin W U) U x = 0 := by
  have hxClosure : x ∈ closure (interior U) := by
    rw [hU.interior_eq]
    exact subset_closure hx
  exact extDerivWithin_extDerivWithin_apply
    (hW.contDiffWithinAt hx) (by simp) hU.uniqueDiffOn hxClosure hx

end OMA.P_mo_388985

theorem OMA.solution : type_of% @OMA.S_mo_388985.main := by
  intro U hU star hstar A V hA hV F Kₑ Kₘ hF hdual hmagnetic helectric
  have hstarF : Set.EqOn (fun x ↦ star x (F x)) ((-1 : ℝ) • extDerivWithin V U) U := by
    intro x hx
    change star x (F x) = (-1 : ℝ) • extDerivWithin V U x
    rw [hdual hx, hstar x hx, neg_one_smul]
  constructor
  · intro x hx
    change Kₑ x = 0
    calc
      Kₑ x = extDerivWithin (fun y ↦ star y (F y)) U x := (helectric hx).symm
      _ = extDerivWithin ((-1 : ℝ) • extDerivWithin V U) U x :=
        extDerivWithin_congr' hstarF hx
      _ = (-1 : ℝ) • extDerivWithin (extDerivWithin V U) U x :=
        extDerivWithin_smul _ _ (hU.uniqueDiffOn x hx)
      _ = 0 := by rw [OMA.P_mo_388985.curvature_closed hU hV hx, smul_zero]
  · intro x hx
    change Kₘ x = 0
    calc
      Kₘ x = extDerivWithin F U x := (hmagnetic hx).symm
      _ = extDerivWithin (extDerivWithin A U) U x :=
        extDerivWithin_congr' hF hx
      _ = 0 := OMA.P_mo_388985.curvature_closed hU hA hx
