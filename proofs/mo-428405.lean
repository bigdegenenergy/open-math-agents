import OMAStatements.S_mo_428405

open OMA.S_mo_428405

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_428405.main) := by
  rintro ⟨F, hF, hcomp⟩
  have identity_image (p : Point) : F (M13Arrow.identity p) = 1 := by
    have h : F (M13Arrow.identity p) = F (M13Arrow.identity p) * F (M13Arrow.identity p) := by
      simpa only [M13Arrow.comp, M13Arrow.identity, one_mul] using
        hcomp (M13Arrow.identity p) (M13Arrow.identity p) rfl
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  have h : M13Arrow.identity 0 = M13Arrow.identity 1 :=
    hF ((identity_image 0).trans (identity_image 1).symm)
  have hpoints : (0 : Point) = 1 := congrArg M13Arrow.source h
  exact (by decide : (0 : Point) ≠ 1) hpoints
