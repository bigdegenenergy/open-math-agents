import OMAStatements.S_mo_422802

open OMA.S_mo_422802

theorem OMA.solution : type_of% @OMA.S_mo_422802.main := by
  intro d A χ hA hχ μ ν x
  have hd : DifferentiableAt ℝ (fderiv ℝ χ) x :=
    (hχ.fderiv_right (m := 1) (by norm_num)).differentiable_one x
  have hp (j : Fin d) : DifferentiableAt ℝ (partialD j χ) x :=
    hd.clm_apply (differentiableAt_const (Pi.single j 1))
  have hadd (i j : Fin d) :
      partialD i (gaugeTransform A χ j) x =
        partialD i (A j) x + partialD i (partialD j χ) x := by
    unfold gaugeTransform
    change fderiv ℝ (A j + partialD j χ) x (Pi.single i 1) = _
    rw [fderiv_add ((hA j).differentiable_one x) (hp j)]
    rfl
  have hmixed (i j : Fin d) :
      partialD i (partialD j χ) x =
        fderiv ℝ (fderiv ℝ χ) x (Pi.single i 1) (Pi.single j 1) := by
    unfold partialD
    rw [fderiv_clm_apply hd (differentiableAt_const (Pi.single j 1))]
    simp [ContinuousLinearMap.flip_apply]
  have hs : IsSymmSndFDerivAt ℝ χ x :=
    hχ.contDiffAt.isSymmSndFDerivAt (by simp)
  constructor
  · unfold fieldStrength
    rw [hadd μ ν, hadd ν μ, hmixed μ ν, hmixed ν μ, hs.eq (Pi.single μ 1) (Pi.single ν 1)]
    exact add_sub_add_right_eq_sub _ _ _
  · unfold fieldStrength
    exact (neg_sub _ _).symm
