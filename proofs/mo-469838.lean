import OMAStatements.S_mo_469838

open OMA.S_mo_469838

namespace OMA.P_mo_469838

def edgeMatrix (p : Fin 4 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => p j.succ i - p 0 i

noncomputable def signedVolume (p : Fin 4 → Fin 3 → ℝ) : ℝ :=
  (edgeMatrix p).det

lemma mem_iff_signedVolume_ne_zero (p : Fin 4 → Fin 3 → ℝ) :
    p ∈ tetrahedronRealizations ↔ signedVolume p ≠ 0 := by
  change AffineIndependent ℝ p ↔ (edgeMatrix p).det ≠ 0
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p (0 : Fin 4),
    ← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_col_iff]
  symm
  apply linearIndependent_equiv' (finSuccAboveEquiv (0 : Fin 4))
  funext j i
  simp [edgeMatrix, Matrix.col, finSuccAboveEquiv_apply]

lemma continuous_signedVolume : Continuous signedVolume := by
  unfold signedVolume
  apply Continuous.matrix_det
  refine continuous_matrix fun i j => ?_
  change Continuous fun p : Fin 4 → Fin 3 → ℝ => p j.succ i - p 0 i
  fun_prop

noncomputable def placement (x : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![x, 0, 0], ![0, 1, 0], ![0, 0, 1]]

lemma signedVolume_placement (x : ℝ) : signedVolume (placement x) = x := by
  simp [signedVolume, edgeMatrix, Matrix.det_fin_three, placement,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

end OMA.P_mo_469838

open OMA.P_mo_469838

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469838.main) := by
  intro h
  have hneg : (placement (-1)) ∈ tetrahedronRealizations := by
    rw [mem_iff_signedVolume_ne_zero, signedVolume_placement]
    norm_num
  have hpos : (placement 1) ∈ tetrahedronRealizations := by
    rw [mem_iff_signedVolume_ne_zero, signedVolume_placement]
    norm_num
  have hbetween : (0 : ℝ) ∈ Set.Icc (signedVolume (placement (-1)))
      (signedVolume (placement 1)) := by
    rw [signedVolume_placement, signedVolume_placement]
    norm_num
  obtain ⟨p, hp, hzero⟩ :=
    h.2.intermediate_value hneg hpos continuous_signedVolume.continuousOn hbetween
  exact (mem_iff_signedVolume_ne_zero p).mp hp hzero
