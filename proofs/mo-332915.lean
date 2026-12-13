import OMAStatements.S_mo_332915
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Operator.Banach

open OMA.S_mo_332915

theorem OMA.solution : type_of% @OMA.S_mo_332915.main := by
  have htotal : IsTotallyDisconnected cantorSet :=
    totallyDisconnectedSpace_subtype_iff.mp
      (cantorSetHomeomorphNatToBool.isEmbedding.isTotallyDisconnected_range.mp
        (isTotallyDisconnected_of_totallyDisconnectedSpace _))
  have hreal : interior cantorSet = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hy : x + r / 2 ∈ Metric.ball x r := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith
    have heq := htotal _ hball Metric.isPreconnected_ball hy (Metric.mem_ball_self hr)
    linarith
  have him : IsOpenMap (Complex.imCLM : ℂ → ℝ) :=
    Complex.imCLM.isOpenMap fun y => ⟨⟨0, y⟩, rfl⟩
  have hsub : Complex.ofReal '' cantorSet ⊆ (Complex.imCLM : ℂ → ℝ) ⁻¹' ({0} : Set ℝ) := by
    rintro z ⟨x, hx, rfl⟩
    simp [Complex.imCLM_apply]
  have hcomplex : interior (Complex.ofReal '' cantorSet) = ∅ := by
    have h := interior_mono hsub
    rw [← him.preimage_interior_eq_interior_preimage Complex.imCLM.continuous,
      interior_singleton, Set.preimage_empty] at h
    exact Set.eq_empty_iff_forall_notMem.mpr fun z hz => h hz
  exact ⟨⟨isClosed_cantorSet, hreal⟩,
    ⟨isClosed_cantorSet.isOpen_compl, interior_eq_empty_iff_dense_compl.mp hreal⟩,
    ⟨(isCompact_cantorSet.image Complex.continuous_ofReal).isClosed.isOpen_compl,
      interior_eq_empty_iff_dense_compl.mp hcomplex⟩⟩
