import OMAStatements.S_mo_246926

open OMA.S_mo_246926

theorem OMA.solution : type_of% @OMA.S_mo_246926.main := by
  constructor
  · intro G M _ _ _ _ x y S r hSlice hBall hSingular g
    by_contra! hDist
    have hz : g⁻¹ • y ∈ S := hBall (Metric.mem_ball.mpr (by
      rw [← dist_smul g (g⁻¹ • y) x, ← mul_smul, mul_inv_cancel, one_smul, dist_comm]
      exact hDist))
    apply hSingular g
    intro h hh
    have hFix := MulAction.mem_stabilizer_iff.mp hh
    rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, Subgroup.mem_map_equiv,
      MulAut.conj_symm_apply]
    apply hSlice.2.2 _ _ hz
    rw [mul_smul, mul_smul, ← mul_smul g g⁻¹, mul_inv_cancel, one_smul, hFix]
    exact hz
  · rintro ⟨ε, hε, hUniform⟩
    let x : ℂ := ((ε / 2 : ℝ) : ℂ)
    have hx : x ≠ 0 := by
      dsimp [x]
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    obtain ⟨S, hSlice, hBall⟩ := hUniform x hx
    have hZero : (0 : ℂ) ∈ S := hBall (Metric.mem_ball'.mpr (by
      rw [dist_zero_right]
      dsimp [x]
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith))
    have hNeg : (-1 : Circle) ∈ MulAction.stabilizer Circle x :=
      hSlice.2.2 (-1) 0 hZero (by simpa [Circle.smul_def] using hZero)
    have hFix := MulAction.mem_stabilizer_iff.mp hNeg
    have heq : -x = x := by simpa [Circle.smul_def] using hFix
    exact hx (neg_eq_self.mp heq)
