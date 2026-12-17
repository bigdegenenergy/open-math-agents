import OMAStatements.S_mo_71989

open OMA.S_mo_71989

namespace OMA.P_mo_71989

noncomputable def circle : Curve := ![Real.cos, Real.sin, fun _ => 0]

lemma velocity_x (t : ℝ) : velocity circle t 0 = -Real.sin t := by
  change deriv Real.cos t = _
  exact (Real.hasDerivAt_cos t).deriv

lemma velocity_y (t : ℝ) : velocity circle t 1 = Real.cos t := by
  change deriv Real.sin t = _
  exact (Real.hasDerivAt_sin t).deriv

lemma velocity_z (t : ℝ) : velocity circle t 2 = 0 := by
  change deriv (fun _ : ℝ => (0 : ℝ)) t = 0
  simp

lemma acceleration_x (t : ℝ) : acceleration circle t 0 = -Real.cos t := by
  have h : (fun s : ℝ => -Real.sin s) = -Real.sin := rfl
  simp only [acceleration, velocity_x, h]
  exact (Real.hasDerivAt_sin t).neg.deriv

lemma acceleration_y (t : ℝ) : acceleration circle t 1 = -Real.sin t := by
  simpa only [acceleration, velocity_y] using (Real.hasDerivAt_cos t).deriv

lemma acceleration_z (t : ℝ) : acceleration circle t 2 = 0 := by
  simp [acceleration, velocity_z]

lemma circle_on_rail : RailLaw Set.univ circle := by
  intro t _
  refine ⟨![-Real.cos t, -Real.sin t, 1], ?_, ?_⟩
  · rw [dot, velocity_x, velocity_y, velocity_z]
    change -Real.cos t * -Real.sin t + -Real.sin t * Real.cos t + 1 * 0 = 0
    ring
  · intro i
    fin_cases i
    · change acceleration circle t 0 = 0 + -Real.cos t
      simp [acceleration_x]
    · change acceleration circle t 1 = 0 + -Real.sin t
      simp [acceleration_y]
    · change acceleration circle t 2 = -1 + 1
      simp [acceleration_z]

end OMA.P_mo_71989

open OMA.P_mo_71989

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71989.main) := by
  intro h
  have smooth : ∀ i : Fin 3, ContDiffOn ℝ ⊤ (circle i) Set.univ := by
    intro i
    fin_cases i
    · exact Real.contDiff_cos.contDiffOn
    · exact Real.contDiff_sin.contDiffOn
    · exact contDiff_const.contDiffOn
  have moving (t : ℝ) (_ : t ∈ (Set.univ : Set ℝ)) : velocity circle t ≠ 0 := by
    intro hv
    have hx : -Real.sin t = 0 := (velocity_x t).symm.trans
      (congrArg (fun v : Fin 3 → ℝ => v 0) hv)
    have hy : Real.cos t = 0 := (velocity_y t).symm.trans
      (congrArg (fun v : Fin 3 → ℝ => v 1) hv)
    nlinarith [Real.sin_sq_add_cos_sq t]
  have post : PostLaw Set.univ circle :=
    (h Set.univ circle isOpen_univ inferInstance Set.univ_nonempty smooth moving).mpr circle_on_rail
  have hx := post 0 (Set.mem_univ 0) 0
  rw [acceleration_x, velocity_x, Real.cos_zero, Real.sin_zero, neg_zero, mul_zero] at hx
  norm_num at hx
