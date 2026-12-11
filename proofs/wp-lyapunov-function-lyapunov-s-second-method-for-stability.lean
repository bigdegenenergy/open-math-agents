import OMAStatements.S_wp_lyapunov_function_lyapunov_s_second_method_for_stability

open OMA.S_wp_lyapunov_function_lyapunov_s_second_method_for_stability
open Set Filter
open scoped Topology

namespace OMA.P_wp_lyapunov_function_lyapunov_s_second_method_for_stability

lemma no_positive (y : ℝ → ℝ) (hy : ∀ t, HasDerivAt y (y t ^ 2) t)
    (a : ℝ) : y a ≤ 0 := by
  by_contra! ha
  have hm : Monotone y := monotone_of_deriv_nonneg
    (fun t => (hy t).differentiableAt) (fun t => by rw [(hy t).deriv]; positivity)
  have hp : ∀ t ∈ Ici a, 0 < y t := fun t ht => ha.trans_le (hm ht)
  let g : ℝ → ℝ := fun t => (y t)⁻¹ + t
  have hd : ∀ t ∈ Ici a, HasDerivAt g 0 t := by
    intro t ht
    have hne := (hp t ht).ne'
    have h := ((hy t).inv hne).add (hasDerivAt_id' t)
    have he : -(y t ^ 2) / y t ^ 2 + 1 = 0 := by
      field_simp [hne] <;> ring
    rw [he] at h
    exact h
  have hg : AntitoneOn g (Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
  let b := a + (y a)⁻¹ + 1
  have hab : a ≤ b := by dsimp [b]; linarith [inv_pos.mpr ha]
  have hh := hg (mem_Ici.mpr (le_refl a)) (mem_Ici.mpr hab) hab
  have hb := inv_pos.mpr (hp b hab)
  dsimp [g, b] at hh
  dsimp [b] at hb
  linarith

lemma smooth_square : ContDiff ℝ 1 (fun x : Fin 1 → ℝ => fun i => x i ^ 2) := by
  apply contDiff_pi.mpr
  intro i
  exact (contDiff_apply ℝ ℝ i).pow 2

def sys : AutonomousODE 1 where
  f x i := x i ^ 2
  continuous_f := smooth_square.continuous
  locallyLipschitz_f x := smooth_square.contDiffAt.exists_lipschitzOnWith
  equilibrium := by ext i; simp

lemma stable_sys : LyapunovStable sys := by
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro γ hγ hsmall t ht
  apply lt_of_le_of_lt _ hsmall
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (γ 0))).mpr
  intro i
  have hdi : ∀ u, HasDerivAt (fun v => γ v i) ((γ u i) ^ 2) u :=
    fun u => (hasDerivAt_pi.mp (hγ u)) i
  have hm : Monotone (fun v => γ v i) := monotone_of_deriv_nonneg
    (fun u => (hdi u).differentiableAt) (fun u => by rw [(hdi u).deriv]; positivity)
  have hnt := no_positive (fun v => γ v i) hdi t
  have hn0 := no_positive (fun v => γ v i) hdi 0
  have hle := hm ht
  calc
    ‖γ t i‖ ≤ ‖γ 0 i‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hnt, abs_of_nonpos hn0]
      exact neg_le_neg hle
    _ ≤ ‖γ 0‖ := norm_le_pi_norm (γ 0) i

lemma no_lyapunov : ¬ ∃ V : (Fin 1 → ℝ) → ℝ, IsLyapunovFunction sys V := by
  rintro ⟨V, hV, hV0, ⟨U, hU, hpos⟩, W, hW, hnonpos⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hW)
  let p : ℝ → Fin 1 → ℝ := fun t _ => t
  let g : ℝ → ℝ := fun t => V (p t)
  have hp : ∀ t, HasDerivAt p (fun _ => 1) t := by
    intro t
    exact hasDerivAt_pi.mpr (fun i => hasDerivAt_id' t)
  have hd : ∀ t, HasDerivAt g ((fderiv ℝ V (p t)) (fun _ => 1)) t := by
    intro t
    exact ((hV.differentiable (by norm_num) (p t)).hasFDerivAt).comp_hasDerivAt t (hp t)
  have hm : ∀ t ∈ Icc 0 (r/2), p t ∈ U ∩ W := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [p]
    rw [pi_norm_const, Real.norm_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2]
  have hg : AntitoneOn g (Icc 0 (r/2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (r/2))
    · exact fun t ht => (hd t).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t).deriv]
      have ht0 : 0 < t := by rw [interior_Icc] at ht; exact ht.1
      have hh := hnonpos (p t) (hm t (interior_subset ht)).2
      have hscale : sys.f (p t) = t ^ 2 • (fun _ : Fin 1 => (1 : ℝ)) := by
        ext i
        simp [sys, p]
      rw [hscale, map_smul] at hh
      change t ^ 2 * (fderiv ℝ V (p t)) (fun _ => 1) ≤ 0 at hh
      exact nonpos_of_mul_nonpos_right hh (sq_pos_of_pos ht0)
  have hhalf : r/2 ∈ Icc (0 : ℝ) (r/2) := ⟨by linarith, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc 0 (r/2) := ⟨le_rfl, by linarith⟩
  have hne : p (r/2) ≠ 0 := by
    intro h
    have hh := congrFun h (0 : Fin 1)
    change r/2 = 0 at hh
    linarith
  have h := hg h0 hhalf (by linarith)
  have hpos' := hpos (p (r/2)) (hm (r/2) hhalf).1 hne
  change V (p (r/2)) ≤ V 0 at h
  linarith

end OMA.P_wp_lyapunov_function_lyapunov_s_second_method_for_stability

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_lyapunov_function_lyapunov_s_second_method_for_stability.main) := by
  intro h
  open OMA.P_wp_lyapunov_function_lyapunov_s_second_method_for_stability in
  exact no_lyapunov ((h 1 sys).1.mp stable_sys)
