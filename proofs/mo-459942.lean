import OMAStatements.S_mo_459942

open OMA.S_mo_459942
open Real Set

theorem OMA.solution : type_of% @OMA.S_mo_459942.main := by
  rintro ⟨u, hu, hode, C, hC, hb⟩
  have du : Differentiable ℝ u := hu.differentiable (by norm_num)
  have ddu : Differentiable ℝ (deriv u) := hu.differentiable_deriv_two
  let v : ℝ → ℝ := fun t => cosh t * u (sinh t)
  let g : ℝ → ℝ := fun t => sinh t * u (sinh t) + cosh t ^ 2 * deriv u (sinh t)
  have da (t : ℝ) : HasDerivAt (fun s => u (sinh s))
      (deriv u (sinh t) * cosh t) t :=
    (du (sinh t)).hasDerivAt.comp t (hasDerivAt_sinh t)
  have db (t : ℝ) : HasDerivAt (fun s => deriv u (sinh s))
      (deriv (deriv u) (sinh t) * cosh t) t :=
    (ddu (sinh t)).hasDerivAt.comp t (hasDerivAt_sinh t)
  have dv (t : ℝ) : HasDerivAt v (g t) t := by
    convert! (hasDerivAt_cosh t).mul (da t) using 1 <;> first | rfl | (simp [v, g]; ring)
  have hg (t : ℝ) : HasDerivAt g
      (cosh t * (cosh t ^ 2 * deriv (deriv u) (sinh t) +
        3 * sinh t * deriv u (sinh t) + u (sinh t))) t := by
    convert! ((hasDerivAt_sinh t).mul (da t)).add
      (((hasDerivAt_cosh t).pow 2).mul (db t)) using 1 <;> first | rfl | (simp [g]; ring)
  have hdvg : deriv v = g := funext fun t => (dv t).deriv
  have hc : ConcaveOn ℝ univ v := by
    apply concaveOn_univ_of_deriv2_nonpos
    · exact fun t => (dv t).differentiableAt
    · rw [hdvg]
      exact fun t => (hg t).differentiableAt
    · intro t
      change deriv (deriv v) t ≤ 0
      rw [hdvg, (hg t).deriv, cosh_sq']
      exact mul_nonpos_of_nonneg_of_nonpos (cosh_pos t).le (hode (sinh t))
  have upos (x : ℝ) : 0 < u x := by
    have hp : 0 < 1 / (x ^ 2 + 1) := by positivity
    have hm : 0 < C * u x := hp.trans_le (hb x).2
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hC.le hn)) hm
  have vpos (t : ℝ) : 0 < v t := mul_pos (cosh_pos t) (upos _)
  have vzero : v 0 = u 0 := by simp [v]
  have vbound (t : ℝ) : v t ≤ C / cosh t := by
    have h := (div_le_iff₀ hC).mp (hb (sinh t)).1
    rw [← cosh_sq] at h
    have h' := (le_div_iff₀ (by positivity : 0 < cosh t ^ 2)).mp
      (show u (sinh t) ≤ C / cosh t ^ 2 from by
        simpa [div_eq_mul_inv, mul_comm] using h)
    apply (le_div_iff₀ (cosh_pos t)).mpr
    simpa [v, pow_two, mul_assoc, mul_left_comm, mul_comm] using h'
  obtain ⟨t, ht⟩ := sinh_surjective (2 * C / u 0)
  have ht' : 2 * C / u 0 ≤ cosh t := by
    rw [← ht]
    exact (sinh_lt_cosh (x := t)).le
  have hcos := (div_le_iff₀ (upos 0)).mp ht'
  have hsmall : v t ≤ u 0 / 2 := by
    apply (vbound t).trans
    apply (div_le_iff₀ (cosh_pos t)).mpr
    linarith [show u 0 / 2 * cosh t = cosh t * u 0 / 2 by ring]
  have hm := hc.2 (mem_univ (0 : ℝ)) (mem_univ (2 * t))
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) * v 0 + (1 / 2 : ℝ) * v (2 * t) ≤ v t := by
    convert! hm using 1 <;> first | rfl | (simp [smul_eq_mul] <;> ring)
  linarith [vpos (2 * t), vzero]
