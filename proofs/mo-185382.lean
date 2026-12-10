import OMAStatements.S_mo_185382

open OMA.S_mo_185382
open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_185382.main := by
  intro Φ hΦ h0 h1 hp hnc δ hδ
  have hp' : ContDiff ℝ 1 (deriv Φ) := hΦ.deriv'
  have hd : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  have hd' : Differentiable ℝ (deriv Φ) := hp'.differentiable (by norm_num)
  have hc : Continuous Φ := hΦ.continuous
  have hc' : Continuous (deriv Φ) := hp'.continuous
  have hc'' : Continuous (deriv (deriv Φ)) := hp'.continuous_deriv (by norm_num)
  let F : ℝ × ℝ → ℝ := fun z => Φ z.2 * Real.exp (z.1 * Φ z.2)
  let H : ℝ × ℝ → ℝ := fun z =>
    deriv Φ z.2 * (1 + z.1 * Φ z.2) * Real.exp (z.1 * Φ z.2)
  have hF : Continuous (fun z : ℝ × ℝ => |F z - Φ z.2|) := by
    dsimp [F]
    fun_prop
  have hH : Continuous (fun z : ℝ × ℝ => |H z - deriv Φ z.2|) := by
    dsimp [H]
    fun_prop
  let U : Set (ℝ × ℝ) := {z | |F z - Φ z.2| < δ ∧ |H z - deriv Φ z.2| < δ}
  have hU : IsOpen U := (isOpen_lt hF continuous_const).inter (isOpen_lt hH continuous_const)
  have hsub : ({0} : Set ℝ) ×ˢ Icc (0:ℝ) 1 ⊆ U := by
    rintro ⟨s,x⟩ ⟨hs,hx⟩
    have hs' : s = 0 := hs
    subst s
    simpa [U, F, H] using And.intro hδ hδ
  obtain ⟨V,W,hV,hW,hV0,hWI,hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hU hsub
  obtain ⟨ε,hε,hεV⟩ := Metric.isOpen_iff.mp hV 0 (hV0 (by simp))
  let s : ℝ := ε / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hsV : s ∈ V := by
    apply hεV
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs]
    dsimp [s]
    linarith
  let u : ℝ → ℝ := fun x => Φ x * Real.exp (s * Φ x)
  have hu : ContDiff ℝ 2 u := by
    dsimp [u]
    fun_prop
  have he (x : ℝ) : HasDerivAt (fun y => Real.exp (s * Φ y))
      (Real.exp (s * Φ x) * (s * deriv Φ x)) x :=
    ((hd x).hasDerivAt.const_mul s).exp
  have hu' (x : ℝ) : deriv u x =
      deriv Φ x * (1 + s * Φ x) * Real.exp (s * Φ x) := by
    have h := ((hd x).hasDerivAt.mul (he x)).deriv
    change deriv u x = _ at h
    rw [h]
    ring
  have hu'' (x : ℝ) : deriv (deriv u) x =
      (deriv (deriv Φ) x * (1 + s * Φ x) +
        s * (deriv Φ x)^2 * (2 + s * Φ x)) * Real.exp (s * Φ x) := by
    have h := (((hd' x).hasDerivAt.mul
      (((hd x).hasDerivAt.const_mul s).const_add 1)).mul (he x)).deriv
    change deriv (fun y => deriv Φ y * (1 + s * Φ y) * Real.exp (s * Φ y)) x = _ at h
    rw [show deriv u = (fun y => deriv Φ y * (1 + s * Φ y) * Real.exp (s * Φ y)) from
      funext hu', h]
    simp only [Pi.mul_apply]
    ring
  refine ⟨u, hu, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu', h0]; ring
  · rw [hu', h1]; ring
  · exact fun x hx => mul_pos (hp x hx) (Real.exp_pos _)
  · intro x hx
    have h : (s,x) ∈ U := hVW ⟨hsV,hWI hx⟩
    rw [hu']
    exact h
  let G : ℝ → ℝ := fun x => deriv Φ x * (Real.exp (s * Φ x) + 1 + s * Φ x)
  let A : ℝ → ℝ := fun x =>
    deriv (deriv Φ) x * (Real.exp (s * Φ x) + 1 + s * Φ x) +
      s * (Real.exp (s * Φ x) + 1) * (deriv Φ x)^2
  let B : ℝ → ℝ := fun x =>
    s * (Real.exp (s * Φ x) - 1 - s * Φ x) * (deriv Φ x)^2
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hB : Continuous B := by dsimp [B]; fun_prop
  have hGA (x : ℝ) : HasDerivAt G (A x) x := by
    have h := (hd' x).hasDerivAt.mul
      (((he x).add_const 1).add ((hd x).hasDerivAt.const_mul s))
    change HasDerivAt G _ x at h
    convert h using 1 <;> dsimp [A] <;> ring
  have hAz : (∫ x in (0:ℝ)..1, A x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hGA x)
      (hA.intervalIntegrable 0 1)]
    simp [G,h0,h1]
  have hcoeff (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      0 < s * (Real.exp (s * Φ x) - 1 - s * Φ x) := by
    have he' := Real.add_one_lt_exp (mul_pos hs (hp x hx)).ne'
    exact mul_pos hs (by linarith)
  have hBpos : 0 < ∫ x in (0:ℝ)..1, B x := by
    apply intervalIntegral.integral_pos (by norm_num) hB.continuousOn
    · intro x hx
      exact mul_nonneg (hcoeff x (Ioc_subset_Icc_self hx)).le (sq_nonneg _)
    · obtain ⟨x,hx,hx'⟩ := hnc
      exact ⟨x,hx,mul_pos (hcoeff x hx) (sq_pos_of_ne_zero hx')⟩
  have heq : (∫ x in (0:ℝ)..1, (u x * (deriv (deriv Φ) x / Φ x) +
      Φ x * (deriv (deriv u) x / u x))) = ∫ x in (0:ℝ)..1, (A x - B x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Icc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hx
    have hn := (hp x hx').ne'
    have hne := (Real.exp_pos (s * Φ x)).ne'
    change u x * (deriv (deriv Φ) x / Φ x) + Φ x * (deriv (deriv u) x / u x) = A x - B x
    rw [hu'']
    dsimp [u,A,B]
    field_simp
    <;> ring
  rw [heq, intervalIntegral.integral_sub (hA.intervalIntegrable 0 1)
    (hB.intervalIntegrable 0 1), hAz]
  linarith
