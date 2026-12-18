import OMAReductions.R_mo_393261_R1

-- Credit: @bigdegenenergy.

theorem OMA.solution : OMA.R_mo_393261_R1.H1 := by
  intro hlog a b w ha hb _ ha1 hw hd
  change ¬ IsAlgebraic ℚ (Complex.exp (b * w))
  intro hexp
  have hw0 : w ≠ 0 := by
    intro h
    apply ha1
    simpa [h] using hw.symm
  have hirr (r : ℚ) : b ≠ algebraMap ℚ ℂ r := by
    intro h
    rw [h, minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C] at hd
    omega
  let u : Fin 2 → ℂ := ![b * w, w]
  have hu : LinearIndependent ℚ u := by
    rw [linearIndependent_fin2]
    refine ⟨hw0, ?_⟩
    intro r hr
    change r • w = b * w at hr
    rw [Algebra.smul_def] at hr
    exact hirr r ((mul_right_cancel₀ hw0 hr).symm)
  have hui : AlgebraicIndependent ℚ u := hlog 2 u (by
    intro j
    fin_cases j
    · exact hexp
    · change IsAlgebraic ℚ (Complex.exp w)
      rwa [hw]) hu
  let p := minpoly ℚ b
  have hp2 : p.natDegree = 2 := hd
  have hp : p = Polynomial.X ^ 2 + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 0) := by
    have hdeg : p.degree ≤ 2 := Polynomial.natDegree_le_iff_degree_le.mp hp2.le
    have hlead : p.coeff 2 = 1 := by
      rw [← hp2]
      exact minpoly.monic hb.isIntegral
    simpa [hlead] using Polynomial.eq_quadratic_of_degree_le_two hdeg
  have hbroot : b ^ 2 + (↑(p.coeff 1) : ℂ) * b + (↑(p.coeff 0) : ℂ) = 0 := by
    have hh : Polynomial.aeval b p = 0 := minpoly.aeval ℚ b
    rw [hp] at hh
    simpa using hh
  let q : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.X 0 ^ 2 + MvPolynomial.C (p.coeff 1) * MvPolynomial.X 0 *
      MvPolynomial.X 1 + MvPolynomial.C (p.coeff 0) * MvPolynomial.X 1 ^ 2
  have hq : MvPolynomial.aeval u q = 0 := by
    simp [q, u]
    linear_combination w ^ 2 * hbroot
  have hz : q = 0 := hui (hq.trans (map_zero _).symm)
  have ht := congrArg (MvPolynomial.aeval (![1, 0] : Fin 2 → ℚ)) hz
  simp [q] at ht
