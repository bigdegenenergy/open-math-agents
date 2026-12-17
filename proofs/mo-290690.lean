import OMAStatements.S_mo_290690

open OMA.S_mo_290690

namespace OMA.P_mo_290690

private def family (t : ℂ) : Coordinates := ![t, 0, 1]

private theorem family_zero_good : family 0 ∈ goodCycles := by
  rintro ⟨p, _, hp⟩
  have h : p 0 ∈ support (family 0) ∩ divisor := hp ⟨0, rfl⟩
  have hd : p 0 0 = 0 := h.2
  have hs := h.1
  simp [support, family, hd] at hs

private theorem family_nonzero_bad {t : ℂ} (ht : t ≠ 0) : family t ∈ goodCyclesᶜ := by
  change ¬ (¬ ∃ p : Fin 2 → Coordinates,
    AffineIndependent ℂ p ∧ Set.range p ⊆ support (family t) ∩ divisor)
  intro h
  let p : Coordinates := ![0, t⁻¹, 0]
  let q : Coordinates := ![0, t⁻¹, 1]
  have hpq : p ≠ q := by
    intro he
    have hc := congrFun he (2 : Fin 3)
    change (0 : ℂ) = 1 at hc
    exact zero_ne_one hc
  apply h
  refine ⟨![p, q], affineIndependent_of_ne ℂ hpq, ?_⟩
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> simp [support, divisor, family, p, q, mul_inv_cancel₀ ht]

private noncomputable def restrict (f : MvPolynomial (Fin 3) ℂ) : Polynomial ℂ :=
  MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0, 1] f

private theorem eval_restrict (f : MvPolynomial (Fin 3) ℂ) (t : ℂ) :
    (restrict f).eval t = MvPolynomial.eval (family t) f := by
  change Polynomial.evalRingHom t (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0, 1] f) = _
  rw [MvPolynomial.eval₂_comp_left]
  have hcoeff : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by
    apply RingHom.ext
    intro z
    change (Polynomial.C z).eval t = z
    simp
  have hvars : (Polynomial.evalRingHom t : Polynomial ℂ → ℂ) ∘ ![Polynomial.X, 0, 1] =
      family t := by
    funext i
    fin_cases i <;> simp [family, Polynomial.coe_evalRingHom]
  rw [hcoeff, hvars, MvPolynomial.eval₂_id]

theorem chart_not_open : ¬ IsZariskiOpen goodCycles := by
  rintro ⟨equations, hclosed⟩
  have hzero : family 0 ∈ goodCyclesᶜ := by
    rw [hclosed]
    intro f hf
    have hfzero : restrict f = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply (Set.finite_singleton (0 : ℂ)).infinite_compl.mono
      intro t ht
      have hbad := family_nonzero_bad (show t ≠ 0 from ht)
      rw [hclosed] at hbad
      change (restrict f).eval t = 0
      rw [eval_restrict]
      exact hbad f hf
    rw [← eval_restrict, hfzero, Polynomial.eval_zero]
  exact hzero family_zero_good

end OMA.P_mo_290690

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290690.main) :=
  OMA.P_mo_290690.chart_not_open
