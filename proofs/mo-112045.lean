import OMAStatements.S_mo_112045

open OMA.S_mo_112045
open Filter Complex

namespace OMA.P_mo_112045

lemma second_derivative (A g : ℝ → ℝ) (hA : ContDiff ℝ 2 A)
    (hg : ContDiff ℝ 2 g) (t : ℝ) :
    deriv (deriv (fun x : ℝ => (A x : ℂ) * exp ((g x : ℂ) * I))) t =
      amplitudeTerm A g t * exp ((g t : ℂ) * I) := by
  have dA (x : ℝ) : HasDerivAt (fun y : ℝ => (A y : ℂ)) ((deriv A x : ℝ) : ℂ) x :=
    (hA.differentiable (by norm_num) x).hasDerivAt.ofReal_comp
  have dg (x : ℝ) : HasDerivAt (fun y : ℝ => (g y : ℂ)) ((deriv g x : ℝ) : ℂ) x :=
    (hg.differentiable (by norm_num) x).hasDerivAt.ofReal_comp
  have ddA (x : ℝ) : HasDerivAt (fun y : ℝ => ((deriv A y : ℝ) : ℂ))
      ((deriv (deriv A) x : ℝ) : ℂ) x :=
    (hA.differentiable_deriv_two x).hasDerivAt.ofReal_comp
  have ddg (x : ℝ) : HasDerivAt (fun y : ℝ => ((deriv g y : ℝ) : ℂ))
      ((deriv (deriv g) x : ℝ) : ℂ) x :=
    (hg.differentiable_deriv_two x).hasDerivAt.ofReal_comp
  have dE (x : ℝ) : HasDerivAt (fun y : ℝ => exp ((g y : ℂ) * I))
      (exp ((g x : ℂ) * I) * (((deriv g x : ℝ) : ℂ) * I)) x :=
    ((dg x).mul_const I).cexp
  have first :
      deriv (fun x : ℝ => (A x : ℂ) * exp ((g x : ℂ) * I)) =
      fun x : ℝ => (((deriv A x : ℝ) : ℂ) + (A x : ℂ) * (((deriv g x : ℝ) : ℂ) * I)) *
        exp ((g x : ℂ) * I) := by
    funext x
    calc
      _ = _ := ((dA x).mul (dE x)).deriv
      _ = _ := by ring
  have dB : HasDerivAt
      (fun x : ℝ => ((deriv A x : ℝ) : ℂ) + (A x : ℂ) * (((deriv g x : ℝ) : ℂ) * I))
      (((deriv (deriv A) t : ℝ) : ℂ) +
        (((deriv A t : ℝ) : ℂ) * (((deriv g t : ℝ) : ℂ) * I) +
          (A t : ℂ) * (((deriv (deriv g) t : ℝ) : ℂ) * I))) t :=
    (ddA t).add ((dA t).mul ((ddg t).mul_const I))
  rw [first]
  calc
    _ = _ := (dB.mul (dE t)).deriv
    _ = _ := by
      unfold amplitudeTerm
      linear_combination (A t : ℂ) * ((deriv g t : ℝ) : ℂ)^2 *
        exp ((g t : ℂ) * I) * Complex.I_sq

end OMA.P_mo_112045

open OMA.P_mo_112045

theorem OMA.solution : type_of% @OMA.S_mo_112045.main := by
  intro a A g L h hA hg _
  have hop (p : ℝ × ℝ) :
      laplacian (phaseField A g) p + a * phaseField A g p =
        amplitudeOperator a A g p * exp ((g p : ℂ) * I) := by
    unfold laplacian phaseField amplitudeOperator
    rw [second_derivative (fun x => A (x, p.2)) (fun x => g (x, p.2))
      (hA.comp (contDiff_prodMk_left p.2)) (hg.comp (contDiff_prodMk_left p.2)),
      second_derivative (fun y => A (p.1, y)) (fun y => g (p.1, y))
      (hA.comp (contDiff_prodMk_right p.1)) (hg.comp (contDiff_prodMk_right p.1))]
    ring
  have heq :
      (∀ p, laplacian (phaseField A g) p + a * phaseField A g p = 0) ↔
      (∀ p, amplitudeOperator a A g p = 0) := by
    simp only [hop, mul_eq_zero, Complex.exp_ne_zero, or_false]
  have hnorm : (fun p => ‖phaseField A g p‖) = (fun p => ‖A p‖) := by
    funext p
    simp only [phaseField, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
  have hlim : Tendsto (phaseField A g) (atTop : Filter (ℝ × ℝ)) (nhds 0) ↔
      Tendsto A (atTop : Filter (ℝ × ℝ)) (nhds 0) := by
    constructor
    · intro H
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      rw [← hnorm]
      exact tendsto_zero_iff_norm_tendsto_zero.mp H
    · intro H
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      rw [hnorm]
      exact tendsto_zero_iff_norm_tendsto_zero.mp H
  exact and_congr heq hlim
