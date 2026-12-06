import OMAStatements.S_mo_302636

open OMA.S_mo_302636

namespace OMA.P_mo_302636

lemma hd (a b : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (a * (y:ℂ) + b)) (a * Complex.exp (a * x + b)) x := by
  have h := (((hasDerivAt_id x).ofReal_comp).const_mul a).add_const b
  have h2 := h.cexp
  exact h2.congr_deriv (by rw [Complex.ofReal_one, mul_one]; exact mul_comm _ a)

lemma dE (a b : ℂ) : deriv (fun y : ℝ => Complex.exp (a * (y:ℂ) + b))
    = fun x : ℝ => a * Complex.exp (a * (x:ℂ) + b) := funext fun x => (hd a b x).deriv

lemma dE2 (a b : ℂ) : deriv (fun y : ℝ => a * Complex.exp (a * (y:ℂ) + b))
    = fun x : ℝ => a * (a * Complex.exp (a * (x:ℂ) + b)) := funext fun x => ((hd a b x).const_mul a).deriv

end OMA.P_mo_302636

open OMA.P_mo_302636 in
theorem OMA.solution : type_of% @OMA.S_mo_302636.main := by
  intro T hT
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x t
    have h1 : (fun z : ℝ => f0 z t)
        = fun z : ℝ => Complex.exp (Complex.I * (z:ℂ) + (-(Complex.I * t))) := by
      funext z; simp only [f0]; ring_nf
    have h2 : (fun s : ℝ => f0 x s)
        = fun s : ℝ => Complex.exp ((-Complex.I) * (s:ℂ) + Complex.I * x) := by
      funext s; simp only [f0]; ring_nf
    have h3 : f0 x t = Complex.exp (Complex.I * (x:ℂ) + (-(Complex.I * t))) := congrFun h1 x
    rw [h1, dE, dE2, h2, dE]
    beta_reduce
    have e : Complex.I * (x:ℂ) + -(Complex.I * t) = -Complex.I * (t:ℂ) + Complex.I * x := by ring
    rw [h3, e]
    simp only [g0]
    push_cast
    ring
  · intro x t
    set c : ℂ := ((1 + 2 * Real.pi / T : ℝ) : ℂ) with hc
    have h1 : (fun z : ℝ => f1 T z t)
        = fun z : ℝ => Complex.exp (Complex.I * (z:ℂ) + (-(Complex.I * c * t))) := by
      funext z; simp only [f1, hc]; ring_nf
    have h2 : (fun s : ℝ => f1 T x s)
        = fun s : ℝ => Complex.exp ((-Complex.I * c) * (s:ℂ) + Complex.I * x) := by
      funext s; simp only [f1, hc]; ring_nf
    have h3 : f1 T x t = Complex.exp (Complex.I * (x:ℂ) + (-(Complex.I * c * t))) := congrFun h1 x
    rw [h1, dE, dE2, h2, dE]
    beta_reduce
    have e : Complex.I * (x:ℂ) + -(Complex.I * c * t) = -Complex.I * c * (t:ℂ) + Complex.I * x := by
      ring
    rw [h3, e]
    simp only [g1, hc]
    push_cast
    linear_combination ((2 * (Real.pi:ℂ) / (T:ℂ)) *
      Complex.exp (-Complex.I * (1 + 2 * (Real.pi:ℂ) / (T:ℂ)) * (t:ℂ) + Complex.I * x)) * Complex.I_sq
  · intro x
    simp [f0, f1]
  · intro x
    have hT0 : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have e : Complex.I * ((x:ℂ) - ((1 + 2 * Real.pi / T : ℝ) : ℂ) * (T:ℂ))
        = Complex.I * ((x:ℂ) - (T:ℂ)) - 2 * Real.pi * Complex.I := by
      push_cast
      field_simp
      ring
    simp only [f0, f1]
    rw [e, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  · intro h
    have h0 := congrFun h 0
    simp only [g0, g1] at h0
    have : 0 < 2 * Real.pi / T := by positivity
    linarith
