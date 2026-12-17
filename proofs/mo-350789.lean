import OMAStatements.S_mo_350789

open OMA.S_mo_350789

theorem OMA.solution : type_of% @OMA.S_mo_350789.main := by
  intro Γ hΓ k hk F hF hf f R hR r
  have hd := CuspForm.differentiable_Λ hk f
  have hm (n : ℕ) :
      moment f ((k : ℂ) / 2) R n =
        (2 * (Real.pi : ℂ) * Complex.I / (n.factorial : ℂ)) •
          iteratedDeriv n (ModularForm.Λ hk f) ((k : ℂ) / 2) := by
    unfold moment
    rw [← CuspForm.Λ_eq_mellin hk f]
    exact hd.differentiableOn.circleIntegral_one_div_sub_center_pow_smul hR n
  have hc (n : ℕ) : 2 * (Real.pi : ℂ) * Complex.I / (n.factorial : ℂ) ≠ 0 :=
    div_ne_zero Complex.two_pi_I_ne_zero (by exact_mod_cast n.factorial_ne_zero)
  constructor
  · intro h n hn
    rw [hm, h n hn, smul_zero]
  · intro h n hn
    have hz := h n hn
    rw [hm, smul_eq_mul, mul_eq_zero] at hz
    exact hz.resolve_left (hc n)
