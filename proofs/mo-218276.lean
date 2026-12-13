import OMAStatements.S_mo_218276

open OMA.S_mo_218276

theorem OMA.solution : type_of% @OMA.S_mo_218276.main := by
  intro m ζ_P lam mu detS hdiff hlam hmu hdet hprod
  dsimp only
  have powerDeriv (a : ℝ) (ha : 0 < a) :
      HasDerivAt (fun s : ℝ => a ^ (-s)) (-Real.log a) 0 := by
    simpa using (hasDerivAt_neg' (x := (0 : ℝ))).const_rpow ha
  have termDeriv (i : Fin m) :
      HasDerivAt (fun s : ℝ => mu i ^ (-s) - lam i ^ (-s))
        (Real.log (lam i) - Real.log (mu i)) 0 := by
    have h := (powerDeriv (mu i) (hmu i)).sub (powerDeriv (lam i) (hlam i))
    rw [show -Real.log (mu i) - -Real.log (lam i) =
      Real.log (lam i) - Real.log (mu i) by ring] at h
    exact h
  have sumDeriv :
      HasDerivAt (fun s : ℝ => ∑ i : Fin m, (mu i ^ (-s) - lam i ^ (-s)))
        (∑ i : Fin m, (Real.log (lam i) - Real.log (mu i))) 0 :=
    HasDerivAt.fun_sum fun i _ => termDeriv i
  have logs := congrArg Real.log hprod
  rw [Real.log_mul hdet.ne' (Finset.prod_ne_zero_iff.mpr fun i _ => (hlam i).ne'),
    Real.log_prod (fun i _ => (hmu i).ne'),
    Real.log_prod (fun i _ => (hlam i).ne')] at logs
  have sumLogs : (∑ i : Fin m, (Real.log (lam i) - Real.log (mu i))) = -Real.log detS := by
    rw [Finset.sum_sub_distrib]
    calc
      _ = (∑ i : Fin m, Real.log (lam i)) -
          (Real.log detS + ∑ i : Fin m, Real.log (lam i)) := by rw [logs]
      _ = _ := by ring
  have perturbedDeriv := hdiff.hasDerivAt.fun_add sumDeriv
  have derivEq : deriv (fun s : ℝ => ζ_P s + ∑ i : Fin m, (mu i ^ (-s) - lam i ^ (-s))) 0 =
      deriv ζ_P 0 - Real.log detS := by
    rw [perturbedDeriv.deriv, sumLogs, sub_eq_add_neg]
  refine ⟨perturbedDeriv.differentiableAt, derivEq, ?_⟩
  unfold detZeta
  rw [derivEq, show -(deriv ζ_P 0 - Real.log detS) = Real.log detS + -deriv ζ_P 0 by ring,
    Real.exp_add, Real.exp_log hdet]
