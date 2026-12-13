import OMAStatements.S_mo_454573

open OMA.S_mo_454573

theorem OMA.solution : type_of% @OMA.S_mo_454573.main := by
  intro V hV _
  have h : deriv (gibbs V) = -(fun t => gibbs V t * deriv V t) := by
    funext x
    have hx : HasDerivAt V (deriv V x) x := (hV x).hasDerivAt
    change deriv (fun t => Real.exp (-V t)) x = -(Real.exp (-V x) * deriv V x)
    simpa only [Pi.neg_apply, mul_neg] using hx.neg.exp.deriv
  constructor
  · intro x
    rw [h, Pi.neg_apply, add_neg_cancel]
  · intro x
    rw [h, deriv.neg, add_neg_cancel]
