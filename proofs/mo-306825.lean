import OMAStatements.S_mo_306825
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open OMA.S_mo_306825

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306825.main) := by
  rintro ⟨u, _, hu⟩
  have h : HasDerivAt pseudosphereRadius (-Real.exp (-u)) u := by
    unfold pseudosphereRadius
    simpa [Pi.neg_apply] using ((hasDerivAt_id' u).neg.exp)
  unfold parallelGeodesicCurvature at hu
  rw [h.deriv, neg_neg, pseudosphereRadius, div_self (Real.exp_ne_zero _)] at hu
  exact one_ne_zero hu
