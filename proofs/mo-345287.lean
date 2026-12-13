import OMAStatements.S_mo_345287
import Mathlib.Tactic.NormNum

open OMA.S_mo_345287

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345287.main) := by
  intro hinj
  let u : ℂˣ := Units.mk0 (-1 : ℂ) (neg_ne_zero.mpr one_ne_zero)
  have hne : (1 : ℂˣ) ≠ u := by
    intro h
    have hc := congrArg (fun x : ℂˣ => (x : ℂ)) h
    change (1 : ℂ) = -1 at hc
    have hr := congrArg Complex.re hc
    norm_num at hr
  have heq : Finsupp.single (1 : ℂˣ) (1 : ℤ) = Finsupp.single u (1 : ℤ) := by
    apply hinj
    simp only [ccMap, Finsupp.liftAddHom_apply_single, AddMonoidHom.id_apply]
  have hv := congrArg (fun f : ℂˣ →₀ ℤ => f 1) heq
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hv
  exact one_ne_zero hv
