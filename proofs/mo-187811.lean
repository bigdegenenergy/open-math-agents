import OMAStatements.S_mo_187811
import Mathlib.Tactic.Ring

open OMA.S_mo_187811

theorem OMA.solution : type_of% @OMA.S_mo_187811.main := by
  intro α m h ω w hw hww y z u
  let e : ℂ → ℂ := fun x => Complex.exp (-α * x)
  have he (x : ℂ) : HasDerivAt e (e x * -α) x := by
    have hlin : HasDerivAt (fun t : ℂ => -α * t) (-α) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (-α)
    exact hlin.cexp
  have hfirst : deriv y = fun x => deriv w (e x) * (e x * -α) := by
    funext x
    exact ((hw (e x)).hasDerivAt.comp x (he x)).deriv
  have hsecond : deriv (deriv y) z =
      (deriv (deriv w) (e z) * (e z * -α)) * (e z * -α) +
        deriv w (e z) * ((e z * -α) * -α) := by
    rw [hfirst]
    have hcomp : HasDerivAt (fun x => deriv w (e x))
        (deriv (deriv w) (e z) * (e z * -α)) z :=
      (hww (e z)).hasDerivAt.comp z (he z)
    exact (hcomp.mul (he z |>.mul_const (-α))).deriv
  rw [hsecond, congrFun hfirst z]
  dsimp only [y, u, e]
  ring
