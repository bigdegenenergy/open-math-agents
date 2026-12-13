import OMAStatements.S_mo_294333
import Mathlib.Analysis.Calculus.Deriv.Mul

open OMA.S_mo_294333

theorem OMA.solution : type_of% @OMA.S_mo_294333.main := by
  constructor
  · intro n Λ a u v x hsymm hu hv hfu hfv
    have hcross :
        (∑ i : Fin n, partialDeriv i v x * flux Λ u x i) =
          ∑ i : Fin n, partialDeriv i u x * flux Λ v x i := by
      simp only [flux, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [hsymm.apply j i]
      ring
    have hpoint (i : Fin n) :
        partialDeriv i (fun y => v y * flux Λ u y i - u y * flux Λ v y i) x =
          (partialDeriv i v x * flux Λ u x i +
            v x * partialDeriv i (fun y => flux Λ u y i) x) -
          (partialDeriv i u x * flux Λ v x i +
            u x * partialDeriv i (fun y => flux Λ v y i) x) := by
      simpa only [partialDeriv, Function.update_eq_self] using
        (((hv i).hasDerivAt.fun_mul (hfu i).hasDerivAt).fun_sub
          ((hu i).hasDerivAt.fun_mul (hfv i).hasDerivAt)).deriv
    unfold ellipticOp divOp
    simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hcross]
    ring
  · intro a b u v lam q hu hv hfu hfv hint
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => v x * (lam x * deriv u x) - u x * (lam x * deriv v x)) ?_ hint
    intro x hx
    convert (((hv x hx).hasDerivAt.fun_mul (hfu x hx).hasDerivAt).fun_sub
      ((hu x hx).hasDerivAt.fun_mul (hfv x hx).hasDerivAt)) using 1 <;> ring
