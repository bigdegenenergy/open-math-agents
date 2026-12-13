import OMAStatements.S_mo_187855
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_187855

theorem OMA.solution : type_of% @OMA.S_mo_187855.main := by
  intro f g x hf hg hdf hdg
  have hWronskian :
      deriv (wronskian f g) x = f x * deriv (deriv g) x - deriv (deriv f) x * g x := by
    have h : HasDerivAt (wronskian f g)
        ((deriv f x * deriv g x + f x * deriv (deriv g) x) -
          (deriv (deriv f) x * g x + deriv f x * deriv g x)) x :=
      HasDerivAt.sub (hf.hasDerivAt.mul hdg.hasDerivAt) (hdf.hasDerivAt.mul hg.hasDerivAt)
    rw [h.deriv]
    ring
  refine ⟨?_, ?_, hWronskian, ?_⟩
  · unfold wronskian
    ring
  · unfold wronskian
    ring
  · intro p q hfODE hgODE
    rw [hWronskian]
    unfold wronskian
    linear_combination f x * hgODE - g x * hfODE
