import OMAStatements.S_mo_199049
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Congr

open OMA.S_mo_199049

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199049.main) := by
  intro h
  let g : HolomorphicGermAtZero :=
    ⟨(id : ℂ → ℂ), ⟨id, differentiable_id, rfl⟩⟩
  let z : HolomorphicGermAtZero :=
    ⟨(fun _ : ℂ => (0 : ℂ)), ⟨fun _ => 0, differentiable_const 0, rfl⟩⟩
  have hgz : g = z := h.1 (show evalAtZero g = evalAtZero z from rfl)
  have heq := Filter.Germ.coe_eq.mp (congrArg Subtype.val hgz)
  have hd := heq.fderiv_eq (𝕜 := ℂ)
  change fderiv ℂ (id : ℂ → ℂ) 0 = fderiv ℂ (fun _ : ℂ => (0 : ℂ)) 0 at hd
  rw [fderiv_id, fderiv_const_apply] at hd
  have hone : (1 : ℂ) = 0 :=
    congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) hd
  exact one_ne_zero hone
