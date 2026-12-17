import OMAStatements.S_mo_441604
import Mathlib

open OMA.S_mo_441604
open Lean.Grind

theorem OMA.solution : type_of% @OMA.S_mo_441604.main := by
  intro K inst a ha hs htwo
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro b x y z
    unfold act ab
    grind
  · intro b c d x z w
    let k := (1 - b*b)*x + ab c d z w
    let y := -k / (a*a-1)
    have hy : (a*a-1)*y = -k := by
      rw [Lean.Grind.CommSemiring.mul_comm]
      exact Lean.Grind.Field.div_mul_cancel hs
    refine ⟨y, ?_, ?_⟩
    · unfold k at hy
      simp only [ab] at hy ⊢
      grind
    · intro r hr
      unfold k at hy
      simp only [ab] at hy hr
      have hz : (a*a-1)*(r-y) = 0 := by grind
      have hry := (Lean.Grind.Field.of_mul_eq_zero hz).resolve_left hs
      grind
  · intro t u v ht
    constructor
    · intro huv
      have hz : t*v = 0 := by grind
      exact (Lean.Grind.Field.of_mul_eq_zero hz).resolve_left ht
    · intro hv
      grind
  · unfold ab
    grind
  · unfold ab
    grind
  · intro h e f he hf hh
    have hi : a*a⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel ha
    have hh0 : (1+1)*h = 0 := by grind
    have he0 : (a*a-1)*e = 0 := by grind
    have hf0 : (a*a-1)*f = 0 := by grind
    exact ⟨(Lean.Grind.Field.of_mul_eq_zero hh0).resolve_left htwo,
      (Lean.Grind.Field.of_mul_eq_zero he0).resolve_left hs,
      (Lean.Grind.Field.of_mul_eq_zero hf0).resolve_left hs⟩
