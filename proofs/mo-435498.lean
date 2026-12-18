import OMAStatements.S_mo_435498

open CategoryTheory
open OMA.S_mo_435498

namespace OMA.P_mo_435498

private theorem color_eq_middle (f : InertFactorization mixedEdge) (i : Fin 2) :
    i = f.middle.1 := by
  have routed : (f.left.base i).bind f.right.2 = some i :=
    congrArg (fun g : Operator.Hom mixed (diagonal.obj twoOnes) => g.base i) f.factors
  cases h : f.left.base i with
  | none => simp [h, Option.bind] at routed
  | some j => exact f.inert.2 i j h

end OMA.P_mo_435498

theorem OMA.solution : type_of% @OMA.S_mo_435498.main := by
  refine ⟨fun f => ?_⟩
  have h : (0 : Fin 2) = 1 :=
    (OMA.P_mo_435498.color_eq_middle f 0).trans (OMA.P_mo_435498.color_eq_middle f 1).symm
  exact (by decide : (0 : Fin 2) ≠ 1) h
