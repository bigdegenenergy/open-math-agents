import OMAStatements.S_mo_316866

open OMA.S_mo_316866

namespace OMA.P_mo_316866

/-- The edge (a₀, b₁) first appears at the final stage for n = 1. -/
def edge : Word 1 1 where
  vertex := ![(0, false), (1, true)]
  ordered := by unfold Monotone; decide

/-- Appending a₁ gives the triangle (a₀, b₁, a₁). -/
def triangle : Word 1 2 where
  vertex := ![(0, false), (1, true), (1, false)]
  ordered := by unfold Monotone; decide

end OMA.P_mo_316866

open OMA.P_mo_316866

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316866.main) := by
  intro h
  have hnew : InStage 2 edge := by
    unfold InStage
    decide
  have hold : ¬ InStage 1 edge := by
    unfold InStage
    decide
  have hx : Nondegenerate edge := by
    unfold Nondegenerate
    decide
  have hy : Nondegenerate triangle := by
    unfold Nondegenerate
    decide
  have hp : AppendedAt 1 edge triangle (Fin.last 2) := by
    unfold AppendedAt
    decide
  exact (lt_irrefl (Fin.last 2))
    (h 1 (by decide) 1 1 edge triangle (Fin.last 2) hnew hold hx hy hp).2
