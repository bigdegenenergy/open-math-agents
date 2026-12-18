import OMAReductions.R_mo_434336_R1

/-! Credit: @bigdegenenergy. -/

namespace OMA.R_mo_434336_R1

open FirstOrder
open OMA.S_mo_434336 (language realStructure SetRelation)

private abbrev FreeVars := Fin 1 ⊕ Fin 1

private def subTerm {α : Type} (s t : (language 1).Term α) : (language 1).Term α :=
  .func Ring.addFunc ![s, (.func Ring.negFunc ![t])]

private def mulTerm {α : Type} (s t : (language 1).Term α) : (language 1).Term α :=
  .func Ring.mulFunc ![s, t]

private def squareEq : (language 1).BoundedFormula FreeVars 2 :=
  let a := Language.Term.var (Sum.inl (Sum.inl 0))
  let b := Language.Term.var (Sum.inl (Sum.inr 0))
  let z := Language.Term.var (Sum.inr ((0 : Fin 1).castSucc))
  let w := Language.Term.var (Sum.inr (Fin.last 1))
  .equal (mulTerm (subTerm z a) (subTerm b z)) (mulTerm w w)

private def memberZ : (language 1).BoundedFormula FreeVars 1 :=
  .rel SetRelation.member (fun _ => .var (Sum.inr 0))

private theorem interval_iff_exists_square (a b z : ℝ) :
    z ∈ Set.uIcc a b ↔ ∃ w : ℝ, (z - a) * (b - z) = w * w := by
  have h : z ∈ Set.uIcc a b ↔ 0 ≤ (z - a) * (b - z) := by
    rw [Set.uIcc, Set.mem_Icc, mul_nonneg_iff]
    simp only [sub_nonneg, sub_nonpos]
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab]
      exact ⟨Or.inl, fun h => h.elim id (fun ⟨h₁, h₂⟩ =>
        ⟨hab.trans h₂, h₁.trans hab⟩)⟩
    · rw [min_eq_right hba, max_eq_left hba]
      exact ⟨fun ⟨h₁, h₂⟩ => Or.inr ⟨h₂, h₁⟩,
        fun h => h.elim (fun ⟨h₁, h₂⟩ => ⟨hba.trans h₁, h₂.trans hba⟩)
          (fun ⟨h₁, h₂⟩ => ⟨h₂, h₁⟩)⟩
  rw [h]
  constructor
  · intro h
    exact ⟨Real.sqrt _, (Real.mul_self_sqrt h).symm⟩
  · rintro ⟨w, hw⟩
    rw [hw]
    exact mul_self_nonneg w

private theorem unaryFormula : H1 := by
  refine ⟨(squareEq.ex.imp memberZ).all, ?_⟩
  intro A x y
  letI := realStructure A
  change ((squareEq.ex.imp memberZ).all).Realize (Sum.elim x y) Fin.elim0 ↔ _
  rw [Language.BoundedFormula.realize_all]
  simp only [Language.BoundedFormula.realize_imp, Language.BoundedFormula.realize_ex]
  have hs (z w : ℝ) :
      squareEq.Realize (Sum.elim x y) (Fin.snoc (Fin.snoc Fin.elim0 z) w) ↔
        (z - x 0) * (y 0 - z) = w * w := by
    rfl
  have hm (z : ℝ) :
      memberZ.Realize (Sum.elim x y) (Fin.snoc Fin.elim0 z) ↔
        (fun _ : Fin 1 => z) ∈ A := by
    rfl
  simp only [hs, hm, ← interval_iff_exists_square]

end OMA.R_mo_434336_R1

theorem OMA.solution : OMA.R_mo_434336_R1.H1 :=
  OMA.R_mo_434336_R1.unaryFormula
