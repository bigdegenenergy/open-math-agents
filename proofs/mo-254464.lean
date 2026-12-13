import OMAStatements.S_mo_254464

open OMA.S_mo_254464
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_254464.main := by
  intro C _ _ _
  constructor
  · intro h X
    let p : X ⨯ ⊥_ C ⟶ X := prod.fst
    letI : IsIso p := h X
    refine ⟨{ default := inv p ≫ prod.snd, uniq := ?_ }⟩
    intro f
    have hl : prod.lift (𝟙 X) f = inv p := by
      apply (cancel_mono p).mp
      change prod.lift (𝟙 X) f ≫ prod.fst = inv p ≫ p
      rw [prod.lift_fst, IsIso.inv_hom_id]
    rw [← hl, prod.lift_snd]
  · intro h X f
    let p : X ⨯ ⊥_ C ⟶ ⊥_ C := prod.snd
    letI : IsIso p := h X
    have hl : f ≫ inv p = prod.lift (𝟙 X) f := by
      apply (cancel_mono p).mp
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      exact (prod.lift_snd _ _).symm
    refine ⟨⟨inv p ≫ prod.fst, ?_, ?_⟩⟩
    · rw [← Category.assoc, hl, prod.lift_fst]
    · exact (initialIsInitial (C := C)).hom_ext _ _
