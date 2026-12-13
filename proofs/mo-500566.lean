import OMAStatements.S_mo_500566
import Mathlib.Order.Hom.Set

open OMA.S_mo_500566

theorem OMA.solution : type_of% @OMA.S_mo_500566.main := by
  constructor
  · intro α β _ _ _ _ e₁ e₂
    exact Subsingleton.elim e₁ e₂
  · intro ι α β₁ β₂ _ _ _ _ _ _ f e₁ e₂ hm₁ hm₂
    let φ : β₁ ≃o β₂ :=
      { toEquiv := e₁.symm.trans e₂
        map_rel_iff' := by
          intro a b
          change e₂ (e₁.symm a) ≤ e₂ (e₁.symm b) ↔ a ≤ b
          rw [← hm₂.le_iff_le, ← hm₁.le_iff_le]
          simp [Function.comp_apply] }
    refine ⟨φ, ?_, fun ψ _ => Subsingleton.elim ψ φ⟩
    intro i
    change e₂ (e₁.symm (e₁ i)) = e₂ i
    rw [e₁.symm_apply_apply]
