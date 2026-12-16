import OMAStatements.S_mo_218560
import Mathlib.Tactic

open OMA.S_mo_218560

namespace OMA.P_mo_218560

theorem noABA_iff (x y z : Bool) :
    noABA x y z ↔ (¬ x = true ∨ y = true ∨ ¬ z = true) ∧ (x = true ∨ ¬ y = true ∨ z = true) := by
  cases x <;> cases y <;> cases z <;> simp [noABA]

theorem neg_iff (x : Bool) : (!x) = true ↔ ¬ x = true := by
  cases x <;> decide

end OMA.P_mo_218560

open OMA.P_mo_218560

theorem OMA.solution : type_of% @OMA.S_mo_218560.main := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨s, h₁, h₂⟩
  have h0 := h₁ 0 3 5 1 2 7 (by decide)
  have h1 := h₁ 0 5 7 1 3 8 (by decide)
  have h2 := h₁ 0 7 8 1 5 6 (by decide)
  have h3 := h₁ 3 5 7 0 2 4 (by decide)
  have h4 := h₁ 3 5 7 0 4 8 (by decide)
  have h5 := h₁ 5 7 8 0 3 4 (by decide)
  have h6 := h₁ 5 7 8 0 4 6 (by decide)
  have h7 := h₂ 0 5 1 3 7 (by decide)
  have h8 := h₂ 0 7 1 5 8 (by decide)
  have h9 := h₂ 3 5 0 2 7 (by decide)
  have h10 := h₂ 5 7 3 4 8 (by decide)
  have h11 := h₂ 7 8 0 5 6 (by decide)
  clear h₁ h₂
  simp only [noABA_iff, neg_iff, insPair, ins4, flipWhen, tripleSign, swapIx, Nat.reduceLT, Nat.reduceXor, if_true, if_false] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  grind (splits := 40)
