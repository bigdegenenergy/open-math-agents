import OMAStatements.S_mo_64565
import Mathlib.Algebra.Group.Int.Defs

open OMA.S_mo_64565

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64565.main) := by
  intro h
  let S (i x : ℕ) : AddSubgroup ℤ := if x ≤ i then ⊤ else ⊥
  have hm : ∀ i j, i ≤ j → ∀ x, S i x ≤ S j x := by
    intro i j hij x
    by_cases hx : x ≤ i
    · simp [S, hx, hx.trans hij]
    · simp [S, hx]
  have he : ∀ x (a : ℤ), ∃ i : ℕ, a ∈ S i x := by
    intro x a
    exact ⟨x, by simp [S]⟩
  obtain ⟨i, hi⟩ := h ℕ (fun _ => ℤ) S hm he (fun _ => 1)
  have hnext := hi (i + 1)
  have hlt : ¬ i + 1 ≤ i := Nat.not_succ_le_self i
  simpa [S, hlt] using hnext
