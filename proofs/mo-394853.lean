import OMAStatements.S_mo_394853
import Mathlib.Tactic

open OMA.S_mo_394853

theorem OMA.solution : type_of% @OMA.S_mo_394853.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p x
    unfold lorentz
    ring
  · intro p h
    have h0 : p 0 = 0 := by simpa [lorentz] using h ![1, 0, 0, 0]
    have h1 : p 1 = 0 := by simpa [lorentz] using h ![0, 1, 0, 0]
    have h2 : p 2 = 0 := by simpa [lorentz] using h ![0, 0, 1, 0]
    have h3 : p 3 = 0 := by simpa [lorentz] using h ![0, 0, 0, 1]
    funext i
    fin_cases i <;> assumption
  · refine ⟨![1, 0, 0, 0], ![0, 1, 0, 0], ?_, ?_⟩ <;> simp [lorentz]
  · intro m hm p
    change (lorentz p p = m ^ 2 ∧ 0 < p 0) ↔ _
    have hrad : 0 < m ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by positivity
    constructor
    · rintro ⟨heq, hp⟩
      have hs : p 0 ^ 2 = m ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
        unfold lorentz at heq
        nlinarith
      rw [← hs, Real.sqrt_sq hp.le]
    · intro hp
      have hs := Real.sq_sqrt hrad.le
      refine ⟨?_, hp ▸ Real.sqrt_pos.2 hrad⟩
      unfold lorentz
      rw [hp]
      nlinarith
