import OMAStatements.S_mo_301691

open OMA.S_mo_301691

namespace OMA.P_mo_301691

lemma backward_iterate_apply {R : Type} (n : ℕ) (x : ℕ → R) (k : ℕ) :
    (backward^[n]) x k = x (k + n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (backward^[n]) x (k + 1) = x (k + (n + 1))
    rw [ih]
    congr 1
    omega

end OMA.P_mo_301691

theorem OMA.solution : type_of% @OMA.S_mo_301691.main := by
  intro R _ s
  constructor
  · intro x
    funext k
    rfl
  · refine ⟨s.sup id + 1, by omega, ?_⟩
    intro n hn x
    funext k
    rw [OMA.P_mo_301691.backward_iterate_apply]
    have h : k + n ∉ s := by
      intro hm
      have hb : k + n ≤ s.sup id := Finset.le_sup (f := id) hm
      omega
    simp [projection, h]
