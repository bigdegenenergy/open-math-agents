import OMAStatements.S_mse_2271294

open OMA.S_mse_2271294

namespace OMA.P_mse_2271294

lemma cost_snoc {V : Type} (D : V → V → ℝ) (xs : List V) (x y z : V) :
    cost D z x (xs ++ [y]) = cost D y x xs + D y z := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append, cost, ih, add_assoc]

lemma cost_reverse {V : Type} (D : V → V → ℝ)
    (hs : ∀ a b, D a b = D b a) (xs : List V) (x z : V) :
    cost D x z xs.reverse = cost D z x xs := by
  induction xs generalizing x z with
  | nil => exact hs z x
  | cons y xs ih =>
    simp only [List.reverse_cons, cost_snoc, ih, cost]
    rw [hs y x, add_comm]

end OMA.P_mse_2271294

open OMA.P_mse_2271294

theorem OMA.solution : type_of% @OMA.S_mse_2271294.main := by
  intro V D hs depot u v hne xs hu hv
  obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hu
  rcases List.mem_append.mp hv with hva | hvb
  · obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp hva
    refine ⟨_, List.reverse_perm _, ⟨b.reverse, q.reverse, p.reverse, ?_⟩, ?_⟩
    · simp only [List.reverse_append, List.reverse_cons, List.append_assoc]
      rfl
    · exact cost_reverse D hs _ depot depot
  · rcases List.mem_cons.mp hvb with heq | hmem
    · exact (hne heq.symm).elim
    · obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp hmem
      exact ⟨_, List.Perm.refl _, ⟨a, p, q, rfl⟩, rfl⟩
