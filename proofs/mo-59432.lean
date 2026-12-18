import OMAStatements.S_mo_59432

open OMA.S_mo_59432
open Pointwise

namespace OMA.P_mo_59432

theorem upper (A : Finset ℤ) : 2 * (A + A).card ≤ A.card * (A.card + 1) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsub : insert a s + insert a s ⊆
        ({a} : Finset ℤ) + insert a s ∪ (s + s) := by
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_union_left _ (Finset.add_mem_add (Finset.mem_singleton_self _) hy)
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rw [add_comm x y]
        exact Finset.mem_union_left _ (Finset.add_mem_add (Finset.mem_singleton_self _) hx)
      · exact Finset.mem_union_right _ (Finset.add_mem_add hx hy)
    have hcard := (Finset.card_mono hsub).trans
      (Finset.card_union_le (({a} : Finset ℤ) + insert a s) (s + s))
    rw [Finset.card_singleton_add, Finset.card_insert_of_notMem ha] at hcard
    rw [Finset.card_insert_of_notMem ha]
    nlinarith only [ih, hcard]

end OMA.P_mo_59432

theorem OMA.solution : type_of% @OMA.S_mo_59432.main := by
  intro A hA
  refine ⟨?_, OMA.P_mo_59432.upper A⟩
  simpa only [two_mul] using cauchy_davenport_add_of_linearOrder_isCancelAdd hA hA
