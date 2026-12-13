import OMAStatements.S_mo_509532
import Mathlib.Order.Interval.Finset.Nat

open OMA.S_mo_509532

theorem OMA.solution : type_of% @OMA.S_mo_509532.main := by
  intro W hW
  classical
  have nextExists (n a : ℕ) : ∃ b ∈ W n, a < b := (hW n).exists_gt a
  let b (n a : ℕ) : ℕ := (nextExists n a).choose
  have hb (n a : ℕ) : b n a ∈ W n ∧ a < b n a :=
    (nextExists n a).choose_spec
  let f : ℕ → ℕ := Nat.rec 0 fun n a => b n a + 1
  have hstep (n : ℕ) : f (n + 1) = b n (f n) + 1 := rfl
  have hbefore (n : ℕ) : f n < b n (f n) := (hb n (f n)).2
  have hafter (n : ℕ) : b n (f n) < f (n + 1) := by
    rw [hstep]
    exact Nat.lt_succ_self _
  have hf : StrictMono f :=
    strictMono_nat_of_lt_succ fun n => (hbefore n).trans (hafter n)
  refine ⟨Set.range f, Set.infinite_range_of_injective hf.injective, ?_⟩
  intro n hsub
  obtain ⟨m, hm⟩ := hsub (hb n (f n)).1
  rcases le_or_gt m n with hmn | hnm
  · exact (not_lt_of_ge (hf.monotone hmn)) (hm ▸ hbefore n)
  · exact (not_lt_of_ge (hf.monotone (Nat.succ_le_of_lt hnm)))
      (hm.symm ▸ hafter n)
