import OMAStatements.S_mo_169066
import Mathlib.Order.Filter.Ultrafilter.Basic

open OMA.S_mo_169066

theorem OMA.solution : type_of% @OMA.S_mo_169066.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    exact ⟨fun _ h => h, fun _ h => h, fun _ hx hn => (hn hx).elim⟩
  · intro p q r hpq hqr
    rcases hpq with ⟨hs₁, ha₁, he₁⟩
    rcases hqr with ⟨hs₂, ha₂, he₂⟩
    refine ⟨fun _ hx => hs₁ (hs₂ hx), fun _ hx => ha₂ (ha₁ hx), ?_⟩
    intro x hx hxr
    by_cases hxq : x ∈ q.1.1
    · exact he₂ x hxq hxr
    · exact ha₂ (he₁ x hx hxq)
  · intro p q hpq hqp
    apply Subtype.ext
    exact Prod.ext (Finset.Subset.antisymm hqp.1 hpq.1)
      (Set.Subset.antisymm hpq.2.1 hqp.2.1)
  · intro U hU p q hs hp hq
    have hA : p.1.2 ∩ q.1.2 ∈ U := Filter.inter_mem hp hq
    have hi : (p.1.2 ∩ q.1.2).Infinite := by
      intro hf
      obtain ⟨n, _, hn⟩ := Ultrafilter.eq_pure_of_finite_mem hf hA
      apply hU n
      rw [hn, Ultrafilter.mem_pure]
      exact Set.mem_singleton n
    let r : MathiasCond :=
      ⟨(p.1.1, p.1.2 ∩ q.1.2), hi, fun x hx y hy => p.2.2 x hx y hy.1⟩
    refine ⟨r, hA, ?_, ?_⟩
    · exact ⟨fun _ hx => hx, fun _ hy => hy.1, fun _ hx hn => (hn hx).elim⟩
    · exact ⟨fun x hx => hs.symm ▸ hx, fun _ hy => hy.2,
        fun x hx hn => (hn (hs ▸ hx)).elim⟩
