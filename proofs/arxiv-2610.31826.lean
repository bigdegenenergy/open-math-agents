import OMAStatements.S_arxiv_2610_31826

open OMA.S_arxiv_2610_31826
open scoped BigOperators

namespace OMA.P_arxiv_2610_31826

lemma sum_signedMultiplicity (n : ℕ) (hn : n ≠ 0) :
    (∑ j : Fin (n + 1), signedMultiplicity j.val) = 0 := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    have htail : (∑ j : Fin n, signedMultiplicity (j.val + 1 + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have h0 : j.val + 1 + 1 ≠ 0 := by omega
      have h1 : j.val + 1 + 1 ≠ 1 := by omega
      simp [signedMultiplicity, h0, h1]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.zero_add]
    rw [htail]
    norm_num [signedMultiplicity]

end OMA.P_arxiv_2610_31826

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31826.main := by
  classical
  intro α ξ
  rw [← Fintype.prod_sum (fun (i : ξ.support) (j : Fin (ξ i.val + 1)) =>
    signedMultiplicity j.val)]
  by_cases h : ξ = 0
  · haveI : IsEmpty ξ.support := ⟨fun i => by
      have hi := Finsupp.mem_support_iff.mp i.property
      simpa [h] using hi⟩
    simp [h, Finset.univ_eq_empty]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr h
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : ξ.support))
      (OMA.P_arxiv_2610_31826.sum_signedMultiplicity _ (Finsupp.mem_support_iff.mp hi))
