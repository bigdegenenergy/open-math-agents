import OMAStatements.S_mo_4672

open OMA.S_mo_4672
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_4672.main := by
  classical
  intro p a hp
  have hd : 0 < p.degree := natDegree_pos_iff_degree_pos.mp hp
  let rootsAt (b : ℝ) : Finset ℝ := (p - C b).roots.toFinset
  have mem_rootsAt (b x : ℝ) : x ∈ rootsAt b ↔ p.eval x = b :=
    Multiset.mem_toFinset.trans (mem_roots_sub_C hd)
  have card_rootsAt (b : ℝ) : (rootsAt b).card ≤ p.natDegree := by
    rw [← natDegree_sub_C (p := p) (a := b)]
    exact (Multiset.toFinset_card_le _).trans (card_roots' (p - C b))
  have hsub : {x : ℝ | |p.eval x| = a} ⊆
      (↑(rootsAt a) : Set ℝ) ∪ ↑(rootsAt (-a)) := by
    intro x hx
    change |p.eval x| = a at hx
    change x ∈ rootsAt a ∨ x ∈ rootsAt (-a)
    by_cases h : 0 ≤ p.eval x
    · exact Or.inl ((mem_rootsAt a x).2 ((abs_of_nonneg h).symm.trans hx))
    · rw [abs_of_neg (lt_of_not_ge h)] at hx
      exact Or.inr ((mem_rootsAt (-a) x).2 (neg_eq_iff_eq_neg.mp hx))
  calc
    _ ≤ ((↑(rootsAt a) : Set ℝ) ∪ ↑(rootsAt (-a))).ncard :=
      Set.ncard_le_ncard hsub ((rootsAt a).finite_toSet.union (rootsAt (-a)).finite_toSet)
    _ ≤ (rootsAt a).card + (rootsAt (-a)).card := by
      simpa only [Set.ncard_coe_finset] using
        Set.ncard_union_le (↑(rootsAt a) : Set ℝ) (↑(rootsAt (-a)) : Set ℝ)
    _ ≤ 2 * p.natDegree := by
      rw [two_mul]
      exact Nat.add_le_add (card_rootsAt a) (card_rootsAt (-a))
