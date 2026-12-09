import OMAStatements.S_mo_267977

open OMA.S_mo_267977

theorem OMA.solution : type_of% @OMA.S_mo_267977.main := by
  intro H inst k hk P Q hP hQ hMP hPQ
  have one_not {I : Set H} (hI : IsPrimeIdeal H I) : (1 : H) ∉ I := by
    intro h
    apply hI.2.1
    apply Set.eq_univ_of_forall
    intro y
    simpa using hI.1 1 h y
  have hQP : Q ⊆ P := by
    intro x hx
    have hxnu : ¬ IsUnit x := by
      intro hu
      obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
      apply one_not hQ
      rw [← hy]
      exact hQ.1 x hx y
    by_contra hxp
    have hpow : ∀ n : ℕ, x ^ n ∉ P := by
      intro n
      induction n with
      | zero => simpa using one_not hP
      | succ n ih =>
        rw [pow_succ]
        exact hP.2.2 _ _ ih hxp
    apply hpow k
    apply (Set.ssubset_iff_subset_ne.mp hMP).1
    exact ⟨fun _ => x, fun _ => hxnu, Fin.prod_const k x⟩
  exact (Set.ssubset_iff_subset_ne.mp hPQ).2
    (Set.Subset.antisymm (Set.ssubset_iff_subset_ne.mp hPQ).1 hQP)
