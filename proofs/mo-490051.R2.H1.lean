import OMAReductions.R_mo_490051_R2

-- Credit: @bigdegenenergy.

open scoped BigOperators

theorem OMA.solution : OMA.R_mo_490051_R2.H1 := by
  intro n F k hk hclosed
  let S := F.filter (fun A => k ∉ A)
  let T := F.filter (fun A => k ∈ A)
  let f : Finset (Fin n) → Finset (Fin n) := fun A => insert k A
  change (∑ A ∈ S, (A.card + 1)) ≤ ∑ B ∈ T, B.card
  have hnot {A : Finset (Fin n)} (hA : A ∈ S) : k ∉ A :=
    (Finset.mem_filter.mp hA).2
  -- Erasing the inserted element recovers a member of S.
  have herase {A : Finset (Fin n)} (hA : A ∈ S) : (f A).erase k = A := by
    ext i
    by_cases hi : i = k
    · subst i
      simp [f, hnot hA]
    · simp [f, hi]
  have hinj : Set.InjOn f (S : Set (Finset (Fin n))) := by
    intro A hA B hB h
    have h' := congrArg (fun C : Finset (Fin n) => C.erase k) h
    rw [herase (Finset.mem_coe.mp hA), herase (Finset.mem_coe.mp hB)] at h'
    exact h'
  have hsub : S.image f ⊆ T := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    refine Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self k A⟩
    change insert k A ∈ F
    rw [← Finset.union_singleton]
    exact hclosed A (Finset.mem_filter.mp hA).1 {k} hk
  calc
    (∑ A ∈ S, (A.card + 1)) = ∑ A ∈ S, (f A).card := by
      refine Finset.sum_congr rfl (fun A hA => ?_)
      exact (Finset.card_insert_of_notMem (hnot hA)).symm
    _ = ∑ B ∈ S.image f, B.card := (Finset.sum_image hinj).symm
    _ ≤ ∑ B ∈ T, B.card :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
