import OMAStatements.S_mo_487393
import Mathlib.SetTheory.Ordinal.Rank

open OMA.S_mo_487393

theorem OMA.solution : type_of% @OMA.S_mo_487393.main := by
  intro α T hT
  constructor
  · rw [wellFounded_iff_isEmpty_descending_chain]
    constructor
    · intro noBranch
      refine ⟨?_⟩
      rintro ⟨s, hs⟩
      have grows (n : ℕ) : (s n).val.length < (s (n + 1)).val.length :=
        Nat.lt_of_not_ge fun h => (hs n).2 ((hs n).1.eq_of_length_le h)
      have long (n : ℕ) : n ≤ (s n).val.length := by
        induction n with
        | zero => exact Nat.zero_le _
        | succ n ih => exact Nat.lt_of_le_of_lt ih (grows n)
      have pref (m n : ℕ) (hmn : m ≤ n) : (s m).val <+: (s n).val := by
        induction n generalizing m with
        | zero =>
          have hm : m = 0 := by omega
          subst m
          exact ⟨[], by simp⟩
        | succ n ih =>
          by_cases hm : m = n + 1
          · subst m
            exact ⟨[], by simp⟩
          · exact (ih m (by omega)).trans (hs n).1
      let f (i : ℕ) : α := (s (i + 1)).val[i]'(long (i + 1))
      apply noBranch
      refine ⟨f, fun n => hT _ _ ?_ (s n).property⟩
      apply List.prefix_iff_eq_take.mpr
      simp only [List.length_map, List.length_range]
      apply List.ext_getElem
      · simp [Nat.min_eq_left (long n)]
      · intro i hi hj
        have hin : i < n := by simpa using hi
        simpa [f] using (pref (i + 1) n hin).getElem (long (i + 1))
    · intro noChain
      rintro ⟨f, hf⟩
      let s (n : ℕ) : T := ⟨(List.range n).map f, hf n⟩
      refine noChain.false ⟨s, fun n => ⟨?_, ?_⟩⟩
      · change (List.range n).map f <+: (List.range (n + 1)).map f
        rw [List.range_succ, List.map_append, List.map_singleton]
        exact ⟨[f n], rfl⟩
      · intro heq
        have hlen := congrArg List.length heq
        simpa [s] using hlen
  · constructor
    · intro h
      exact ⟨fun s => (h.apply s).rank, fun σ _ hστ => (h.apply σ).rank_lt_of_rel hστ⟩
    · rintro ⟨r, hr⟩
      exact (InvImage.wf r Ordinal.lt_wf).mono fun τ σ h => hr σ τ h
