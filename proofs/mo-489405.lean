import OMAStatements.S_mo_489405

open OMA.S_mo_489405

theorem OMA.solution : type_of% @OMA.S_mo_489405.main := by
  intro P _
  constructor
  · intro closed D nonempty countable directed
    obtain ⟨e, surjective⟩ := countable.exists_surjective nonempty
    have step : ∀ (x y : D), ∃ z : D, z.val ≤ x.val ∧ z.val ≤ y.val := by
      intro x y
      obtain ⟨z, hz, hzx, hzy⟩ := directed x.val x.property y.val y.property
      exact ⟨⟨z, hz⟩, hzx, hzy⟩
    let next (x y : D) : D := Classical.choose (step x y)
    have next_le (x y : D) : (next x y).val ≤ x.val ∧ (next x y).val ≤ y.val :=
      Classical.choose_spec (step x y)
    let chain : ℕ → D := Nat.rec (e 0) fun n x => next x (e (n + 1))
    have decreasing : Antitone (fun n => (chain n).val) :=
      antitone_nat_of_succ_le fun n => (next_le (chain n) (e (n + 1))).1
    have below (n : ℕ) : (chain n).val ≤ (e n).val := by
      cases n with
      | zero => exact le_rfl
      | succ n => exact (next_le (chain n) (e (n + 1))).2
    obtain ⟨q, hq⟩ := closed (fun n => (chain n).val) decreasing
    refine ⟨q, ?_⟩
    intro d hd
    obtain ⟨n, hn⟩ := surjective ⟨d, hd⟩
    have hval : (e n).val = d := congrArg Subtype.val hn
    exact hval ▸ (hq n).trans (below n)
  · intro closed f decreasing
    have nonempty : (Set.range f).Nonempty := ⟨f 0, ⟨0, rfl⟩⟩
    have directed : DirectedOn (· ≥ ·) (Set.range f) := by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      exact ⟨f (max m n), ⟨max m n, rfl⟩,
        decreasing (le_max_left m n), decreasing (le_max_right m n)⟩
    obtain ⟨q, hq⟩ := closed (Set.range f) nonempty (Set.countable_range f) directed
    exact ⟨q, fun n => hq (f n) ⟨n, rfl⟩⟩
