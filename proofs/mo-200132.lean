import OMAStatements.S_mo_200132

open OMA.S_mo_200132

theorem OMA.solution : type_of% @OMA.S_mo_200132.main := by
  intro S H _ _ _ _ _ _ _ _ hreg π hπ φ heq hS0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨s0⟩ := hS0
    let f : ∀ r, S r := fun r =>
      Nat.rec (motive := fun r => S r) s0 (fun r x => (hπ r x).choose) r
    exact ⟨⟨f, fun r => (hπ r (f r)).choose_spec⟩⟩
  · intro s t
    let g : ∀ r, H r := fun r => (hreg r (s.1 r) (t.1 r)).exists.choose
    have hg : ∀ r, g r • s.1 r = t.1 r := fun r => (hreg r (s.1 r) (t.1 r)).exists.choose_spec
    have hmem : g ∈ Hinf φ := by
      intro r
      apply (hreg r (s.1 r) (t.1 r)).unique _ (hg r)
      rw [← s.2 r, ← heq r, hg (r+1), t.2 r]
    refine ⟨⟨g, hmem⟩, ?_, ?_⟩
    · apply Subtype.ext
      funext r
      exact hg r
    · intro h hh
      apply Subtype.ext
      funext r
      have := congrArg (fun u : Sinf π => u.1 r) hh
      exact (hreg r (s.1 r) (t.1 r)).unique this (hg r)
  · have hc : IsClosed {s : ∀ r, S r | ∀ r, π r (s (r+1)) = s r} := by
      have : {s : ∀ r, S r | ∀ r, π r (s (r+1)) = s r}
          = ⋂ r, {s : ∀ r, S r | π r (s (r+1)) = s r} := by
        ext s; simp
      rw [this]
      refine isClosed_iInter fun r => isClosed_eq ?_ (continuous_apply r)
      exact continuous_of_discreteTopology.comp (continuous_apply (r+1))
    exact isCompact_iff_compactSpace.mp hc.isCompact
  · infer_instance
  · infer_instance
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro r
    have h1 : Continuous (fun p : Hinf φ × Sinf π => (p.1.1 r, p.2.1 r)) :=
      Continuous.prodMk ((continuous_apply r).comp (continuous_subtype_val.comp continuous_fst))
        ((continuous_apply r).comp (continuous_subtype_val.comp continuous_snd))
    exact (continuous_of_discreteTopology (f := fun q : H r × S r => q.1 • q.2)).comp h1
