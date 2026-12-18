import OMAReductions.R_mo_382292_R2

-- Credit: @bigdegenenergy.

private theorem two_interval_points {α : Type*} (s : Finset α) (l r : α → ℝ)
    (hle : ∀ a ∈ s, l a ≤ r a)
    (hgap : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ¬ (r a < l b ∧ r b < l c)) :
    ∃ x y : ℝ, ∀ c ∈ s, x ∈ Set.Icc (l c) (r c) ∨ y ∈ Set.Icc (l c) (r c) := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨a, ha, hmin⟩ := s.exists_min_image r hs
    let t := s.filter (fun b => r a < l b)
    by_cases ht : t.Nonempty
    · obtain ⟨b, hb, hbmin⟩ := t.exists_min_image r ht
      have hb' : b ∈ s ∧ r a < l b := Finset.mem_filter.mp hb
      refine ⟨r a, r b, ?_⟩
      intro c hc
      by_cases h : r a < l c
      · have hct : c ∈ t := Finset.mem_filter.mpr ⟨hc, h⟩
        exact Or.inr ⟨le_of_not_gt (fun h' => hgap a ha b hb'.1 c hc ⟨hb'.2, h'⟩),
          hbmin c hct⟩
      · exact Or.inl ⟨le_of_not_gt h, hmin c hc⟩
    · refine ⟨r a, r a, ?_⟩
      intro c hc
      exact Or.inl ⟨le_of_not_gt (fun h => ht ⟨c, Finset.mem_filter.mpr ⟨hc, h⟩⟩),
        hmin c hc⟩
  · exact ⟨0, 0, fun c hc => (hs ⟨c, hc⟩).elim⟩

theorem OMA.solution : OMA.R_mo_382292_R2.H1 := by
  classical
  intro F hline hno
  obtain ⟨o, v, _, hv⟩ := hline
  let f := fun t : ℝ => o + t • v
  have hr : ∀ A, ∃ l r : ℝ, A ∈ F → l ≤ r ∧ A = f '' Set.Icc l r := by
    intro A
    by_cases hA : A ∈ F
    · obtain ⟨l, r, hle, heq⟩ := hv A hA
      exact ⟨l, r, fun _ => ⟨hle, heq⟩⟩
    · exact ⟨0, 0, fun h => (hA h).elim⟩
  choose l r hr using hr
  have hdisj : ∀ A ∈ F, ∀ B ∈ F, r A < l B → Disjoint A B := by
    intro A hA B hB hlt
    rw [(hr A hA).2, (hr B hB).2]
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x, hx, hxe⟩ := hz
    obtain ⟨y, hy, hye⟩ := hz'
    have hxy : x = y := by
      have hsmul : x • v = y • v := add_left_cancel (hxe.trans hye.symm)
      have hzero : (x - y) • v = 0 := by rw [sub_smul, hsmul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right ‹v ≠ 0›)
    exact (not_lt_of_ge (hx.2.trans' (hxy ▸ hy.1))) hlt
  obtain ⟨x, y, hxy⟩ := two_interval_points F l r (fun A hA => (hr A hA).1) (by
    intro A hA B hB C hC h
    exact hno A hA B hB C hC ⟨hdisj A hA B hB h.1,
      hdisj A hA C hC (h.1.trans_le ((hr B hB).1.trans h.2.le)),
      hdisj B hB C hC h.2⟩)
  refine ⟨f x, f y, fun A hA => ?_⟩
  rw [(hr A hA).2]
  exact (hxy A hA).imp (fun hx => ⟨x, hx, rfl⟩) (fun hy => ⟨y, hy, rfl⟩)
