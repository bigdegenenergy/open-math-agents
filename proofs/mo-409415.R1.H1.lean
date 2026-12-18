import OMAReductions.R_mo_409415_R1

-- Credit: @bigdegenenergy.

open Set
open OMA.S_mo_409415 (boundingCardinal)

private theorem compactCoverOfSmall (X : Type) [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [Nonempty X] (B : Set X)
    (hB : Cardinal.mk ↥B < boundingCardinal) :
    ∃ L : ℕ → Set X, (∀ n, IsCompact (L n)) ∧ B ⊆ ⋃ n, L n := by
  classical
  obtain ⟨f, hf, hsurj⟩ := exists_nat_nat_continuous_surjective_of_completeSpace X
  have hpre : ∀ x : B, ∃ a, f a = (x : X) := fun x => hsurj x
  choose g hg using hpre
  have hsmall : Cardinal.mk ↥(range g) < boundingCardinal :=
    lt_of_le_of_lt Cardinal.mk_range_le hB
  have hcover : ∃ L : ℕ → Set (ℕ → ℕ), (∀ n, IsCompact (L n)) ∧ range g ⊆ ⋃ n, L n := by
    by_contra h
    have hle : boundingCardinal ≤ Cardinal.mk ↥(range g) := by
      unfold boundingCardinal
      apply csInf_le'
      exact ⟨range g, rfl, h⟩
    exact (not_le_of_gt hsmall) hle
  obtain ⟨L, hL, hsub⟩ := hcover
  refine ⟨fun n => f '' L n, fun n => (hL n).image hf, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hsub (mem_range_self (⟨x, hx⟩ : B)))
  exact mem_iUnion.mpr ⟨n, ⟨g ⟨x, hx⟩, hn, hg ⟨x, hx⟩⟩⟩

theorem OMA.solution : OMA.R_mo_409415_R1.H1 := by
  classical
  intro X _ _ _ _ B C hB hC
  by_cases hne : Nonempty ↥(Cᶜ)
  · obtain ⟨L, hL, hBL⟩ := compactCoverOfSmall X B hB
    -- Use balls whose closed versions still avoid C.
    have hball (x : ↥(Cᶜ)) : ∃ r : ℝ, 0 < r ∧ Metric.closedBall (x : X) r ⊆ Cᶜ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (hC.isOpen_compl.mem_nhds x.property)
    choose r hr havoid using hball
    have hU : Cᶜ ⊆ ⋃ x : ↥(Cᶜ), Metric.ball (x : X) (r x) := by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩
    obtain ⟨a, ha⟩ := (HereditarilyLindelofSpace.isLindelof (Cᶜ)).indexed_countable_subcover
      (fun x : ↥(Cᶜ) => Metric.ball (x : X) (r x)) (fun _ => Metric.isOpen_ball) hU
    -- Enlarge each compact piece to a compact convex hull before intersecting with the balls.
    let F : ℕ → Set X := fun n => closedAbsConvexHull ℝ (L n)
    have hFc (n : ℕ) : IsCompact (F n) :=
      isCompact_closedAbsConvexHull_of_totallyBounded (hL n).totallyBounded
    have hFv (n : ℕ) : Convex ℝ (F n) := absConvex_convexClosedHull.2
    refine ⟨fun k => F (Nat.unpair k).1 ∩
      Metric.closedBall (a (Nat.unpair k).2 : X) (r (a (Nat.unpair k).2)), ?_, ?_⟩
    · intro k
      exact ⟨(hFc _).inter_right Metric.isClosed_closedBall,
        (hFv _).inter (convex_closedBall _ _), fun _ hx => havoid _ hx.2⟩
    · intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hBL hx.1)
      obtain ⟨m, hm⟩ := mem_iUnion.mp (ha hx.2)
      refine mem_iUnion.mpr ⟨Nat.pair n m, ?_⟩
      rw [Nat.unpair_pair]
      exact ⟨subset_closedAbsConvexHull hn, Metric.ball_subset_closedBall hm⟩
  · refine ⟨fun _ => ∅, fun _ => ⟨isCompact_empty, convex_empty, empty_subset _⟩, ?_⟩
    intro x hx
    exact (hne ⟨⟨x, hx.2⟩⟩).elim
