import OMAReductions.R_Erdos706_erdos_706_R2

-- Credit: @bigdegenenergy

open scoped EuclideanGeometry

/-- A finite graph with at most `k` possible neighbors per vertex is `(k + 1)`-colorable. -/
private theorem color_of_neighbor_bound {V : Type*} (G : SimpleGraph V) (s : Finset V)
    (hs : ∀ v, v ∈ s) (N : V → Finset V) (k : ℕ) (hN : ∀ v, (N v).card ≤ k)
    (hAdj : ∀ v w, G.Adj v w → w ∈ N v) : G.Colorable (k + 1) := by
  classical
  have aux (t : Finset V) : ∃ f : V → Fin (k + 1),
      ∀ v ∈ t, ∀ w ∈ t, G.Adj v w → f v ≠ f w := by
    induction t using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert x t hx ih =>
      obtain ⟨f, hf⟩ := ih
      have hcard : ((N x).image f).card < (Finset.univ : Finset (Fin (k + 1))).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact Nat.lt_succ_of_le (Finset.card_image_le.trans (hN x))
      obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      have fresh (y : V) (h : G.Adj x y) : c ≠ f y := by
        intro heq
        apply hc
        rw [heq]
        exact Finset.mem_image_of_mem f (hAdj x y h)
      refine ⟨fun y => if y = x then c else f y, ?_⟩
      intro v hv w hw hvw
      by_cases hvx : v = x
      · subst v
        simpa only [if_true, if_neg hvw.ne.symm] using fresh w hvw
      · by_cases hwx : w = x
        · subst w
          simpa only [if_neg hvx, if_true] using (fresh v hvw.symm).symm
        · simpa only [if_neg hvx, if_neg hwx] using
            hf v ((Finset.mem_insert.mp hv).resolve_left hvx)
              w ((Finset.mem_insert.mp hw).resolve_left hwx) hvw
  obtain ⟨f, hf⟩ := aux s
  exact ⟨SimpleGraph.Coloring.mk f (fun {v w} h => hf v (hs v) w (hs w) h)⟩

theorem OMA.solution : OMA.R_Erdos706_erdos_706_R2.H1 := by
  classical
  intro P A _ hCircle
  obtain ⟨c, R, _, hR⟩ := hCircle
  let V := (P : Set ℝ²)
  let G := SimpleGraph.DistancePlaneGraph (A : Set ℝ) V
  change G.chromaticNumber ≤ (2 * A.card + 1 : ℕ)
  apply SimpleGraph.chromaticNumber_le_iff_colorable.mpr
  by_cases hzero : R = 0
  · -- In this case every vertex equals the center, so there are no edges.
    have hcenter (v : V) : (v : ℝ²) = c :=
      dist_eq_zero.mp ((hR v v.property).trans hzero)
    refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) (fun {v w} h => ?_)⟩
    exact (h.ne (Subtype.ext ((hcenter v).trans (hcenter w).symm))).elim
  · let N (x : V) : Finset V :=
      P.attach.filter (fun (y : V) => dist (y : ℝ²) (x : ℝ²) ∈ A)
    apply color_of_neighbor_bound G P.attach (fun v => Finset.mem_attach P v) N (2 * A.card)
    · intro x
      have hcx : c ≠ (x : ℝ²) := by
        intro h
        apply hzero
        simpa [h] using (hR x x.property).symm
      refine Finset.card_le_mul_card_image_of_maps_to (s := N x) (t := A)
        (f := fun y : V => dist (y : ℝ²) (x : ℝ²)) (fun y hy => (Finset.mem_filter.mp hy).2) 2 ?_
      intro a _
      -- This fiber lies on two circles with distinct centers.
      have fiber_bound (t : Finset V) (hd : ∀ z ∈ t, dist (z : ℝ²) (x : ℝ²) = a) :
          t.card ≤ 2 := by
        by_cases ht : 1 < t.card
        · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp ht
          have hsub : t ⊆ {p, q} := by
            intro z hz
            have hgeom := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
              (V := ℝ²) (by simp [finrank_euclideanSpace]) hcx
              (fun h => hpq (Subtype.ext h))
              (hR p p.property) (hR q q.property) (hR z z.property) (hd p hp) (hd q hq) (hd z hz)
            rcases hgeom with h | h
            · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h)))
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
        · omega
      exact fiber_bound _ (fun z hz => (Finset.mem_filter.mp hz).2)
    · intro x y h
      have ha := (SimpleGraph.distancePlaneGraph_adj.mp h).2
      change dist (x : ℝ²) (y : ℝ²) ∈ A at ha
      rw [dist_comm] at ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach P y, ha⟩
