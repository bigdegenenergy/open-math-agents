import OMAStatements.S_mo_463476

namespace OMA.R_mo_463476_R1

-- Credit: @bigdegenenergy for the Euclidean special-case reduction.
open OMA.S_mo_463476 Manifold Bundle
open scoped Manifold ContDiff Bundle Topology

/-- An isometry onto Euclidean space suffices; no smooth data are needed here. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [MetricSpace M], Nonempty (M ≃ᵢ Coordinates n) →
    ∀ F W : Set M, F.Finite → F ⊆ interior W →
      closure (geodesicHull F) ⊆ interior (geodesicHull W)

/-- The remaining Hadamard manifolds, with no global Euclidean isometry. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [MetricSpace M] [Nonempty M] [CompleteSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Coordinates n) ∞ (Coordinates n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Coordinates n) M],
    HasNPCMidpoints M → ¬ Nonempty (M ≃ᵢ Coordinates n) →
    ∀ F W : Set M, F.Finite → F ⊆ interior W →
      closure (geodesicHull F) ⊆ interior (geodesicHull W)

lemma hull_in_coordinates {n : ℕ} {M : Type*} [MetricSpace M]
    (e : M ≃ᵢ Coordinates n) (S : Set M) :
    geodesicHull S = e ⁻¹' convexHull ℝ (e '' S) := by
  apply Set.Subset.antisymm
  · apply Set.sInter_subset_of_mem
    constructor
    · intro x hx
      exact subset_convexHull ℝ (e '' S) (Set.mem_image_of_mem e hx)
    · intro x hx y hy z hz
      apply (convex_convexHull ℝ (e '' S)).segment_subset hx hy
      rw [mem_segment_iff_wbtw, ← dist_add_dist_eq_iff]
      simpa only [e.dist_eq] using hz
  · intro x hx
    apply Set.mem_sInter.mpr
    intro U hU
    obtain ⟨hs, hu⟩ := hU
    have hc : Convex ℝ (e '' U) := by
      rw [convex_iff_segment_subset]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z hz
      obtain ⟨c, rfl⟩ := e.surjective z
      rw [mem_segment_iff_wbtw, ← dist_add_dist_eq_iff] at hz
      exact Set.mem_image_of_mem e (hu a ha b hb c (by simpa only [e.dist_eq] using hz))
    have h : e x ∈ e '' U := convexHull_min (Set.image_mono hs) hc hx
    exact (e.injective.mem_set_image).mp h

lemma euclidean_case : H1 := by
  rintro n M inst ⟨e⟩ F W hF hW
  rw [hull_in_coordinates e F, hull_in_coordinates e W]
  have hclosed : IsClosed (e ⁻¹' convexHull ℝ (e '' F)) :=
    ((hF.image e).isCompact_convexHull ℝ).isClosed.preimage e.continuous
  rw [hclosed.closure_eq]
  have hi : e '' F ⊆ interior (e '' W) := by
    refine (Set.image_mono hW).trans ?_
    exact interior_maximal (Set.image_mono interior_subset)
      (e.toHomeomorph.isOpenMap _ isOpen_interior)
  exact (Set.preimage_mono ((convexHull_mono hi).trans
    (convexHull_interior_subset (𝕜 := ℝ) (e '' W)))).trans
      (preimage_interior_subset_interior_preimage e.continuous)

open Set Metric Filter
open scoped ENNReal

-- The hypotheses use small representatives so the universe of the target is unrestricted.
lemma small_model (n : ℕ) (M : Type*) [MetricSpace M] [Nonempty M]
    [ChartedSpace (Coordinates n) M] [PreconnectedSpace M] : Small.{0} M := by
  classical
  let p := Classical.choice (inferInstance : Nonempty M)
  have aux (x : M) (r : ℝ) : ∃ z : M, (∃ w : M, ball x r ⊆ (chartAt (Coordinates n) w).source) →
      ball x r ⊆ (chartAt (Coordinates n) z).source := by
    by_cases h : ∃ w : M, ball x r ⊆ (chartAt (Coordinates n) w).source
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨x, fun a => (h a).elim⟩
  choose c hc using aux
  let step := fun (x : M) (a : ℝ × Coordinates n) => (chartAt (Coordinates n) (c x a.1)).symm a.2
  let f := fun l : List (ℝ × Coordinates n) => l.foldl step p
  have reach (x : M) (hx : x ∈ range f) (r : ℝ)
      (hr : ∃ w : M, ball x r ⊆ (chartAt (Coordinates n) w).source) : ball x r ⊆ range f := by
    obtain ⟨l, rfl⟩ := hx
    intro y hy
    refine ⟨l ++ [(r, chartAt (Coordinates n) (c (f l) r) y)], ?_⟩
    rw [show f (l ++ [(r, chartAt (Coordinates n) (c (f l) r) y)]) =
      step (f l) (r, chartAt (Coordinates n) (c (f l) r) y) by simp [f]]
    exact (chartAt (Coordinates n) (c (f l) r)).left_inv (hc _ _ hr hy)
  have cl : IsClopen (range f) := by
    constructor
    · rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro x hx
      obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp (chartAt (Coordinates n) x).open_source x
        (mem_chart_source _ _)
      refine ⟨r/2, half_pos hr, fun y hy hy' => hx (reach y hy' (r/2) ⟨x, ?_⟩ ?_)⟩
      · intro z hz
        apply hs
        exact lt_of_le_of_lt (dist_triangle z y x) ((add_lt_add hz hy).trans_eq (add_halves r))
      · rwa [mem_ball, dist_comm]
    · rw [Metric.isOpen_iff]
      intro x hx
      obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp (chartAt (Coordinates n) x).open_source x
        (mem_chart_source _ _)
      exact ⟨r, hr, reach x hx r ⟨x, hs⟩⟩
  exact small_of_surjective (f := f) (range_eq_univ.mp
    ((isClopen_iff.mp cl).resolve_left (range_nonempty f).ne_empty))

lemma pull_hull {X Y : Type*} [MetricSpace X] [MetricSpace Y] (e : X ≃ᵢ Y) (S : Set X) :
    geodesicHull S = e ⁻¹' geodesicHull (e '' S) := by
  ext x
  constructor
  · intro hx
    apply mem_sInter.mpr
    intro U hU
    obtain ⟨hs, hu⟩ := hU
    apply mem_sInter.mp hx (e ⁻¹' U)
    refine ⟨fun a ha => hs (mem_image_of_mem e ha), ?_⟩
    intro a ha b hb c h
    exact hu (e a) ha (e b) hb (e c) (by simpa only [e.dist_eq] using h)
  · intro hx
    apply mem_sInter.mpr
    intro U hU
    obtain ⟨hs, hu⟩ := hU
    apply e.injective.mem_set_image.mp
    change e x ∈ geodesicHull (e '' S) at hx
    apply mem_sInter.mp hx (e '' U)
    refine ⟨image_mono hs, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z hz
    obtain ⟨c, rfl⟩ := e.surjective z
    exact mem_image_of_mem e (hu a ha b hb c (by simpa only [e.dist_eq] using hz))

section
variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
  [g : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
  [reg : IsContMDiffRiemannianBundle 𝓘(ℝ, Coordinates n) ∞ (Coordinates n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
  [rm : IsRiemannianManifold 𝓘(ℝ, Coordinates n) M]

include rm in
lemma connected_model : PreconnectedSpace M := by
  suffices h : IsPreconnected (univ : Set M) from ⟨h⟩
  apply isPreconnected_of_forall_pair
  intro x _ y _
  obtain ⟨γ, h0, h1, hs, _⟩ := exists_lt_of_riemannianEDist_lt
    (show riemannianEDist 𝓘(ℝ, Coordinates n) x y < ⊤ by rw [← rm.out]; exact edist_lt_top _ _)
  exact ⟨γ '' Icc 0 1, subset_univ _, ⟨0, left_mem_Icc.mpr zero_le_one, h0⟩,
    ⟨1, right_mem_Icc.mpr zero_le_one, h1⟩, isPreconnected_Icc.image γ hs.continuousOn⟩

set_option maxHeartbeats 2400000 in
include rm reg in
lemma copy_model (X : Type) [MetricSpace X] (e : X ≃ᵢ M) :
    ∃ (_ : ChartedSpace (Coordinates n) X) (_ : IsManifold 𝓘(ℝ, Coordinates n) ∞ X)
      (_ : RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)),
      IsContMDiffRiemannianBundle 𝓘(ℝ, Coordinates n) ∞ (Coordinates n)
        (fun x : X ↦ TangentSpace 𝓘(ℝ, Coordinates n) x) ∧
      IsRiemannianManifold 𝓘(ℝ, Coordinates n) X := by
  let u := e.toHomeomorph
  let c := fun x : X => u.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (e x))
  letI : ChartedSpace (Coordinates n) X := {
    atlas := range c
    chartAt := c
    mem_chart_source := fun x => ⟨trivial, mem_chart_source _ (e x)⟩
    chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  letI : IsManifold 𝓘(ℝ, Coordinates n) ∞ X := by
    refine { compatible := ?_ }
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    have eq : (c x).symm.trans (c y) = (chartAt (Coordinates n) (e x)).symm.trans
        (chartAt (Coordinates n) (e y)) := by
      apply OpenPartialHomeomorph.ext
      · intro z; exact congrArg (chartAt (Coordinates n) (e y)) (u.apply_symm_apply ((chartAt (Coordinates n) (e x)).symm z))
      · intro z; exact congrArg (chartAt (Coordinates n) (e x)) (u.apply_symm_apply ((chartAt (Coordinates n) (e y)).symm z))
      · ext z; simp [c, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_target, Function.comp_def]
    rw [eq]
    exact HasGroupoid.compatible (chart_mem_atlas _ _) (chart_mem_atlas _ _)
  letI : RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Coordinates n) x) :=
    ⟨⟨fun x => g.g.inner (e x), fun x => g.g.symm (e x), fun x => g.g.pos (e x),
      fun x => g.g.continuousAt (e x), fun x => g.g.isVonNBounded (e x)⟩⟩
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · obtain ⟨G, hG, he⟩ := reg.exists_contMDiff
    let G' : ∀ x : X, TangentSpace 𝓘(ℝ, Coordinates n) x →L[ℝ] TangentSpace 𝓘(ℝ, Coordinates n) x →L[ℝ] ℝ := fun x => G (e x)
    refine ⟨G', fun x => ?_, fun x => he (e x)⟩
    have h := hG (e x)
    simp only [contMDiffAt_section, hom_trivializationAt_apply] at h ⊢
    have ce : ContMDiffAt 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) ∞ e x := by
      rw [contMDiffAt_iff]
      refine ⟨e.continuous.continuousAt, ?_⟩
      have eq : writtenInExtChartAt 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) x e =
          writtenInExtChartAt 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) (e x) (id : M → M) := by
        funext z
        exact congrArg (chartAt (Coordinates n) (e x)) (e.apply_symm_apply ((chartAt (Coordinates n) (e x)).symm z))
      change ContDiffWithinAt ℝ ∞ (writtenInExtChartAt 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) x e) _ _
      rw [eq]
      exact (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓘(ℝ, Coordinates n)) (x := e x) (n := ∞))).2
    apply (h.comp x ce).congr_of_eventuallyEq
    filter_upwards [(chartAt (Coordinates n) x).open_source.mem_nhds (mem_chart_source _ _)] with y hy
    have hy' : e y ∈ (chartAt (Coordinates n) (e x)).source := hy.2
    have tc : tangentCoordChange 𝓘(ℝ, Coordinates n) x y y = tangentCoordChange 𝓘(ℝ, Coordinates n) (e x) (e y) (e y) := by
      rw [tangentCoordChange_def, tangentCoordChange_def]
      congr 1
      funext z
      exact congrArg (chartAt (Coordinates n) (e y)) (e.apply_symm_apply ((chartAt (Coordinates n) (e x)).symm z))
    ext v w
    simp only [Function.comp_apply]
    erw [inCoordinates_apply_eq₂, inCoordinates_apply_eq₂]
    all_goals simp [TangentBundle.trivializationAt_baseSet, hy, hy']
    have hx₁ : y ∈ (trivializationAt (Coordinates n) (TangentSpace 𝓘(ℝ, Coordinates n)) x).baseSet := hy
    have hx₂ : e y ∈ (trivializationAt (Coordinates n) (TangentSpace 𝓘(ℝ, Coordinates n)) (e x)).baseSet := hy'
    erw [← Trivialization.symmL_apply (R := ℝ) _ hx₁ v, ← Trivialization.symmL_apply (R := ℝ) _ hx₁ w,
      ← Trivialization.symmL_apply (R := ℝ) _ hx₂ v, ← Trivialization.symmL_apply (R := ℝ) _ hx₂ w]
    erw [TangentBundle.symmL_trivializationAt_eq_core (I := 𝓘(ℝ, Coordinates n)) hy,
      TangentBundle.symmL_trivializationAt_eq_core (I := 𝓘(ℝ, Coordinates n)) hy']
    exact congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => G (e y) (L v) (L w)) tc
  · constructor
    intro x y
    rw [← e.edist_eq x y, rm.out]
    have sm (γ : ℝ → X) : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, Coordinates n) 1 (e ∘ γ) (Icc 0 1) ↔
        ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, Coordinates n) 1 γ (Icc 0 1) := by
      unfold ContMDiffOn
      refine forall_congr' fun t => forall_congr' fun ht => ?_
      rw [contMDiffWithinAt_iff, contMDiffWithinAt_iff]
      refine and_congr ?_ Iff.rfl
      exact ⟨fun h => by simpa [Function.comp_def] using e.symm.continuous.continuousAt.comp_continuousWithinAt h,
        fun h => e.continuous.continuousAt.comp_continuousWithinAt h⟩
    have len (γ : ℝ → X) (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, Coordinates n) 1 γ (Icc 0 1)) :
        pathELength 𝓘(ℝ, Coordinates n) (e ∘ γ) 0 1 = pathELength 𝓘(ℝ, Coordinates n) γ 0 1 := by
      rw [pathELength_eq_lintegral_mfderivWithin_Icc, pathELength_eq_lintegral_mfderivWithin_Icc]
      apply MeasureTheory.setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      simp only [mfderivWithin]
      erw [if_pos (((sm γ).mpr hγ t ht).mdifferentiableWithinAt one_ne_zero),
        if_pos ((hγ t ht).mdifferentiableWithinAt one_ne_zero)] <;> rfl
    apply le_antisymm
    · apply le_of_forall_gt
      intro r hr
      obtain ⟨γ, h0, h1, hγ, hl⟩ := exists_lt_of_riemannianEDist_lt hr
      rw [← len γ hγ] at hl
      exact lt_of_le_of_lt (riemannianEDist_le_pathELength ((sm γ).mpr hγ)
        (congrArg e h0) (congrArg e h1) zero_le_one) hl
    · apply le_of_forall_gt
      intro r hr
      obtain ⟨γ, h0, h1, hγ, hl⟩ := exists_lt_of_riemannianEDist_lt hr
      let δ := e.symm ∘ γ
      have eq : e ∘ δ = γ := by ext; simp [δ]
      have hd := (sm δ).mp (eq.symm ▸ hγ)
      rw [← eq, len δ hd] at hl
      exact lt_of_le_of_lt (riemannianEDist_le_pathELength hd (by simp [δ, h0]) (by simp [δ, h1]) zero_le_one) hl
end

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_463476.main := by
  intro flat curved n M metric inhabited complete charts smooth bundle regular riemann npc F W hf hw
  let _ : PreconnectedSpace M := connected_model (n := n)
  obtain ⟨X, ⟨b⟩⟩ := (small_model n M).equiv_small
  let a := b.symm
  let _ := MetricSpace.induced a a.injective metric
  let e : X ≃ᵢ M := ⟨a, MetricSpace.isometry_induced a a.injective⟩
  let _ : CompleteSpace X := e.completeSpace
  let _ : Nonempty X := inhabited.map e.symm
  have claim : ∀ A B : Set X, A.Finite → A ⊆ interior B →
      closure (geodesicHull A) ⊆ interior (geodesicHull B) := by
    by_cases h : Nonempty (X ≃ᵢ Coordinates n)
    · exact flat n _ h
    obtain ⟨ch, man, g, rg, rm⟩ := copy_model (n := n) _ e
    refine curved n _ ?_ h
    intro x y
    obtain ⟨z, h1, h2, h3⟩ := npc (e x) (e y)
    obtain ⟨w, rfl⟩ := e.surjective z
    refine ⟨w, h1, h2, fun t => h3 (e t)⟩
  rw [pull_hull e.symm F, pull_hull e.symm W]
  refine (closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage e.symm.continuous)).trans ?_
  refine (preimage_mono (claim _ _ (hf.image _) ?_)).trans (preimage_interior_subset_interior_preimage e.symm.continuous)
  exact (image_mono hw).trans (interior_maximal (image_mono interior_subset)
    (e.symm.toHomeomorph.isOpenMap _ isOpen_interior))

end OMA.R_mo_463476_R1
