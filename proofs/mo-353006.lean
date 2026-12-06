import OMAStatements.S_mo_353006

open OMA.S_mo_353006
open MeasureTheory Filter Topology Pointwise

namespace OMA.P_mo_353006

noncomputable def ratHom : (Fin 2 → ℚ) →+ R2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv.toAddMonoidHom.comp
    ((Rat.castHom ℝ).toAddMonoidHom.compLeft (Fin 2))

noncomputable def G : AddSubgroup R2 := ratHom.range

lemma G_coe : (G : Set R2) = Set.range ratHom := by
  rw [G, AddMonoidHom.coe_range]

lemma G_countable : Countable G := by
  have hc : (G : Set R2).Countable := by
    rw [G_coe]; exact Set.countable_range _
  exact hc.to_subtype

lemma G_dense : Dense (G : Set R2) := by
  have h1 : DenseRange (Pi.map (fun _ : Fin 2 => (Rat.cast : ℚ → ℝ))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  have h2 : DenseRange ((EuclideanSpace.equiv (Fin 2) ℝ).symm) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.surjective.denseRange
  have h3 := h2.comp h1 (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
  rw [G_coe]
  exact h3

lemma exists_rep (W : Set R2) (hW : IsOpen W) (hne : W.Nonempty) (c : R2 ⧸ G) :
    ∃ w ∈ W, (QuotientAddGroup.mk w : R2 ⧸ G) = c := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨w0, hw0⟩ := hne
  have hopen : IsOpen ((fun x => z + x) ⁻¹' W) :=
    hW.preimage (continuous_const.add continuous_id)
  obtain ⟨g, hgW, hgG⟩ := G_dense.inter_open_nonempty _ hopen
    ⟨w0 - z, by simpa using hw0⟩
  refine ⟨z + g, hgW, ?_⟩
  rw [QuotientAddGroup.eq]
  have : -(z + g) + z = -g := by abel
  rw [this]
  exact G.neg_mem hgG

lemma not_nullMeasurable (rep : R2 ⧸ G → R2)
    (hrep : ∀ c, (QuotientAddGroup.mk (rep c) : R2 ⧸ G) = c) :
    ¬ NullMeasurableSet (Set.range rep) volume := by
  intro hA
  have : Countable G := G_countable
  by_cases h0 : volume (Set.range rep) = 0
  · have hcov : (Set.univ : Set R2) ⊆
        ⋃ g : G, (fun x => x + (g : R2)) ⁻¹' Set.range rep := by
      intro z _
      have hz := hrep (QuotientAddGroup.mk z)
      rw [QuotientAddGroup.eq] at hz
      refine Set.mem_iUnion.2 ⟨⟨-(-(rep (QuotientAddGroup.mk z)) + z), G.neg_mem hz⟩, ?_⟩
      refine ⟨QuotientAddGroup.mk z, ?_⟩
      show rep _ = z + -(-(rep (QuotientAddGroup.mk z)) + z)
      abel
    have hu : volume (Set.univ : Set R2) = 0 :=
      measure_mono_null hcov (measure_iUnion_null fun g => by
        rw [measure_preimage_add_right]; exact h0)
    exact (Measure.measure_univ_pos.2 (NeZero.ne volume)).ne' hu
  · obtain ⟨B, hBA, hBm, hBae⟩ := hA.exists_measurable_subset_ae_eq
    have hBpos : 0 < volume B := by
      rw [measure_congr hBae]; exact pos_iff_ne_zero.2 h0
    have hN := Measure.sub_mem_nhds_zero_of_addHaar_pos volume B hBm hBpos
    have hint : interior (B - B) ∈ 𝓝 (0 : R2) := interior_mem_nhds.2 hN
    have hmem : {(0 : R2)}ᶜ ∩ interior (B - B) ∈ 𝓝[≠] (0 : R2) :=
      inter_mem_nhdsWithin _ hint
    have hne : ({(0 : R2)}ᶜ ∩ interior (B - B)).Nonempty := Filter.nonempty_of_mem hmem
    obtain ⟨g, ⟨hg2, hg1⟩, hgG⟩ := G_dense.inter_open_nonempty _
      (isOpen_compl_singleton.inter isOpen_interior) hne
    obtain ⟨a, ha, b, hb, hab⟩ := interior_subset hg1
    obtain ⟨c1, rfl⟩ := hBA ha
    obtain ⟨c2, rfl⟩ := hBA hb
    have hc : c2 = c1 := by
      rw [← hrep c1, ← hrep c2, QuotientAddGroup.eq]
      have : -(rep c2) + rep c1 = g := by rw [← hab]; abel
      rw [this]; exact hgG
    subst hc
    apply hg2
    rw [Set.mem_singleton_iff, ← hab]
    exact sub_self _

noncomputable def bump : ContDiffBump (0 : R2) := ⟨1, 2, by norm_num, by norm_num⟩

noncomputable abbrev s0 : R2 → ℝ := bump

end OMA.P_mo_353006

open OMA.P_mo_353006
theorem OMA.solution : type_of% @OMA.S_mo_353006.main := by
  classical
  have hsC : ContDiff ℝ 1 s0 := bump.contDiff
  have hsS : HasCompactSupport s0 := bump.hasCompactSupport
  have hcont : Continuous (fderiv ℝ s0) := hsC.continuous_fderiv (by norm_num)
  have hWo : IsOpen {z : R2 | fderiv ℝ s0 z ≠ 0} := isOpen_compl_singleton.preimage hcont
  have hWne : ({z : R2 | fderiv ℝ s0 z ≠ 0}).Nonempty := by
    by_contra h
    have hz : ∀ z, fderiv ℝ s0 z = 0 := fun z => by
      by_contra hz
      exact h ⟨z, hz⟩
    obtain ⟨x, hx⟩ := NormedSpace.exists_lt_norm ℝ R2 2
    have h1 := is_const_of_fderiv_eq_zero (hsC.differentiable (by norm_num)) hz x 0
    have hx0 : s0 x = 0 := bump.zero_of_le_dist (by
      show (2 : ℝ) ≤ dist x 0
      rw [dist_zero_right]; exact hx.le)
    have h00 : s0 0 = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
    rw [hx0, h00] at h1
    norm_num at h1
  have hrep : ∀ c : R2 ⧸ G, ∃ w ∈ {z : R2 | fderiv ℝ s0 z ≠ 0},
      (QuotientAddGroup.mk w : R2 ⧸ G) = c := exists_rep _ hWo hWne
  choose rep hrepW hrepmk using hrep
  have hAn := not_nullMeasurable rep hrepmk
  have hAW : ∀ z ∈ Set.range rep, fderiv ℝ s0 z ≠ 0 := by
    rintro _ ⟨c, rfl⟩; exact hrepW c
  let g : R2 → (R2 →L[ℝ] ℝ) := fun z =>
    if z ∈ Set.range rep then -(fderiv ℝ s0 z) else fderiv ℝ s0 z
  have hgn : ∀ z, ‖g z‖ = ‖fderiv ℝ s0 z‖ := by
    intro z; simp only [g]; split_ifs <;> simp
  have hF0int : Integrable (fun z => ‖fderiv ℝ s0 z‖ ^ 2) := by
    apply Continuous.integrable_of_hasCompactSupport (hcont.norm.pow 2)
    refine (hsS.fderiv (𝕜 := ℝ)).mono' ?_
    intro z hz
    exact subset_tsupport _ (Function.mem_support.2 fun h0 =>
      Function.mem_support.1 hz (by simp [h0]))
  have hc : 0 < ∫ z, ‖fderiv ℝ s0 z‖ ^ 2 := by
    rw [integral_pos_iff_support_of_nonneg (fun z => by positivity) hF0int]
    apply lt_of_lt_of_le (hWo.measure_pos volume hWne)
    apply measure_mono
    intro z hz
    simp only [Function.mem_support]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  refine ⟨∅, fun _ => 0, g, ∫ z, ‖fderiv ℝ s0 z‖ ^ 2, isCompact_empty, by simp, hc, ?_,
    fun _ _ => rfl, ⟨fun _ => s0, fun _ => ⟨hsC, hsS⟩, ?_⟩, ?_⟩
  · refine hF0int.congr (Eventually.of_forall fun z => ?_)
    simp [hgn]
  · have key : h1SqDiff s0 (fderiv ℝ s0) (fun _ => 0) g = 0 := by
      unfold h1SqDiff
      apply integral_undef
      intro hI
      apply hAn
      have hm : AEMeasurable (fun z => ((s0 z - 0) ^ 2 + ‖fderiv ℝ s0 z - g z‖ ^ 2) - s0 z ^ 2)
          volume :=
        hI.aemeasurable.sub ((bump.continuous.pow 2).aemeasurable)
      have hkey : ∀ z, ((s0 z - 0) ^ 2 + ‖fderiv ℝ s0 z - g z‖ ^ 2) - s0 z ^ 2
          = ‖fderiv ℝ s0 z - g z‖ ^ 2 := fun z => by ring
      have hset : {z | ((s0 z - 0) ^ 2 + ‖fderiv ℝ s0 z - g z‖ ^ 2) - s0 z ^ 2 ≠ 0}
          = Set.range rep := by
        ext z
        simp only [Set.mem_setOf_eq, hkey]
        by_cases hz : z ∈ Set.range rep
        · simp only [g, hz, if_true, sub_neg_eq_add, iff_true]
          have hW' : fderiv ℝ s0 z ≠ 0 := hAW z hz
          have : fderiv ℝ s0 z + fderiv ℝ s0 z ≠ 0 := by
            rw [← two_smul ℝ]; exact smul_ne_zero two_ne_zero hW'
          exact pow_ne_zero 2 (norm_ne_zero_iff.2 this)
        · rw [show g z = fderiv ℝ s0 z from if_neg hz, sub_self, norm_zero]
          exact iff_of_false (by norm_num) hz
      rw [← hset]
      exact hm.nullMeasurable (measurableSet_singleton (0 : ℝ)).compl
    exact tendsto_const_nhds.congr (fun n => key.symm)
  · intro φ _ _ hsub
    have hφ : φ = fun _ => 0 := by
      funext x
      by_contra hx
      have h1 : x ∈ tsupport φ := subset_tsupport φ hx
      have h2 := hsub h1
      simp at h2
    subst hφ
    simp [h1SqDiff, hgn]
