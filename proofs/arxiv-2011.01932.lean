import OMAStatements.S_arxiv_2011_01932

open Set
open OMA.S_arxiv_2011_01932

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_01932.main := by
  intro D h v hD hgap hv0 hderiv vderiv
  have hvcont : ContinuousOn v (Ici 0) :=
    fun t ht => (vderiv t ht).continuousWithinAt
  have hvnonpos : ∀ b ∈ Ici 0, v b ≤ 0 := by
    intro b hb
    by_contra! hvb
    have hsubset : Icc 0 b ⊆ Ici 0 := fun _ ht => ht.1
    have hc : IsCompact (Icc 0 b ∩ v ⁻¹' Iic 0) :=
      (hvcont.mono hsubset).lowerSemicontinuousOn.isCompact_inter_preimage_Iic
        isCompact_Icc 0
    obtain ⟨a, ha⟩ := hc.exists_isGreatest
      ⟨0, ⟨le_rfl, hb⟩, hv0.le⟩
    have ha0 : 0 ≤ a := ha.1.1.1
    have hab : a ≤ b := ha.1.1.2
    have hva : v a ≤ 0 := ha.1.2
    have hsub : Icc a b ⊆ Ici 0 := fun _ ht => ha0.trans ht.1
    have hanti : AntitoneOn v (Icc a b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -(D (h t)) * v t)
        (convex_Icc a b) (hvcont.mono hsub) ?_ ?_
      · intro t ht
        have hti : t ∈ Ici 0 := hsub (interior_subset ht)
        exact (vderiv t hti).mono (interior_subset.trans hsub)
      · intro t ht
        have hti : t ∈ Ici 0 := hsub (interior_subset ht)
        have htInterior : t ∈ Ioo a b := by simpa only [interior_Icc] using ht
        have hat : a < t := htInterior.1
        have htb : t ≤ b := (interior_subset ht : t ∈ Icc a b).2
        have hvt : 0 ≤ v t := by
          by_contra! hn
          exact (not_le_of_gt hat) (ha.2 ⟨⟨hti, htb⟩, hn.le⟩)
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hD _ (hgap t hti))) hvt
    exact (not_le_of_gt hvb) ((hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab).trans hva)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := v) (convex_Ici 0)
    (fun t ht => (hderiv t ht).continuousWithinAt) ?_ ?_
  · intro t ht
    exact (hderiv t (interior_subset ht)).mono interior_subset
  · intro t ht
    exact hvnonpos t (interior_subset ht)
