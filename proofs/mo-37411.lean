import OMAStatements.S_mo_37411

open Set OMA.S_mo_37411

namespace OMA.P_mo_37411

lemma connected_side {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    {A B : Set X} {x : X} (hA : IsClosed A) (hB : IsClosed B)
    (hcover : A ∪ B = univ) (hmeet : A ∩ B = {x}) : IsConnected A := by
  classical
  have hx : x ∈ A ∩ B := by rw [hmeet]; exact mem_singleton x
  refine ⟨⟨x, hx.1⟩, (isPreconnected_iff_subset_of_fully_disjoint_closed hA).2 ?_⟩
  intro C D hC hD hCD hd
  have extend : ∀ {U V : Set X}, IsClosed U → IsClosed V →
      A ⊆ U ∪ V → Disjoint U V → x ∈ U → A ⊆ U := by
    intro U V hU hV huv huvDisj hxu
    have hdisj : Disjoint ((A ∩ U) ∪ B) (A ∩ V) := by
      refine Set.disjoint_left.2 ?_
      rintro y (hy | hy) hyv
      · exact Set.disjoint_left.1 huvDisj hy.2 hyv.2
      · have hyx : y = x := by
          have hm : y ∈ A ∩ B := ⟨hyv.1, hy⟩
          rwa [hmeet, mem_singleton_iff] at hm
        exact Set.disjoint_left.1 huvDisj hxu (hyx ▸ hyv.2)
    have hcov : (univ : Set X) ⊆ ((A ∩ U) ∪ B) ∪ (A ∩ V) := by
      rw [← hcover]
      rintro y (hy | hy)
      · exact (huv hy).elim (fun hyu => Or.inl (Or.inl ⟨hy, hyu⟩))
          (fun hyv => Or.inr ⟨hy, hyv⟩)
      · exact Or.inl (Or.inr hy)
    rcases (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).1
        isPreconnected_univ _ _ ((hA.inter hU).union hB) (hA.inter hV) hcov hdisj with h | h
    · intro y hy
      rcases h (mem_univ y) with hyu | hyb
      · exact hyu.2
      · have hyx : y = x := by
          have hm : y ∈ A ∩ B := ⟨hy, hyb⟩
          rwa [hmeet, mem_singleton_iff] at hm
        exact hyx.symm ▸ hxu
    · exact (Set.disjoint_left.1 huvDisj hxu (h (mem_univ x)).2).elim
  rcases hCD hx.1 with hxc | hxd
  · exact Or.inl (extend hC hD hCD hd hxc)
  · exact Or.inr (extend hD hC (by rwa [union_comm]) hd.symm hxd)

lemma decompose (X : Type) [MetricSpace X] [ConnectedSpace X] [Nontrivial X] :
    ∃ A B : Set X, A ∈ properInfiniteConnected X ∧
      B ∈ properInfiniteConnected X ∧ A ∪ B = univ := by
  classical
  by_cases h : ∃ x : X, ¬ IsPreconnected ({x}ᶜ : Set X)
  · obtain ⟨x, hx⟩ := h
    simp only [IsPreconnected, not_forall, Classical.not_imp] at hx
    obtain ⟨U, V, hU, hV, hcover, ⟨a, hax, ha⟩, ⟨b, hbx, hb⟩, hdisj⟩ := hx
    let P : Set X := {x}ᶜ ∩ U
    let Q : Set X := {x}ᶜ ∩ V
    have hp : a ∈ P := ⟨hax, ha⟩
    have hq : b ∈ Q := ⟨hbx, hb⟩
    have apart : Disjoint P Q := by
      refine Set.disjoint_left.2 ?_
      intro y hyP hyQ
      exact hdisj ⟨y, hyP.1, hyP.2, hyQ.2⟩
    have cover : Pᶜ ∪ Qᶜ = (univ : Set X) := by
      rw [← compl_inter, apart.inter_eq, compl_empty]
    have meet : Pᶜ ∩ Qᶜ = ({x} : Set X) := by
      ext y
      constructor
      · intro hy
        by_contra hyx
        rcases hcover (show y ∈ ({x}ᶜ : Set X) from hyx) with hyU | hyV
        · exact hy.1 ⟨hyx, hyU⟩
        · exact hy.2 ⟨hyx, hyV⟩
      · rintro hy
        have hyx : y = x := mem_singleton_iff.1 hy
        subst y
        exact ⟨fun hz => hz.1 (mem_singleton x), fun hz => hz.1 (mem_singleton x)⟩
    have hpcl : IsClosed Pᶜ := (isOpen_compl_singleton.inter hU).isClosed_compl
    have hqcl : IsClosed Qᶜ := (isOpen_compl_singleton.inter hV).isClosed_compl
    have hpc := connected_side hpcl hqcl cover meet
    have hqc := connected_side hqcl hpcl (by rwa [union_comm]) (by rwa [inter_comm])
    have hx' : x ∈ Pᶜ ∩ Qᶜ := by rw [meet]; exact mem_singleton x
    have hbP : b ∈ Pᶜ := (Set.disjoint_left.1 apart.symm) hq
    have haQ : a ∈ Qᶜ := (Set.disjoint_left.1 apart) hp
    exact ⟨Pᶜ, Qᶜ,
      ⟨ssubset_univ_iff_nonempty_compl.2 ⟨a, by simpa using hp⟩,
        hpc.2.infinite_of_nontrivial ⟨b, hbP, x, hx'.1, by simpa using hbx⟩, hpc⟩,
      ⟨ssubset_univ_iff_nonempty_compl.2 ⟨b, by simpa using hq⟩,
        hqc.2.infinite_of_nontrivial ⟨a, haQ, x, hx'.2, by simpa using hax⟩, hqc⟩,
      cover⟩
  · haveI : Infinite X := PreconnectedSpace.infinite
    have member (x : X) : ({x}ᶜ : Set X) ∈ properInfiniteConnected X := by
      have hi := (finite_singleton x).infinite_compl
      exact ⟨ssubset_univ_iff_nonempty_compl.2 ⟨x, by simp⟩, hi,
        ⟨hi.nonempty, by
          by_contra hx
          exact h ⟨x, hx⟩⟩⟩
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    refine ⟨{x}ᶜ, {y}ᶜ, member x, member y, eq_univ_iff_forall.2 ?_⟩
    intro z
    by_cases hzx : z = x
    · exact Or.inr (by simpa [hzx] using hxy)
    · exact Or.inl (by simpa using hzx)

end OMA.P_mo_37411

theorem OMA.solution : type_of% @OMA.S_mo_37411.main := by
  classical
  intro X _ _ _
  have hd := OMA.P_mo_37411.decompose X
  refine ⟨hd, ?_⟩
  intro hf
  obtain ⟨A, hmin⟩ := hf.exists_minimal (by obtain ⟨A, _, hA, _, _⟩ := hd; exact ⟨A, hA⟩)
  have hA : A ∈ properInfiniteConnected X := hmin.1
  haveI : ConnectedSpace A := Subtype.connectedSpace hA.2.2
  haveI : Nontrivial A := hA.2.1.nontrivial.coe_sort
  obtain ⟨B, _, hB, _, _⟩ := OMA.P_mo_37411.decompose A
  let f : A → X := Subtype.val
  have hsub : f '' B ⊂ A := by
    refine Set.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
    · rintro _ ⟨b, _, rfl⟩
      exact b.2
    · intro heq
      apply Set.ssubset_univ_iff.1 hB.1
      refine Set.eq_univ_iff_forall.2 fun a => ?_
      have ha : f a ∈ f '' B := by rw [heq]; exact a.2
      obtain ⟨b, hb, hab⟩ := ha
      exact Subtype.val_injective hab ▸ hb
  have hm : f '' B ∈ properInfiniteConnected X :=
    ⟨Set.ssubset_of_ssubset_of_subset hsub (Set.subset_univ A),
      hB.2.1.image Subtype.val_injective.injOn,
      hB.2.2.image f continuous_subtype_val.continuousOn⟩
  exact hmin.not_prop_of_ssubset hsub hm
