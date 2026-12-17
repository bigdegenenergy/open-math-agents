import OMAStatements.S_mo_177214

open OMA.S_mo_177214
open Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_177214.main := by
  intro U hU hf E _ _ chart hchart
  letI : LocallyConnectedSpace U := hchart.locallyConnectedSpace
  let f : C(ℕ × ℝ, Bool) := ContinuousMap.const (ℕ × ℝ) false
  let p : U := ⟨f, hf⟩
  obtain ⟨V, hVo, hpV, hVc⟩ :=
    (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      (inferInstance : LocallyConnectedSpace U)) p Set.univ Filter.univ_mem |>.imp
        (fun _ h ↦ h.2)
  have hopen : IsOpen (Subtype.val '' V) :=
    hU.isOpenEmbedding_subtypeVal.isOpenMap V hVo
  have hmem : f ∈ Subtype.val '' V := ⟨p, hpV, rfl⟩
  obtain ⟨S, hSfin, hS, hsub⟩ := ContinuousMap.mem_nhds_iff.mp (hopen.mem_nhds hmem)
  have hK : IsCompact (⋃ KU ∈ S, KU.1) :=
    hSfin.isCompact_biUnion (Prod.forall.2 fun K W h ↦ (hS K W h).1)
  obtain ⟨n, hn⟩ := (hK.image continuous_fst).finite_of_discrete.exists_notMem
  let g : C(ℕ × ℝ, Bool) :=
    ⟨fun x ↦ decide (x.1 = n), (continuous_of_discreteTopology : Continuous
      (fun k : ℕ ↦ decide (k = n))).comp continuous_fst⟩
  have hg : g ∈ Subtype.val '' V := by
    apply hsub
    intro K W hKW x hx
    have hxne : x.1 ≠ n := by
      intro heq
      apply hn
      exact ⟨x, mem_iUnion₂.2 ⟨(K, W), hKW, hx⟩, heq⟩
    have hgf : g x = f x := by
      change decide (x.1 = n) = false
      simp [hxne]
    rw [hgf]
    exact (hS K W hKW).2.2 hx
  let ev : C(ℕ × ℝ, Bool) → Bool := fun k ↦ k (n, 0)
  have hev : Continuous ev := continuous_eval_const (n, (0 : ℝ))
  have hpre := (hVc.isPreconnected.image _ continuous_subtype_val.continuousOn).image ev
    hev.continuousOn
  have heq : ev g = ev f := hpre.subsingleton ⟨g, hg, rfl⟩ ⟨f, hmem, rfl⟩
  change decide (n = n) = false at heq
  simp at heq
