import OMAStatements.S_mo_230165

-- Credit: @bigdegenenergy
open scoped ContDiff Manifold Topology

theorem OMA.solution : type_of% @OMA.S_mo_230165.main := by
  intro E _ _ M _ _ _ A ℱ f
  classical
  have hleaf (p : M) : ∃ a : A, p ∈ ℱ.leaf a := (ℱ.isPartition p).exists
  let a (p : M) : A := (hleaf p).choose
  have ha (p : M) : p ∈ ℱ.leaf (a p) := (hleaf p).choose_spec
  constructor
  · rintro ⟨F, ⟨hs, hF⟩, _⟩ i
    exact ⟨F, hs.contMDiffOn, fun b x _ => hF b x⟩
  · intro hlocal
    let F (p : M) : ℝ := f (a p) ⟨p, ha p⟩
    have hF (b : A) (x : ℱ.leaf b) : F x = f b x := by
      have h := ℱ.isPartition (x : M)
      rcases h with ⟨c, _, hc⟩
      have hab : a x = b := (hc (a x) (ha x)).trans (hc b x.property).symm
      have hvalue (p : M) (d e : A) (hd : p ∈ ℱ.leaf d) (he : p ∈ ℱ.leaf e)
          (hde : d = e) : f d ⟨p, hd⟩ = f e ⟨p, he⟩ := by
        subst e
        rfl
      exact hvalue x (a x) b (ha x) x.property hab
    refine ⟨F, ⟨?_, hF⟩, ?_⟩
    · intro p
      have hp : p ∈ ⋃ i : ℱ.I, ℱ.U i := by
        rw [ℱ.cover_U]
        exact Set.mem_univ p
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      obtain ⟨G, hG, hrestrict⟩ := hlocal i
      have hOn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F (ℱ.U i) := by
        apply hG.congr
        intro q hq
        exact (hrestrict (a q) ⟨q, ha q⟩ hq).symm
      exact hOn.contMDiffAt ((ℱ.isOpen_U i).mem_nhds hi)
    · intro G hG
      funext p
      exact hG.2 (a p) ⟨p, ha p⟩
