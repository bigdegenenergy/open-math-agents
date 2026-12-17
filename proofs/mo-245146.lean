import OMAStatements.S_mo_245146

open OMA.S_mo_245146

theorem OMA.solution : type_of% @OMA.S_mo_245146.main := by
  intro G R V _ _ _ _ _ _ _ _ ρ hone hmul hcont L hfg hopen
  classical
  obtain ⟨s, hs⟩ := hfg
  let U (h : G) : Set G :=
    ⋂ x ∈ s, (fun g => ρ g x - ρ h x) ⁻¹' (L : Set V)
  have hU (h : G) : IsOpen (U h) :=
    isOpen_biInter_finset fun x _ => hopen.preimage ((hcont x).sub continuous_const)
  have hcover : (Set.univ : Set G) ⊆ ⋃ h, U h := by
    intro g _
    exact Set.mem_iUnion.mpr ⟨g, by simp [U, L.zero_mem]⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  let M : Submodule R V := ⨆ g : G, L.map (ρ g)
  have hmap (g : G) : L.map (ρ g) ≤ M := le_iSup (fun g : G => L.map (ρ g)) g
  have hL : L ≤ M := by
    intro x hx
    apply hmap 1
    exact ⟨x, hx, hone x⟩
  let N : Submodule R V := L ⊔ ⨆ g ∈ t, L.map (ρ g)
  have hLN : L ≤ N := le_sup_left
  have hNM : N ≤ M := sup_le hL (iSup_le fun g => iSup_le fun _ => hmap g)
  have hMN : M ≤ N := by
    refine iSup_le fun g => Submodule.map_le_iff_le_comap.mpr ?_
    rw [← hs]
    refine Submodule.span_le.mpr fun x hx => ?_
    obtain ⟨h, hh⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ g))
    obtain ⟨hht, hgh⟩ := Set.mem_iUnion.mp hh
    have hd : ρ g x - ρ h x ∈ L :=
      Set.mem_iInter.mp (Set.mem_iInter.mp hgh x) hx
    have hhN : L.map (ρ h) ≤ N :=
      calc
        L.map (ρ h) ≤ ⨆ _ : h ∈ t, L.map (ρ h) := le_iSup (fun _ : h ∈ t => L.map (ρ h)) hht
        _ ≤ ⨆ g ∈ t, L.map (ρ g) := le_iSup (fun g : G => ⨆ _ : g ∈ t, L.map (ρ g)) h
        _ ≤ N := le_sup_right
    have hxL : x ∈ L := by
      rw [← hs]
      exact Submodule.subset_span hx
    have hm : ρ h x ∈ N := hhN ⟨x, hxL, rfl⟩
    change ρ g x ∈ N
    simpa only [sub_add_cancel] using N.add_mem (hLN hd) hm
  have hfgM : M.FG := by
    rw [le_antisymm hMN hNM]
    have hfgL : L.FG := ⟨s, hs⟩
    exact hfgL.sup (Submodule.fg_biSup t (fun g => L.map (ρ g)) fun g _ => hfgL.map (ρ g))
  have hstable (g : G) : M ≤ M.comap (ρ g) := by
    refine iSup_le fun h => ?_
    rintro _ ⟨x, hx, rfl⟩
    change ρ g (ρ h x) ∈ M
    rw [← hmul]
    exact hmap (g * h) ⟨x, hx, rfl⟩
  refine ⟨M, hL, hfgM, Submodule.isOpen_mono hL hopen, fun g x => ⟨?_, fun hx => hstable g hx⟩⟩
  intro hx
  have hm : ρ g⁻¹ (ρ g x) ∈ M := hstable g⁻¹ hx
  rwa [← hmul, inv_mul_cancel, hone] at hm
