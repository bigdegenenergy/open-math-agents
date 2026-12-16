import OMAReductions.R_mo_501488_R1

/- Credit: @bigdegenenergy. -/

open Cardinal

/-- Encode opens by their basic subsets, and subsets of `ℕ` by unions of disjoint opens. -/
theorem OMA.solution : OMA.R_mo_501488_R1.H1 := by
  intro X t hInf hHaus hSecond
  classical
  apply le_antisymm
  · obtain ⟨B, hBc, _, hB⟩ := TopologicalSpace.exists_countable_basis (α := X)
    haveI : Countable B := hBc
    let encode (V : {s : Set X | IsOpen s}) : Set B := {b | (b : Set X) ⊆ V.val}
    have decode_le {V W : {s : Set X | IsOpen s}} (h : encode V ⊆ encode W) :
        V.val ⊆ W.val := by
      intro x hx
      obtain ⟨s, hs, hxs, hsV⟩ := hB.exists_subset_of_mem_open hx V.property
      have hsW : (⟨s, hs⟩ : B) ∈ encode W := h (show (⟨s, hs⟩ : B) ∈ encode V from hsV)
      exact hsW hxs
    have hinj : Function.Injective encode := by
      intro V W he
      exact Subtype.ext (Set.Subset.antisymm (decode_le he.le) (decode_le he.symm.le))
    calc
      #{s : Set X | IsOpen s} ≤ #(Set B) := mk_le_of_injective hinj
      _ = 2 ^ #B := mk_set
      _ ≤ 2 ^ ℵ₀ := power_le_power_left (by simp) mk_le_aleph0
      _ = 𝔠 := two_power_aleph0
  · obtain ⟨U, hU, hopen, hdisj⟩ := exists_seq_infinite_isOpen_pairwise_disjoint (X := X)
    choose x hx using fun n => (hU n).nonempty
    let encode (A : Set ℕ) : {s : Set X | IsOpen s} :=
      ⟨⋃ n ∈ A, U n, isOpen_biUnion (fun n _ => hopen n)⟩
    have recover (A : Set ℕ) (n : ℕ) : x n ∈ (encode A).val ↔ n ∈ A := by
      change x n ∈ (⋃ i ∈ A, U i) ↔ n ∈ A
      constructor
      · intro h
        obtain ⟨m, hmA, hxm⟩ := Set.mem_iUnion₂.mp h
        have hnm : n = m := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hne) (hx n) hxm
        rwa [hnm]
      · exact fun hn => Set.mem_iUnion₂.mpr ⟨n, hn, hx n⟩
    have hinj : Function.Injective encode := by
      intro A B he
      exact Set.ext (fun n => (recover A n).symm.trans ((he ▸ recover B n)))
    rw [← mk_set_nat]
    exact mk_le_of_injective hinj
