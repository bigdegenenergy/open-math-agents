import OMAStatements.S_mo_366586

open OMA.S_mo_366586

theorem OMA.solution : type_of% @OMA.S_mo_366586.main := by
  intro HX HN HQ _ _ _ α β δ hab hbd hda hq
  have surj (i : ℕ) (hi : 1 ≤ i) : Function.Surjective (α i) := by
    intro y
    have hy : y ∈ (β i).ker :=
      AddMonoidHom.mem_ker.mpr ((hq i hi).elim _ _)
    rw [← hab i] at hy
    exact hy
  have injδ (h : Function.Surjective (α 0)) : Function.Injective (δ 0) := by
    apply (δ 0).ker_eq_bot_iff.mp
    apply le_antisymm _ bot_le
    intro q hq'
    rw [← hbd 0] at hq'
    obtain ⟨y, rfl⟩ := hq'
    have hy : y ∈ (α 0).range := h y
    rw [hab 0] at hy
    simpa only [AddSubgroup.mem_bot] using AddMonoidHom.mem_ker.mp hy
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => omega
    | succ n =>
      have hn : 1 ≤ n := Nat.le_of_succ_le_succ hi
      refine ⟨(α (n + 1)).ker_eq_bot_iff.mp ?_, surj (n + 1) (by omega)⟩
      rw [← hda n]
      apply le_antisymm _ bot_le
      intro x hx
      obtain ⟨q, rfl⟩ := hx
      rw [AddSubgroup.mem_bot, (hq n hn).elim q 0, map_zero]
  · intro h
    exact ⟨injδ h, surj 1 le_rfl, (hda 0).symm⟩
  · intro h hn hnt
    refine ⟨⟨injδ h, ?_⟩, ?_⟩
    · intro x
      have hx : x ∈ (α 1).ker :=
        AddMonoidHom.mem_ker.mpr (hn.elim _ _)
      rw [← hda 0] at hx
      exact hx
    · intro hinj
      obtain ⟨q, r, hqr⟩ := hnt.exists_pair_ne
      exact hqr (injδ h (hinj (hn.elim _ _)))
