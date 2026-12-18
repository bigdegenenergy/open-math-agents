import OMAStatements.S_mo_186534

open OMA.S_mo_186534
open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_186534.main := by
  intro L h₂ h₃
  have he : eligible L = Ico 0 (L - 2) ∪ Ioc 1 (L - 1) := by
    ext x
    change (x ∈ Icc 0 (L - 1) ∧
      ∃ y ∈ Icc 0 (L - 1), y + 1 < x ∨ x + 1 < y) ↔
      x ∈ Ico 0 (L - 2) ∪ Ioc 1 (L - 1)
    simp only [mem_Icc, mem_union, mem_Ico, mem_Ioc]
    constructor
    · rintro ⟨⟨hx₀, hx₁⟩, y, ⟨hy₀, hy₁⟩, hy | hy⟩
      · exact Or.inr ⟨by linarith, hx₁⟩
      · exact Or.inl ⟨hx₀, by linarith⟩
    · rintro (⟨hx₀, hx⟩ | ⟨hx, hx₁⟩)
      · exact ⟨⟨hx₀, by linarith⟩, L - 1, ⟨by linarith, le_rfl⟩,
          Or.inr (by linarith)⟩
      · exact ⟨⟨by linarith, hx₁⟩, 0, ⟨le_rfl, by linarith⟩,
          Or.inl (by linarith)⟩
  refine ⟨he, ?_⟩
  have hd : Disjoint (Ico 0 (L - 2)) (Ioc 1 (L - 1)) := by
    rw [Set.disjoint_left]
    intro x hx hy
    have hx' := hx.2
    have hy' := hy.1
    linarith
  rw [he, measure_union hd measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring
