import OMAStatements.S_mo_422596

-- Credit: @bigdegenenergy

open Filter MeasureTheory OMA.S_mo_422596

theorem OMA.solution : type_of% @OMA.S_mo_422596.main := by
  classical
  letI : TopologicalSpace (Fin 2) := ⊥
  letI : DiscreteTopology (Fin 2) := ⟨rfl⟩
  letI : MeasurableSpace (ℤ → Fin 2) := borel (ℤ → Fin 2)
  letI : BorelSpace (ℤ → Fin 2) := ⟨rfl⟩
  let x : ℤ → Fin 2 := fun _ => 0
  have hx : shift x = x := rfl
  have hclosed : IsClosed ({x} : Set (ℤ → Fin 2)) := isClosed_singleton
  have hcont : Continuous shift := by
    exact continuous_pi fun k => continuous_apply (k + 1)
  have hm : Measurable shift := hcont.borel_measurable
  refine ⟨{x}, ⟨⟨x, by simp⟩, hclosed, ?_⟩, ?_, ?_, ?_⟩
  · rw [Set.image_singleton, hx]
  · intro Y hY hne _ _
    obtain ⟨y, hy⟩ := hne
    have hyx : y = x := Set.mem_singleton_iff.mp (hY hy)
    exact Set.Subset.antisymm hY (Set.singleton_subset_iff.mpr (hyx ▸ hy))
  · have hc (n : ℕ) : wordComplexity {x} n = 1 := by
      let w₀ : Fin n → Fin 2 := fun _ => 0
      have hw : words {x} n = {w₀} := by
        ext w
        change (∃ y ∈ ({x} : Set (ℤ → Fin 2)), ∀ i : Fin n, y (i : ℤ) = w i) ↔
          w ∈ ({w₀} : Set (Fin n → Fin 2))
        constructor
        · rintro ⟨y, hy, h⟩
          have hyx : y = x := Set.mem_singleton_iff.mp hy
          subst y
          exact Set.mem_singleton_iff.mpr (funext fun i => (h i).symm)
        · intro hw
          have he : w = w₀ := Set.mem_singleton_iff.mp hw
          subst w
          exact ⟨x, by simp, fun _ => rfl⟩
      simp [wordComplexity, hw, Set.Finite.toFinset_singleton]
    simpa only [hc, Nat.cast_one, Real.log_one, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
  · refine ⟨Measure.dirac x, inferInstance, ?_, ⟨hm, ?_⟩, ?_⟩
    · rw [Measure.dirac_apply' x hclosed.measurableSet.compl]
      simp [Set.indicator_apply]
    · rw [Measure.map_dirac' hm, hx]
    · intro A B hA hB
      have he (n : ℕ) : Measure.dirac x (A ∩ (shift^[n] ⁻¹' B)) =
          Measure.dirac x A * Measure.dirac x B := by
        rw [Measure.dirac_apply' x (hA.inter ((hm.iterate n) hB)),
          Measure.dirac_apply' x hA, Measure.dirac_apply' x hB]
        by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
          simp [Set.indicator_apply, Set.mem_preimage, Function.iterate_fixed hx n, ha, hb]
      rw [funext he]
      exact tendsto_const_nhds
