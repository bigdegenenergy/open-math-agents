import OMAReductions.R_mo_292721_R2

-- Reduction credited to @bigdegenenergy.
theorem OMA.solution : OMA.R_mo_292721_R2.H1 := by
  intro G _ _ H hnormal x hx g
  rcases IsCoatomic.eq_top_or_exists_le_coatom
    (H ⊔ Subgroup.zpowers (g * x * g⁻¹)) with htop | ⟨M, hM, hle⟩
  · exact htop
  · have hHM : H ≤ M := le_sup_left.trans hle
    have hz : Subgroup.zpowers (g * x * g⁻¹) ≤ M := le_sup_right.trans hle
    have hconj : g * x * g⁻¹ ∈ M := hz (Subgroup.mem_zpowers _)
    have hxM : x ∈ M := by
      simpa [mul_assoc] using (hnormal M hM hHM).conj_mem' _ hconj g
    have hgen : H ⊔ Subgroup.zpowers x ≤ M :=
      sup_le hHM (Subgroup.zpowers_le_of_mem hxM)
    rw [hx] at hgen
    exact (hM.ne_top (top_le_iff.mp hgen)).elim
