import OMAStatements.S_mo_488278

open OMA.S_mo_488278

theorem OMA.solution : type_of% @OMA.S_mo_488278.main := by
  intro π G _ _ g g₁ g₂ ρ
  have stabilizer : conjAct g ρ = ρ ↔ g ∈ Subgroup.centralizer (ρ.range : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro h y hy
      rcases hy with ⟨x, rfl⟩
      have hx : g * ρ x * g⁻¹ = ρ x := DFunLike.congr_fun h x
      exact (mul_inv_eq_iff_eq_mul.mp hx).symm
    · intro h
      ext x
      change g * ρ x * g⁻¹ = ρ x
      exact mul_inv_eq_iff_eq_mul.mpr (h (ρ x) ⟨x, rfl⟩).symm
  refine ⟨?_, ?_, stabilizer, ?_, ?_⟩
  · ext x
    change 1 * ρ x * (1 : G)⁻¹ = ρ x
    simp
  · ext x
    change g₁ * g₂ * ρ x * (g₁ * g₂)⁻¹ = g₁ * (g₂ * ρ x * g₂⁻¹) * g₁⁻¹
    simp only [mul_inv_rev, mul_assoc]
  · intro hz
    exact stabilizer.mpr (Subgroup.mem_centralizer_iff.mpr fun y _ =>
      Subgroup.mem_center_iff.mp hz y)
  · ext x
    simp only [MonoidHom.mem_ker]
    change (g * ρ x * g⁻¹ = 1) ↔ ρ x = 1
    rw [mul_inv_eq_iff_eq_mul, one_mul]
    exact ⟨fun h => mul_left_cancel (h.trans (mul_one g).symm), fun h => by simp [h]⟩
