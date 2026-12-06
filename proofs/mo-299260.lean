import OMAStatements.S_mo_299260

open OMA.S_mo_299260

namespace OMA.P_mo_299260

theorem twist_apply {H L : Type*} [Group H] [Group L] (a : L) (f : H →* L) (h : H) :
    twist a f h = a * f h * a⁻¹ := by
  simp [twist, MulAut.conj_apply]

end OMA.P_mo_299260

theorem OMA.solution : type_of% @OMA.S_mo_299260.main := by
  intro H L _ _ _ G f
  have key : ∀ x : L, twist x f = f ↔ x ∈ Subgroup.centralizer (Set.range f) := by
    intro x
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · rintro hx y ⟨h, rfl⟩
      have hxh := DFunLike.congr_fun hx h
      rw [OMA.P_mo_299260.twist_apply] at hxh
      calc f h * x = x * f h * x⁻¹ * x := by rw [hxh]
        _ = x * f h := by group
    · intro hx
      ext h
      rw [OMA.P_mo_299260.twist_apply]
      have hc := hx (f h) ⟨h, rfl⟩
      calc x * f h * x⁻¹ = f h * x * x⁻¹ := by rw [hc]
        _ = f h := by group
  refine ⟨?_, ?_⟩
  · ext g
    exact key (g : L)
  · intro a b _ _
    constructor
    · rintro ⟨g, hg⟩
      have hc : twist (a⁻¹ * (g : L)⁻¹ * b) f = f := by
        ext h
        have hgh := DFunLike.congr_fun hg h
        simp only [OMA.P_mo_299260.twist_apply] at hgh ⊢
        calc a⁻¹ * (g : L)⁻¹ * b * f h * (a⁻¹ * (g : L)⁻¹ * b)⁻¹
            = a⁻¹ * (g : L)⁻¹ * (b * f h * b⁻¹) * (g : L) * a := by group
          _ = a⁻¹ * (g : L)⁻¹ * ((g : L) * (a * f h * a⁻¹) * (g : L)⁻¹) * (g : L) * a := by
              rw [hgh]
          _ = f h := by group
      exact ⟨g, ⟨_, (key _).1 hc⟩, by group⟩
    · rintro ⟨g, ⟨c, hc⟩, rfl⟩
      refine ⟨g, ?_⟩
      ext h
      have hch := DFunLike.congr_fun ((key c).2 hc) h
      simp only [OMA.P_mo_299260.twist_apply] at hch ⊢
      calc (g : L) * (a * f h * a⁻¹) * (g : L)⁻¹
          = (g : L) * a * (c * f h * c⁻¹) * a⁻¹ * (g : L)⁻¹ := by rw [hch]; group
        _ = (g : L) * a * c * f h * ((g : L) * a * c)⁻¹ := by group
