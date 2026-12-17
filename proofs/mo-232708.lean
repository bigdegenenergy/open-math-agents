import OMAStatements.S_mo_232708

open OMA.S_mo_232708

namespace OMA.P_mo_232708

theorem part3 (K : Type) [Field K]
    (A B : Type) [AddCommGroup A] [Module K A] [Module.Finite K A]
    [AddCommGroup B] [Module K B] [Module.Finite K B]
    (Φ : A →ₗ[K] B →ₗ[K] K) :
    Module.finrank K (A ⧸ LinearMap.ker Φ) =
      Module.finrank K (B ⧸ LinearMap.ker Φ.flip) := by
  rw [(LinearMap.quotKerEquivRange Φ).finrank_eq,
    (LinearMap.quotKerEquivRange Φ.flip).finrank_eq]
  have hflip : Φ.flip = Φ.dualMap.comp (Module.evalEquiv K B).toLinearMap := by
    ext b a
    rfl
  have hr : LinearMap.range (Module.evalEquiv K B).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (Module.evalEquiv K B).surjective
  rw [hflip, LinearMap.range_comp_of_range_eq_top _ hr,
    LinearMap.finrank_range_dualMap_eq_finrank_range]

end OMA.P_mo_232708

theorem OMA.solution : type_of% @OMA.S_mo_232708.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ _ V _ _ B h hsym hpos hneg
    refine ⟨?_, ?_⟩
    · rw [eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      rw [Submodule.mem_bot]
      by_contra hne
      have h1 : B h v = 0 := by rw [hsym, hv]; rfl
      have h2 := hneg v h1 hne
      rw [hv] at h2
      exact lt_irrefl _ h2
    · intro v
      refine ⟨B h v / B h h, ?_⟩
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt hpos), sub_self]
  · intro K _ H₂ H₂d₂ _ _ _ _ _ _ pair A₁ A_cyc L hL hLs hx hy
    refine ⟨?_, ?_, ?_⟩
    · have hmap : A₁.map (L : H₂ →ₗ[K] H₂d₂) = A_cyc := by
        apply le_antisymm
        · rintro _ ⟨x, hx1, rfl⟩
          exact hL x hx1
        · intro γ hγ
          exact ⟨L.symm γ, hLs γ hγ, by simp⟩
      rw [← hmap, LinearEquiv.finrank_map_eq]
    · intro x hx1 hγ
      exact hx x hx1 (fun y hy1 => hγ (L y) (hL y hy1))
    · intro γ hγ hxγ
      have h1 : L.symm γ = 0 := hy (L.symm γ) (hLs γ hγ) (fun x hx1 => by
        rw [LinearEquiv.apply_symm_apply]; exact hxγ x hx1)
      rw [← L.apply_symm_apply γ, h1, map_zero]
  · intro K _ A B _ _ _ _ _ _ Φ
    refine ⟨OMA.P_mo_232708.part3 K A B Φ, ?_⟩
    intro hAB
    have e := OMA.P_mo_232708.part3 K A B Φ
    have hA := (LinearMap.ker Φ).finrank_quotient_add_finrank
    have hB := (LinearMap.ker Φ.flip).finrank_quotient_add_finrank
    rw [← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero]
    omega
