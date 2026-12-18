import OMAReductions.R_mo_336977_R1

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_336977_R1.H1 := by
  intro d K A M _ _ _ _ _ _ _ _ hd
  haveI : SMulCommClass A K M := IsScalarTower.to_smulCommClass'
  let B := Module.End A M
  let f : B →ₗ[K] (M →ₗ[K] M) := LinearMap.restrictScalarsₗ K A M M K
  have hf : Function.Injective f := LinearMap.restrictScalars_injective K
  haveI : Module.Finite K B := Module.Finite.of_injective f hf
  let J : Submodule B B := Ring.jacobson B
  let V : Submodule K B := J.restrictScalars K
  have hV : Module.finrank K V ≤ d ^ 2 := by
    calc
      Module.finrank K V ≤ Module.finrank K B :=
        LinearMap.finrank_le_finrank_of_injective V.subtype_injective
      _ ≤ Module.finrank K (M →ₗ[K] M) := LinearMap.finrank_le_finrank_of_injective hf
      _ = (Module.finrank K M) ^ 2 := by rw [Module.finrank_linearMap, pow_two]
      _ ≤ d ^ 2 := Nat.pow_le_pow_left hd 2
  have hspan : Submodule.span K (V : Set B) = V := Submodule.span_eq V
  have h := Submodule.exists_fun_fin_finrank_span_eq (K := K) (s := (V : Set B))
  rw [hspan] at h
  obtain ⟨b, hb, hbs, _⟩ := h
  let x (i : Fin (d ^ 2)) : B :=
    if hi : i.val < Module.finrank K V then b ⟨i.val, hi⟩ else 0
  refine ⟨x, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i, rfl⟩
    dsimp [x]
    split
    · rename_i hi
      exact hb ⟨i.val, hi⟩
    · exact J.zero_mem
  · have hsub : Set.range b ⊆ Set.range x := by
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨i.val, i.isLt.trans_le hV⟩, by simp [x, i.isLt]⟩
    have hle : V ≤ (Submodule.span B (Set.range x)).restrictScalars K := by
      exact hbs.ge.trans ((Submodule.span_mono hsub).trans
        (Submodule.span_le_restrictScalars K B _))
    exact fun _ hz => hle hz
