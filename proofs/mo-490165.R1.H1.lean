import OMAReductions.R_mo_490165_R1

-- Credit: @bigdegenenergy

open CategoryTheory

private theorem simple_comm_finrank {K : Type} [Group K] [IsMulCommutative K]
    (W : FDRep ℂ K) [Simple W] : Module.finrank ℂ W = 1 := by
  -- The action of each group element is an equivariant endomorphism.
  have hscalar (g : K) : ∃ c : ℂ, W.ρ g = c • LinearMap.id := by
    let a : W ⟶ W := ⟨Action.ρ W g, fun h => by
      simpa only [map_mul, End.mul_def] using congrArg (Action.ρ W) (mul_comm' g h)⟩
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ a
    exact ⟨c, (congrArg (fun f : W ⟶ W => f.hom.hom.hom) hc).symm⟩
  -- Once the action is scalar, every linear endomorphism is equivariant.
  let lift (f : W →ₗ[ℂ] W) : W ⟶ W :=
    ⟨InducedCategory.homMk (ModuleCat.ofHom f), fun g => by
      apply InducedCategory.hom_ext
      apply ModuleCat.hom_ext
      change f.comp (W.ρ g) = (W.ρ g).comp f
      obtain ⟨c, hc⟩ := hscalar g
      rw [hc]
      ext x
      simp⟩
  let e : (W ⟶ W) ≃ₗ[ℂ] (W →ₗ[ℂ] W) :=
    { toFun := fun f => f.hom.hom.hom
      invFun := lift
      left_inv := fun f => by
        apply Action.hom_ext
        apply InducedCategory.hom_ext
        apply ModuleCat.hom_ext
        rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hd := (e.finrank_eq).symm.trans (finrank_endomorphism_simple_eq_one ℂ W)
  rw [Module.finrank_linearMap] at hd
  exact Nat.eq_one_of_dvd_one ⟨_, hd.symm⟩

theorem OMA.solution : OMA.R_mo_490165_R1.H1 := by
  intro G _ _ D hc W hW
  have := hc
  have := hW
  exact simple_comm_finrank W
