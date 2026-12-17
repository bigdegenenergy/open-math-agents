import OMAReductions.R_mo_365478_R1

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_365478_R1.H1 := by
  intro k A _ _ _ _ h
  obtain ⟨f, hf, a, ha⟩ := h
  let g : A →ₐ[k] RatFunc k := (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k)).comp f
  have hg : Function.Injective g := (RatFunc.algebraMap_injective k).comp hf
  let F : FractionRing A →ₐ[k] RatFunc k := IsFractionRing.liftAlgHom (g := g) hg
  have hF : F.fieldRange ≠ ⊥ := by
    intro he
    have hm : F (algebraMap A (FractionRing A) a) ∈ F.fieldRange :=
      AlgHom.mem_fieldRange.mpr ⟨_, rfl⟩
    rw [he, IntermediateField.mem_bot] at hm
    obtain ⟨c, hc⟩ := hm
    apply ha c
    apply RatFunc.algebraMap_injective k
    change g a = algebraMap (Polynomial k) (RatFunc k) (Polynomial.C c)
    calc
      g a = F (algebraMap A (FractionRing A) a) :=
        (IsFractionRing.lift_algebraMap (K := FractionRing A) hg a).symm
      _ = algebraMap k (RatFunc k) c := hc.symm
      _ = algebraMap (Polynomial k) (RatFunc k) (Polynomial.C c) := by
        rw [RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C]
  exact ⟨F.equivFieldRange.trans (RatFunc.Luroth.algEquiv hF).symm⟩
