import OMAStatements.S_mo_511833

-- Credit: @bigdegenenergy

namespace OMA.R_mo_511833_R1

open OMA.S_mo_511833 (fixedSubalgebra)

/-- In the split case, an irreducible module extends all the way to the ambient Lie algebra:
its restriction is the original module, not just a module containing one copy. -/
def H1 : Prop :=
  ∀ (g : Type) [LieRing g] [LieAlgebra ℂ g] (k : LieSubalgebra ℂ g)
    (r : g →ₗ⁅ℂ⁆ k), (∀ x : k, r (x : g) = x) →
    ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [LieRingModule k M]
      [LieModule ℂ k M] [FiniteDimensional ℂ M], LieModule.IsIrreducible ℂ k M →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : LieRingModule g V)
        (_ : LieModule ℂ g V), FiniteDimensional ℂ V ∧ LieModule.IsIrreducible ℂ g V ∧
        Nonempty (M ≃ₗ⁅ℂ,k⁆ V)

/-- The remaining branching question, for fixed-point inclusions with no Lie retraction. -/
def H2 : Prop :=
  ∀ (g : Type) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSemisimple ℂ g] (θ : g ≃ₗ⁅ℂ⁆ g), (∀ x, θ (θ x) = x) →
    (¬ ∃ r : g →ₗ⁅ℂ⁆ fixedSubalgebra θ, ∀ x : fixedSubalgebra θ, r (x : g) = x) →
    ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [LieRingModule (fixedSubalgebra θ) M]
      [LieModule ℂ (fixedSubalgebra θ) M], LieModule.IsIrreducible ℂ (fixedSubalgebra θ) M →
      (∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : LieRingModule g W)
          (_ : LieModule ℂ g W), FiniteDimensional ℂ W ∧
          ∃ f : M →ₗ⁅ℂ, fixedSubalgebra θ⁆ W, Function.Injective f) →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : LieRingModule g V)
        (_ : LieModule ℂ g V), FiniteDimensional ℂ V ∧ LieModule.IsIrreducible ℂ g V ∧
        Module.finrank ℂ (M →ₗ⁅ℂ, fixedSubalgebra θ⁆ V) = 1

/-- Pull back the action along the retraction. Every submodule for the pulled-back
ambient action is stable under the original action, by the section identity. -/
theorem h1_proved : H1 := by
  intro g _ _ k r hr M aM mM lM _ hfin hM
  letI := hM
  letI : Nontrivial M := LieModule.nontrivial_of_isIrreducible ℂ k M
  let lG : LieRingModule g M := LieRingModule.compLieHom M r
  letI := lG
  let lmG : LieModule ℂ g M := LieModule.compLieHom M r
  letI := lmG
  refine ⟨M, aM, mM, lG, lmG, hfin, ?_, ?_⟩
  · apply LieModule.IsIrreducible.mk
    intro N hN
    let K : LieSubmodule ℂ k M :=
      { N.toSubmodule with
        lie_mem := by
          intro x m hm
          have h : @Bracket.bracket k M lM.toBracket (r (x : g)) m ∈ N :=
            N.lie_mem (x := (x : g)) hm
          rw [hr x] at h
          exact h }
    rcases IsSimpleOrder.eq_bot_or_eq_top K with hK | hK
    · exfalso
      apply hN
      ext m
      change m ∈ K ↔ m ∈ (⊥ : LieSubmodule ℂ k M)
      rw [hK]
    · ext m
      change m ∈ K ↔ m ∈ (⊤ : LieSubmodule ℂ k M)
      rw [hK]
  · let lK : LieRingModule k M := k.lieRingModule
    refine ⟨@LieModuleEquiv.mk ℂ k M M _ _ aM aM mM mM lM lK ?_ id ?_ ?_⟩
    · refine @LieModuleHom.mk ℂ k M M _ _ aM aM mM mM lM lK LinearMap.id ?_
      intro x m
      change @Bracket.bracket k M lM.toBracket x m =
        @Bracket.bracket k M lM.toBracket (r (x : g)) m
      rw [hr x]
    · intro m; rfl
    · intro m; rfl

/-- Schur's lemma in the form needed for the split case. -/
private theorem finrank_end (k M : Type) [LieRing k] [LieAlgebra ℂ k]
    [AddCommGroup M] [Module ℂ M] [LieRingModule k M] [LieModule ℂ k M]
    [FiniteDimensional ℂ M] [LieModule.IsIrreducible ℂ k M] :
    Module.finrank ℂ (M →ₗ⁅ℂ,k⁆ M) = 1 := by
  letI : Nontrivial M := LieModule.nontrivial_of_isIrreducible ℂ k M
  let i : M →ₗ⁅ℂ,k⁆ M := LieModuleHom.id
  have hi : i ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : M)
    intro he
    apply hv
    exact DFunLike.congr_fun he v
  apply Module.finrank_of_bijective_toSpanSingleton (x := i)
  constructor
  · intro a b hab
    have h : (a - b) • i = 0 := by
      simpa [sub_smul, sub_eq_zero] using hab
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hi)
  · intro f
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (f : M →ₗ[ℂ] M)
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have hv' : f v = c • v := Module.End.mem_eigenspace_iff.mp hv.1
    let d := f - c • i
    have hmem : v ∈ d.ker := by
      change d v = 0
      change f v - c • v = 0
      rw [hv', sub_self]
    have hne : d.ker ≠ ⊥ := by
      intro hb
      rw [hb] at hmem
      exact hv.2 (by simpa using hmem)
    have ht : d.ker = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left hne
    refine ⟨c, ?_⟩
    ext m
    have hm : m ∈ d.ker := by simp [ht]
    change f m - c • m = 0 at hm
    exact (sub_eq_zero.mp hm).symm

private theorem finrank_hom_of_equiv (k M V : Type) [LieRing k] [LieAlgebra ℂ k]
    [AddCommGroup M] [Module ℂ M] [LieRingModule k M] [LieModule ℂ k M]
    [AddCommGroup V] [Module ℂ V] [LieRingModule k V] [LieModule ℂ k V]
    [FiniteDimensional ℂ M] [LieModule.IsIrreducible ℂ k M] (e : M ≃ₗ⁅ℂ,k⁆ V) :
    Module.finrank ℂ (M →ₗ⁅ℂ,k⁆ V) = 1 := by
  let E : (M →ₗ⁅ℂ,k⁆ V) ≃ₗ[ℂ] (M →ₗ⁅ℂ,k⁆ M) :=
    { toFun := fun f => e.symm.toLieModuleHom.comp f
      invFun := fun f => e.toLieModuleHom.comp f
      left_inv := by intro f; ext m; exact e.apply_symm_apply (f m)
      right_inv := by intro f; ext m; exact e.symm_apply_apply (f m)
      map_add' := by intro f h; ext m; exact map_add e.symm (f m) (h m)
      map_smul' := by intro a f; ext m; exact map_smul e.symm a (f m) }
  exact E.finrank_eq.trans (finrank_end k M)

theorem main : H1 → H2 → type_of% @OMA.S_mo_511833.main := by
  classical
  intro h1 h2 g _ _ _ _ θ hθ M _ _ _ _ hM hocc
  by_cases hr : ∃ r : g →ₗ⁅ℂ⁆ fixedSubalgebra θ, ∀ x : fixedSubalgebra θ, r (x : g) = x
  · obtain ⟨r, hr⟩ := hr
    obtain ⟨W, aW, mW, lW, lmW, hW, f, hf⟩ := hocc
    letI : FiniteDimensional ℂ W := hW
    letI : FiniteDimensional ℂ M := FiniteDimensional.of_injective f.toLinearMap hf
    letI := hM
    obtain ⟨V, aV, mV, lV, lmV, hV, hiV, ⟨e⟩⟩ := h1 g (fixedSubalgebra θ) r hr M hM
    exact ⟨V, aV, mV, lV, lmV, hV, hiV, finrank_hom_of_equiv _ _ _ e⟩
  · exact h2 g θ hθ hr M hM hocc

end OMA.R_mo_511833_R1
