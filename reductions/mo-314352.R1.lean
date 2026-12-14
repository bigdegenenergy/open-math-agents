import OMAStatements.S_mo_314352

namespace OMA.R_mo_314352_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_314352 (IsProjectiveCover OmegaTwoIsTau)

/-- In the hereditary case the syzygy condition forces semisimplicity, not just
selfinjectivity. It suffices to test hereditariness on finitely generated projectives. -/
def H1 : Prop :=
  ∀ (R A : Type) [CommRing R] [IsArtinianRing R] [Ring A] [Algebra R A] [Module.Finite R A],
    (∀ P : ModuleCat.{0} A, Module.Finite A P → Module.Projective A P →
      ∀ K : Submodule A P, Module.Projective A K) →
    (∀ S : ModuleCat.{0} A, IsSimpleModule A S → Module.Projective A S ∨ OmegaTwoIsTau A S) →
    IsSemisimpleRing A

/-- Open remainder, localized to one composition-factor step in the lattice of left
ideals of a nonhereditary algebra. The cover relation `I ⋖ J` means `J/I` is simple. -/
def H2 : Prop :=
  ∀ (R A : Type) [CommRing R] [IsArtinianRing R] [Ring A] [Algebra R A] [Module.Finite R A],
    (¬ ∀ P : ModuleCat.{0} A, Module.Finite A P → Module.Projective A P →
      ∀ K : Submodule A P, Module.Projective A K) →
    (∀ S : ModuleCat.{0} A, IsSimpleModule A S → Module.Projective A S ∨ OmegaTwoIsTau A S) →
    ∀ (I J : Ideal A) (h : I ⋖ J) (f : I →ₗ[A] A),
      ∃ g : J →ₗ[A] A, g.comp (Submodule.inclusion h.le) = f

theorem projective_cover_ker_eq_bot {A P M : Type} [Ring A]
    [AddCommGroup P] [Module A P] [AddCommGroup M] [Module A M]
    (p : P →ₗ[A] M) (hp : IsProjectiveCover p) [Module.Projective A M] :
    LinearMap.ker p = ⊥ := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp.2.2.1)
  have hs' (x : M) : p (s x) = x := LinearMap.congr_fun hs x
  have hsup : LinearMap.range s ⊔ LinearMap.ker p = ⊤ := by
    apply top_unique
    intro x _
    exact Submodule.mem_sup.mpr ⟨s (p x), ⟨p x, rfl⟩, x - s (p x),
      LinearMap.mem_ker.mpr (by rw [map_sub, hs', sub_self]), by rw [add_comm, sub_add_cancel]⟩
  have htop := hp.2.2.2 _ hsup
  apply (LinearMap.ker_eq_bot').mpr
  intro x hx
  have hmem : x ∈ LinearMap.range s := htop.symm ▸ Submodule.mem_top
  obtain ⟨y, rfl⟩ := hmem
  rw [hs'] at hx
  rw [hx, map_zero]

private theorem semisimple_of_simple_projective (A : Type) [Ring A]
    (h : ∀ S : ModuleCat.{0} A, IsSimpleModule A S → Module.Projective A S) :
    IsSemisimpleRing A := by
  apply sSup_simples_eq_top_iff_isSemisimpleModule.mp
  by_contra hproper
  obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ hproper
  have hsimp : IsSimpleModule A (A ⧸ (I : Submodule A A)) :=
    isSimpleModule_iff_quot_maximal.mpr ⟨I, hI, ⟨LinearEquiv.refl A _⟩⟩
  have : Module.Projective A (A ⧸ (I : Submodule A A)) :=
    h (ModuleCat.of A (A ⧸ (I : Submodule A A))) hsimp
  obtain ⟨s, hs⟩ := (Submodule.mkQ (I : Submodule A A)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _))
  have hs' (x : A ⧸ (I : Submodule A A)) : (I : Submodule A A).mkQ (s x) = x :=
    LinearMap.congr_fun hs x
  have he : Function.LeftInverse (I : Submodule A A).mkQ s := hs'
  have hsimple_range : IsSimpleModule A (LinearMap.range s) :=
    (LinearEquiv.ofInjective s he.injective).isSimpleModule_iff.mp hsimp
  have hle' : LinearMap.range s ≤ (I : Submodule A A) :=
    le_trans (le_sSup hsimple_range) hle
  apply hI.ne_top (top_unique ?_)
  intro x _
  have hmem : s ((I : Submodule A A).mkQ x) ∈ (I : Submodule A A) := hle' ⟨_, rfl⟩
  have hker : s ((I : Submodule A A).mkQ x) ∈ LinearMap.ker (Submodule.mkQ I) := by
    simpa only [Submodule.ker_mkQ] using hmem
  change x ∈ (I : Submodule A A)
  rw [← Submodule.ker_mkQ (I : Submodule A A)]
  exact LinearMap.mem_ker.mpr ((hs' ((I : Submodule A A).mkQ x)).symm.trans
    (LinearMap.mem_ker.mp hker))

/-- The hereditary case is proved: the second cover of a nonprojective simple
would have projective codomain, hence zero kernel, impossible in an almost split sequence. -/
theorem hereditary_case : H1 := by
  intro R A _ _ _ _ _ hher hmatch
  apply semisimple_of_simple_projective A
  intro S hS
  rcases hmatch S hS with hproj | ⟨P₀, P₁, E, p₀, p₁, f, g, hp₀, hp₁, har⟩
  · exact hproj
  · have := hher P₀ hp₀.2.1 hp₀.1 (LinearMap.ker p₀)
    have hk := projective_cover_ker_eq_bot p₁ hp₁
    have hsub := (Submodule.subsingleton_iff_eq_bot).mpr hk
    exact (not_nontrivial_iff_subsingleton.mpr hsub har.2.2.2.2.1.1).elim

/-- On a ring of finite length, extending across covers of left ideals suffices for
Baer's criterion: iterate the one-step extension until the domain is the whole ring. -/
private theorem injective_of_cover_extensions (A : Type) [Ring A] [IsArtinianRing A]
    (hstep : ∀ (I J : Ideal A) (h : I ⋖ J) (f : I →ₗ[A] A),
      ∃ g : J →ₗ[A] A, g.comp (Submodule.inclusion h.le) = f) : Module.Injective A A := by
  have hbaer : Module.Baer A A := by
    have wf : WellFounded ((· > ·) : Ideal A → Ideal A → Prop) :=
      isNoetherian_iff.mp (inferInstance : IsNoetherian A A)
    have wa : WellFounded ((· < ·) : Ideal A → Ideal A → Prop) := wellFounded_lt
    have := IsStronglyAtomic.of_wellFounded_lt wa
    intro I
    induction I using wf.induction with
    | h I ih =>
      intro f
      by_cases ht : I = ⊤
      · subst I
        exact ⟨f.comp Submodule.topEquiv.symm.toLinearMap, fun _ _ => rfl⟩
      · obtain ⟨J, hIJ, _⟩ := (lt_top_iff_ne_top.mpr ht).exists_covby_le
        obtain ⟨g, hg⟩ := hstep I J hIJ f
        obtain ⟨F, hF⟩ := ih J hIJ.lt g
        refine ⟨F, ?_⟩
        intro x hx
        exact (hF x (hIJ.le hx)).trans (LinearMap.congr_fun hg ⟨x, hx⟩)
  exact hbaer.injective

theorem main : H1 → H2 → type_of% @OMA.S_mo_314352.main := by
  intro h₁ h₂ R A _ _ _ _ _ hmatch
  classical
  by_cases hh : ∀ P : ModuleCat.{0} A, Module.Finite A P → Module.Projective A P →
      ∀ K : Submodule A P, Module.Projective A K
  · have := h₁ R A hh hmatch
    exact Module.injective_of_isSemisimpleRing A A
  · have := IsArtinianRing.of_finite R A
    exact injective_of_cover_extensions A (h₂ R A hh hmatch)

end OMA.R_mo_314352_R1
