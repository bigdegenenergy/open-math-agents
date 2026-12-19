import OMAStatements.S_mo_226380

open OMA.S_mo_226380

namespace OMA.P_mo_226380

variable {X : Type} [TopologicalSpace X] {p : ℕ}

lemma boundary_single (γ : C(unitInterval, X)) (a : ZMod p) :
    boundary X p (Finsupp.single γ a) =
      a • (Finsupp.single (γ 1) 1 - Finsupp.single (γ 0) 1) := by
  simp [boundary]

lemma boundaries_le : boundaries X p ≤ LinearMap.ker (boundary X p) := by
  rw [boundaries, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  change boundary X p (faces X p s) = 0
  simp only [faces, map_add, map_sub, boundary_single, one_smul]
  let a : X := s ⟨(0, 0), le_rfl⟩
  let b : X := s ⟨(0, 1), bot_le⟩
  let c : X := s ⟨(1, 1), le_rfl⟩
  change (Finsupp.single c 1 - Finsupp.single b 1) -
    (Finsupp.single c 1 - Finsupp.single a 1) +
    (Finsupp.single b 1 - Finsupp.single a 1) = (0 : X →₀ ZMod p)
  abel

noncomputable def augmentation : (X →₀ ZMod p) →ₗ[ZMod p] ZMod p :=
  Finsupp.linearCombination (ZMod p) fun _ => 1

lemma augmentation_boundary :
    (augmentation (X := X) (p := p)).comp (boundary X p) = 0 := by
  apply Finsupp.lhom_ext
  intro γ a
  simp [boundary_single, augmentation]

end OMA.P_mo_226380

open OMA.P_mo_226380

theorem OMA.solution : type_of% @OMA.S_mo_226380.main := by
  classical
  intro X _ _ p ι _ dim point
  refine ⟨boundaries_le, ?_, ?_⟩
  · constructor
    · rintro ⟨c, γ, _, hγ⟩
      have h := LinearMap.congr_fun (augmentation_boundary (X := X) (p := p)) γ
      simpa [LinearMap.comp_apply, hγ, eulerCycle, augmentation] using h
    · intro h
      let x : X := Classical.choice (inferInstance : Nonempty X)
      let γ (i : ι) : C(unitInterval, X) := (PathConnectedSpace.somePath x (point i)).toContinuousMap
      have h₀ (i : ι) : γ i 0 = x := (PathConnectedSpace.somePath x (point i)).source
      have h₁ (i : ι) : γ i 1 = point i := (PathConnectedSpace.somePath x (point i)).target
      let a (i : ι) : ZMod p := (-1) ^ dim i
      let chain : Chains X p := ∑ i, Finsupp.single (γ i) (a i)
      refine ⟨_, chain, rfl, ?_⟩
      have ha : ∑ i, a i = 0 := h
      simp only [chain, map_sum, boundary_single, h₀, h₁, smul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_smul, ha, zero_smul, sub_zero]
      rfl
  · let B := boundaries X p
    let f := B.liftQ (boundary X p) boundaries_le
    have hf (z : X →₀ ZMod p) (c : Classes X p) : represents X p z c ↔ f c = z := by
      change (∃ γ, B.mkQ γ = c ∧ boundary X p γ = z) ↔ f c = z
      constructor
      · rintro ⟨γ, rfl, hγ⟩
        exact hγ
      · intro hc
        obtain ⟨γ, rfl⟩ := B.mkQ_surjective c
        exact ⟨γ, rfl, hc⟩
    intro c hc d
    rw [hf] at hc
    simp only [hf]
    constructor
    · intro hd
      refine ⟨d - c, ⟨by rw [map_sub, hd, hc, sub_self], sub_add_cancel _ _⟩, ?_⟩
      rintro h ⟨_, hh⟩
      exact eq_sub_of_add_eq hh
    · rintro ⟨h, ⟨hh, rfl⟩, _⟩
      rw [map_add, hh, zero_add, hc]
