import OMAReductions.R_mo_352011_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_352011
open scoped CStarAlgebra

private noncomputable def orbitMap {A H : Type} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (x : H) : A →ₗ[ℂ] H where
  toFun a := π a x
  map_add' a b := by rw [map_add, ContinuousLinearMap.add_apply]
  map_smul' c a := by rw [map_smul, ContinuousLinearMap.smul_apply]; rfl

private theorem orbit_dense {A H : Type} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (x : H) (hπ : IsIrreducible π)
    (hx : ∃ a, π a x ≠ 0) : DenseRange (orbitMap π x) := by
  let f := orbitMap π x
  let S := LinearMap.range f
  have hinv (a : A) : ∀ z ∈ S.topologicalClosure, π a z ∈ S.topologicalClosure := by
    intro z hz
    have hsubset : (S : Set H) ⊆ (π a) ⁻¹' (S.topologicalClosure : Set H) := by
      rintro _ ⟨b, rfl⟩
      apply S.le_topologicalClosure
      change π a (π b x) ∈ LinearMap.range f
      exact ⟨a * b, by change π (a * b) x = _; rw [map_mul, ContinuousLinearMap.mul_apply]⟩
    exact closure_minimal hsubset
      (S.isClosed_topologicalClosure.preimage (π a).continuous) hz
  rcases hπ.2 _ S.isClosed_topologicalClosure hinv with h | h
  · obtain ⟨a, ha⟩ := hx
    have hm : f a ∈ S.topologicalClosure := S.le_topologicalClosure ⟨a, rfl⟩
    rw [h] at hm
    rw [Submodule.mem_bot] at hm
    exact (ha hm).elim
  · intro z
    change z ∈ S.topologicalClosure
    rw [h]
    exact Submodule.mem_top

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_352011_R1.H3 := by
  intro A _ H _ _ _ K _ _ _ π ρ x y hπ hρ hx hn
  let f := orbitMap π x
  let g := orbitMap ρ y
  have hnorm (a : A) : ‖f a‖ = ‖g a‖ := hn a
  have hy : ∃ a, ρ a y ≠ 0 := by
    obtain ⟨a, ha⟩ := hx
    refine ⟨a, fun he => ha (norm_eq_zero.mp ?_)⟩
    rw [hn a, he, norm_zero]
  have hf : DenseRange f := orbit_dense π x hπ hx
  have hg : DenseRange g := orbit_dense ρ y hρ hy
  have hker : LinearMap.ker f = LinearMap.ker g := by
    ext a
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← norm_eq_zero, hnorm, norm_eq_zero]
  -- Transport across the common algebraic quotient to match the two orbits.
  let E := (LinearMap.range f).subtype
  let F := (LinearMap.range g).subtype
  let e : LinearMap.range f ≃ₗ[ℂ] LinearMap.range g :=
    f.quotKerEquivRange.symm.trans
      ((Submodule.quotEquivOfEq _ _ hker).trans g.quotKerEquivRange)
  have he (a : A) : F (e (f.rangeRestrict a)) = g a := by
    change (↑(e (f.rangeRestrict a)) : K) = g a
    change (↑(g.quotKerEquivRange ((Submodule.quotEquivOfEq _ _ hker)
      (f.quotKerEquivRange.symm ⟨f a, _⟩))) : K) = g a
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    change (↑(g.quotKerEquivRange ((Submodule.quotEquivOfEq _ _ hker)
      (Submodule.Quotient.mk a))) : K) = g a
    rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivRange_apply_mk]
  have hE : DenseRange E := by
    intro z
    apply closure_mono (s := Set.range f) _ (hf z)
    rintro _ ⟨a, rfl⟩
    exact ⟨f.rangeRestrict a, rfl⟩
  have hF : DenseRange F := by
    intro z
    apply closure_mono (s := Set.range g) _ (hg z)
    rintro _ ⟨a, rfl⟩
    exact ⟨g.rangeRestrict a, rfl⟩
  have hiso (z : LinearMap.range f) : ‖F (e z)‖ = ‖E z‖ := by
    obtain ⟨a, rfl⟩ := f.surjective_rangeRestrict z
    rw [he a]
    exact (hnorm a).symm
  -- Extend the orbit isometry to both Hilbert spaces.
  let U : H ≃ₗᵢ[ℂ] K := e.extendOfIsometry E F hE hF hiso
  have hU (a : A) : U (f a) = g a :=
    (e.extendOfIsometry_eq E F hE hF hiso (f.rangeRestrict a)).trans (he a)
  refine ⟨U, fun a z => hf.induction_on (p := fun z => U (π a z) = ρ a (U z)) z ?_ ?_⟩
  · exact isClosed_eq (U.continuous.comp (π a).continuous)
      ((ρ a).continuous.comp U.continuous)
  · intro b
    have hπmul : π a (f b) = f (a * b) := by
      change π a (π b x) = π (a * b) x
      rw [map_mul, ContinuousLinearMap.mul_apply]
    rw [hπmul, hU, hU]
    change ρ (a * b) y = ρ a (ρ b y)
    rw [map_mul, ContinuousLinearMap.mul_apply]
