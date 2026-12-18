import OMAStatements.S_mo_212598

open OMA.S_mo_212598
open Set Topology Function

namespace OMA.P_mo_212598

noncomputable section

def squaring (z : Circle) : Circle := z ^ 2

private lemma same_square {z w : Circle} (h : squaring z = squaring w) :
    z = w ∨ z = -w := by
  have hc : (z : ℂ) ^ 2 = (w : ℂ) ^ 2 := congrArg (fun v : Circle => (v : ℂ)) h
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hc with h₁ | h₂
  · exact Or.inl (Circle.ext h₁)
  · exact Or.inr (Circle.ext h₂)

private lemma square_neg (z : Circle) : squaring (-z) = squaring z := by
  apply Circle.ext
  simp [squaring]

private lemma square_cover : IsCoveringMap squaring := by
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have h₀ := (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isCoveringMap
  have h := (h₀.comp_homeomorph e.symm).homeomorph_comp e
  have he (x : AddCircle (1 : ℝ)) : e (2 • x) = squaring (e x) := by
    simp only [e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_nsmul, squaring]
  convert h using 1
  funext z
  exact ((he (e.symm z)).trans (congrArg squaring (e.apply_symm_apply z))).symm

private lemma square_surj : Surjective squaring := by
  intro z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine ⟨Circle.exp (t / 2), ?_⟩
  rw [squaring, pow_two, ← Circle.exp_add, add_halves]

private def twoPointSphere : Bool ≃ₜ Sphere 0 := by
  let e : Bool ≃ OnePoint (Euc 0) :=
    { toFun := fun b => if b then ((0 : Euc 0) : OnePoint (Euc 0)) else OnePoint.infty
      invFun := fun u => u.elim false (fun _ => true)
      left_inv := by intro b; cases b <;> rfl
      right_inv := by
        intro u
        cases u with
        | infty => rfl
        | coe x =>
          have hx : x = 0 := Subsingleton.elim _ _
          subst x
          rfl }
  letI : Finite (OnePoint (Euc 0)) := Finite.of_equiv Bool e
  letI : DiscreteTopology (OnePoint (Euc 0)) :=
    DiscreteTopology.of_finite_of_isClosed_singleton fun _ => isClosed_singleton
  exact e.toHomeomorphOfDiscrete.trans
    (onePointEquivSphereOfFinrankEq (ι := Fin (0 + 1)) (V := Euc 0) (by simp [Euc]))

private def fiberEquiv (b : Circle) : Bool ≃ (squaring ⁻¹' {b}) := by
  let w := Classical.choose (square_surj b)
  have hw : squaring w = b := Classical.choose_spec (square_surj b)
  let u : squaring ⁻¹' {b} := ⟨w, hw⟩
  let v : squaring ⁻¹' {b} := ⟨-w, (square_neg w).trans hw⟩
  refine Equiv.ofBijective (fun t => if t then v else u) ⟨?_, ?_⟩
  · intro x y h
    have huv : v ≠ u := fun h' => w.neg_ne_self (congrArg Subtype.val h')
    cases x <;> cases y <;> simp_all
  · intro x
    rcases same_square ((show squaring x.val = b from x.2).trans hw.symm) with h | h
    · exact ⟨false, Subtype.ext h.symm⟩
    · exact ⟨true, Subtype.ext h.symm⟩

private lemma sphere_bundle (b : Circle) :
    ∃ t : Bundle.Trivialization (Sphere 0) squaring, b ∈ t.baseSet := by
  have h := square_cover b
  letI : DiscreteTopology (squaring ⁻¹' {b}) := h.1
  letI : Nonempty (squaring ⁻¹' {b}) := ⟨fiberEquiv b false⟩
  let e := (fiberEquiv b).toHomeomorphOfDiscrete.symm.trans twoPointSphere
  exact ⟨h.toTrivialization.transFiberHomeomorph e, h.mem_toTrivialization_baseSet⟩

private lemma circle_pair : ManifoldPair ({1} : Set Circle) := by
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  letI : ChartedSpace (Euc 1) Circle :=
    EuclideanSpace.instChartedSpaceSphere (E := ℂ) (n := 1)
  refine ⟨inferInstance, inferInstance, 1, 0, ⟨inferInstance⟩, ?_⟩
  intro x hx
  have hx' : x = 1 := hx
  subst x
  let e := chartAt (Euc 1) (1 : Circle)
  have h₁ : (1 : Circle) ∈ e.source := mem_chart_source (Euc 1) _
  refine ⟨e, affineSpan ℝ {e 1}, h₁, ?_, ?_⟩
  · simp [direction_affineSpan]
  · intro y hy
    change y = 1 ↔ e y ∈ affineSpan ℝ ({e 1} : Set (Euc 1))
    rw [AffineSubspace.mem_affineSpan_singleton]
    exact ⟨fun h => congrArg e h, e.injOn hy h₁⟩

private lemma no_section (s : C(Circle, Circle)) (hs : ∀ b, squaring (s b) = b) : False := by
  let K := squaring ⁻¹' ({1} : Set Circle)
  letI : DiscreteTopology K := (square_cover 1).1
  let f : Circle → K := fun z => ⟨z / s (squaring z), by
    change (z / s (squaring z)) ^ 2 = 1
    rw [div_pow, ← show squaring z = z ^ 2 from rfl]
    change squaring z / squaring (s (squaring z)) = 1
    rw [hs, div_self']⟩
  have hc : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_id.div' (s.continuous.comp square_cover.continuous)
  have h := (inferInstance : PreconnectedSpace Circle).constant hc (x := s 1) (y := -s 1)
  have h' : s 1 / s (squaring (s 1)) = -s 1 / s (squaring (-s 1)) :=
    congrArg Subtype.val h
  rw [square_neg, div_left_inj] at h'
  exact (s 1).neg_ne_self h'.symm

end

end OMA.P_mo_212598

open OMA.P_mo_212598 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212598.main) := by
  intro h
  let A : Set Circle := {1}
  let a : C(A, Circle) := ContinuousMap.const A 1
  let z : Sphere 0 := twoPointSphere false
  have ha (x : A) : squaring (a x) = x := by
    have hx : (x : Circle) = 1 := x.2
    simp [a, squaring, hx]
  obtain ⟨e⟩ := h 0 Circle Circle A squaring a z (Or.inl circle_pair) sphere_bundle ha
  let g : BasedMaps A z := ⟨ContinuousMap.const (Collapsed A) z, rfl⟩
  exact no_section (e.symm g).val (e.symm g).property.1
