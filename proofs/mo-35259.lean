import OMAStatements.S_mo_35259

open OMA.S_mo_35259

theorem OMA.solution : type_of% @OMA.S_mo_35259.main := by
  intro n w
  classical
  unfold permutohedron
  let orbit := Set.range (fun σ : Equiv.Perm (Fin n) => w ∘ σ)
  change (convexHull ℝ orbit).Nonempty ∧ IsCompact (convexHull ℝ orbit) ∧
    Convex ℝ (convexHull ℝ orbit) ∧
    (∀ (τ : Equiv.Perm (Fin n)) (x : Fin n → ℝ),
      x ∈ convexHull ℝ orbit → x ∘ τ ∈ convexHull ℝ orbit) ∧
    (∀ x ∈ convexHull ℝ orbit, ∑ i, x i = ∑ i, w i)
  refine ⟨⟨_, subset_convexHull ℝ orbit ⟨Equiv.refl _, rfl⟩⟩,
    (Set.finite_range _).isCompact_convexHull ℝ, convex_convexHull ℝ orbit, ?_, ?_⟩
  · intro τ x hx
    let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun y => y ∘ τ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hsub : convexHull ℝ orbit ⊆ f ⁻¹' convexHull ℝ orbit := by
      refine convexHull_min ?_ ((convex_convexHull ℝ orbit).linear_preimage f)
      rintro _ ⟨σ, rfl⟩
      exact subset_convexHull ℝ orbit ⟨τ.trans σ, rfl⟩
    exact hsub hx
  · let f : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y => ∑ i, y i
        map_add' := fun y z => Finset.sum_add_distrib
        map_smul' := fun a y => by
          change (∑ i, a • y i) = a • ∑ i, y i
          exact Finset.smul_sum.symm }
    have hsub : convexHull ℝ orbit ⊆ f ⁻¹' {∑ i, w i} := by
      refine convexHull_min ?_ ((convex_singleton _).linear_preimage f)
      rintro _ ⟨σ, rfl⟩
      apply Set.mem_singleton_iff.mpr
      exact Equiv.sum_comp σ w
    intro x hx
    exact Set.mem_singleton_iff.mp (hsub hx)
