import OMAStatements.S_mo_365481

open OMA.S_mo_365481
open TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_365481.main := by
  classical
  intro E _ _ hE T
  letI : SeparableSpace ℂ := by
    apply isSeparable_univ_iff.mp
    have h := isSeparable_range Complex.equivRealProdCLM.symm.continuous
    rwa [Set.range_eq_univ.mpr Complex.equivRealProdCLM.symm.surjective] at h
  have hex : ∃ x : E, x ≠ 0 := by
    by_contra! h
    apply hE ∘ isSeparable_univ_iff.mp
    have hu : (Set.univ : Set E) = {0} := by
      ext x
      simp [h x]
    rw [hu]
    exact (Set.countable_singleton (0 : E)).isSeparable
  obtain ⟨x, hx⟩ := hex
  let f : E → E := T
  let orbit := Set.range (fun n : ℕ => f^[n] x)
  let S := Submodule.span ℂ orbit
  have hinv : S ≤ S.comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    apply Submodule.subset_span (R := ℂ)
    exact ⟨n.succ, Function.iterate_succ_apply' f n x⟩
  refine ⟨S.topologicalClosure, S.isClosed_topologicalClosure, ?_, ?_, ?_⟩
  · intro h
    have hxS : x ∈ S := Submodule.subset_span ⟨0, rfl⟩
    have hxV := S.le_topologicalClosure hxS
    rw [h, Submodule.mem_bot] at hxV
    exact hx hxV
  · intro h
    have horbit : IsSeparable orbit := (Set.countable_range _).isSeparable
    have hS : IsSeparable (S : Set E) := horbit.span
    have hV : IsSeparable (S.topologicalClosure : Set E) := hS.closure
    rw [h] at hV
    exact hE (isSeparable_univ_iff.mp hV)
  · have hm : Set.MapsTo f (S : Set E) (S : Set E) := fun _ hy => hinv hy
    exact hm.closure T.continuous
