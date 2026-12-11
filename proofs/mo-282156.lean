import OMAStatements.S_mo_282156

open OMA.S_mo_282156 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_282156.main := by
  classical
  intro K A₀ A _ _ _ _ _ n φ f
  constructor
  · rintro ⟨I, hI, _, hbound⟩
    by_contra h
    apply hI (I.eq_top_iff_one.mpr (hbound 1 ?_))
    intro k
    have hk : evaluationIdeal φ f k = ⊤ := by
      by_contra hk
      exact h ⟨k, hk⟩
    rw [hk]
    exact Submodule.mem_top
  · rintro ⟨k, hk⟩
    let a : A := algebraMap K A k
    let v : Fin n → A := fun i => φ ((f i).eval (algebraMap K A₀ k))
    let J : Ideal A := evaluationIdeal φ f k
    let S : Set A[X] := insert (X - C a) (Set.range (fun i => C (v i)))
    let I : Ideal A[X] := Ideal.span S
    have heval : I ≤ Ideal.comap (evalRingHom a) J := by
      apply Ideal.span_le.mpr
      intro p hp
      rcases Set.mem_insert_iff.mp hp with rfl | hp
      · change (X - C a : A[X]).eval a ∈ J
        simpa using J.zero_mem
      · obtain ⟨i, rfl⟩ := hp
        change (C (v i)).eval a ∈ J
        rw [eval_C]
        exact Ideal.subset_span (Set.mem_range_self i)
    have hC : J ≤ Ideal.comap C I := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))
    refine ⟨I, ?_, Submodule.fg_span ((Set.finite_range _).insert _), ?_⟩
    · intro htop
      apply hk
      apply J.eq_top_iff_one.mpr
      have h1 := heval (I.eq_top_iff_one.mp htop)
      change (1 : A[X]).eval a ∈ J at h1
      simpa using h1
    · intro F hF
      have hconst : C (F.eval a) ∈ I := hC (hF k)
      have hx : X - C a ∈ I := Ideal.subset_span (Set.mem_insert _ _)
      obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := F)
      have hdiff : F - C (F.eval a) ∈ I := by
        rw [hQ, mul_comm]
        exact I.mul_mem_left Q hx
      simpa using I.add_mem hdiff hconst
