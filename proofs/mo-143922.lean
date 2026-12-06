import OMAStatements.S_mo_143922

open OMA.S_mo_143922
open Function

theorem OMA.solution : type_of% @OMA.S_mo_143922.main := by
  classical
  intro p hp k hk hchar hinf V hV hnontriv hmod φ hφ hsemi n hn
  have hq : 1 < p ^ n := one_lt_pow₀ hp.out.one_lt (Nat.ne_of_gt hn)
  have hx : ∃ x : k, x ≠ x ^ (p ^ n) := by
    by_contra! h
    let P : Polynomial k := Polynomial.X ^ (p ^ n) - Polynomial.X
    have hP : P ≠ 0 := by
      intro hz
      have hc := congrArg (fun f : Polynomial k => f.coeff (p ^ n)) hz
      simpa [P, Polynomial.coeff_X_pow, Polynomial.coeff_X, ne_of_lt hq] using hc
    have hs : {x : k | P.IsRoot x} = Set.univ := by
      ext x
      simp [P, Polynomial.IsRoot, ← h x]
    apply hP
    apply Polynomial.eq_zero_of_infinite_isRoot
    rw [hs]
    exact Set.infinite_univ
  obtain ⟨x, hx⟩ := hx
  constructor
  · intro L hL hAlg σ
    refine ⟨x, ?_⟩
    rw [σ.commutes]
    intro he
    exact hx ((algebraMap k L).injective he)
  · let F : WittVector p k → WittVector p k := WittVector.frobenius
    let w := WittVector.teichmuller p x
    let A := algebraMap (WittVector p k) (CoefficientField p k)
    have hiter : ∀ (m : ℕ) (t : WittVector p k) (v : V),
        φ^[m] (A t • v) = A (F^[m] t) • φ^[m] v := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro t v
        rw [iterate_succ_apply', ih, hsemi, iterate_succ_apply', iterate_succ_apply']
    have hw : F^[n] w ≠ w := by
      intro he
      have hc := congrArg (fun t : WittVector p k => t.coeff 0) he
      change ((WittVector.frobenius : WittVector p k → WittVector p k)^[n] w).coeff 0 =
        w.coeff 0 at hc
      rw [WittVector.iterate_frobenius_coeff] at hc
      exact hx (by simpa [w] using hc.symm)
    have hv : ∃ v : V, φ^[n] v ≠ 0 := by
      by_cases hz : φ^[n] 0 = 0
      · obtain ⟨v, hv⟩ := exists_ne (0 : V)
        refine ⟨v, ?_⟩
        intro he
        exact hv (hφ.iterate n (he.trans hz.symm))
      · exact ⟨0, hz⟩
    obtain ⟨v, hv⟩ := hv
    refine ⟨A w, v, ?_⟩
    rw [hiter]
    intro he
    apply hw
    apply IsFractionRing.injective (WittVector p k) (CoefficientField p k)
    exact smul_left_injective (CoefficientField p k) hv he
