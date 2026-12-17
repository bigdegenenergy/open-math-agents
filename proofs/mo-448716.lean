import OMAStatements.S_mo_448716

open OMA.S_mo_448716 MvPolynomial

namespace OMA.P_mo_448716

lemma hasDerivAt_evalP {n : ℕ} (F : Fin n → MvPolynomial (Fin n) ℝ) (γ : ℝ → Fin n → ℝ)
    (t : ℝ) (hγ : HasDerivAt γ (fieldValue F (γ t)) t) (P : MvPolynomial (Fin n) ℝ) :
    HasDerivAt (fun s => eval (γ s) P) (eval (γ t) (mkDerivation ℝ F P)) t := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq =>
    have := hp.add hq
    simp only [map_add]
    exact this
  | mul_X p i hp =>
    have hi : HasDerivAt (fun s => γ s i) (fieldValue F (γ t) i) t := (hasDerivAt_pi.1 hγ) i
    have key : (fun s => eval (γ s) (p * X i)) = fun s => eval (γ s) p * γ s i := by
      funext s
      rw [map_mul, eval_X]
    have e : eval (γ t) (mkDerivation ℝ F (p * X i)) =
        eval (γ t) (mkDerivation ℝ F p) * γ t i + eval (γ t) p * fieldValue F (γ t) i := by
      rw [Derivation.leibniz, mkDerivation_X, smul_eq_mul, smul_eq_mul, map_add, map_mul,
        map_mul, eval_X]
      simp only [fieldValue]
      ring
    rw [key, e]
    exact hp.mul hi

lemma contDiff_evalP {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ 1 (fun x : Fin n → ℝ => eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : Fin n → ℝ => a))
  | add p q hp hq => simpa [map_add] using hp.add hq
  | mul_X p i hp =>
    simpa using hp.mul (contDiff_apply ℝ ℝ i)

end OMA.P_mo_448716

open OMA.P_mo_448716

theorem OMA.solution : type_of% @OMA.S_mo_448716.main := by
  intro n F x
  constructor
  · rintro ⟨γ, ε, G, hε, hG, hγ0, hγ⟩
    let I : Ideal (MvPolynomial (Fin n) ℝ) :=
      ⨅ t : Set.Ioo (-ε) ε, RingHom.ker (eval (γ t))
    have hmem : ∀ P, P ∈ I ↔ ∀ t ∈ Set.Ioo (-ε) ε, eval (γ t) P = 0 := by
      intro P
      simp only [I, Submodule.mem_iInf, RingHom.mem_ker, Subtype.forall]
    have hfg : I.FG := IsNoetherian.noetherian I
    obtain ⟨m, Q, hQ⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hfg
    have hQI : ∀ P, P ∈ Ideal.span (Set.range Q) ↔ P ∈ I := fun P => by
      change P ∈ Submodule.span _ _ ↔ _
      rw [hQ]
    have hGI : G ∈ I := (hmem G).2 fun t ht => (hγ t ht).2
    have hDall : ∀ i, ∃ c : Fin m → MvPolynomial (Fin n) ℝ,
        mkDerivation ℝ F (Q i) = ∑ j, c j * Q j := by
      intro i
      have hQi : Q i ∈ I := (hQI _).1 (Ideal.subset_span ⟨i, rfl⟩)
      have hD : mkDerivation ℝ F (Q i) ∈ I := by
        rw [hmem]
        intro t ht
        have h1 := hasDerivAt_evalP F γ t (hγ t ht).1 (Q i)
        have h2 : HasDerivAt (fun s => eval (γ s) (Q i)) 0 t := by
          apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
          exact (hmem _).1 hQi s hs
        exact h1.unique h2
      rw [← hQI, Ideal.mem_span_range_iff_exists_fun] at hD
      obtain ⟨c, hc⟩ := hD
      exact ⟨c, hc.symm⟩
    choose A hA using hDall
    refine ⟨m, Q, A, ?_, ?_, hA⟩
    · by_contra h
      push_neg at h
      apply hG
      have : G ∈ Ideal.span (Set.range Q) := (hQI G).2 hGI
      rw [Ideal.mem_span_range_iff_exists_fun] at this
      obtain ⟨c, hc⟩ := this
      rw [← hc]
      simp [h]
    · intro i
      have : Q i ∈ I := (hQI _).1 (Ideal.subset_span ⟨i, rfl⟩)
      have h0 := (hmem _).1 this 0 ⟨by linarith, hε⟩
      rwa [hγ0] at h0
  · rintro ⟨m, Q, A, ⟨i0, hi0⟩, hx, hA⟩
    have hcd : ContDiff ℝ 1 (fieldValue F) := by
      unfold fieldValue
      exact contDiff_pi.2 fun i => contDiff_evalP (F i)
    obtain ⟨α, hα0, ε, hε, hα⟩ :=
      ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
        (hcd.contDiffAt (x := x)) 0
    simp only [zero_sub, zero_add] at hα
    have hsub : Set.Icc (-(ε / 2)) (ε / 2) ⊆ Set.Ioo (-ε) ε := by
      intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hcont : ContinuousOn α (Set.Icc (-(ε / 2)) (ε / 2)) := fun t ht =>
      (hα t (hsub ht)).continuousAt.continuousWithinAt
    -- bound on coefficients
    have hcA : ContinuousOn (fun t => fun p : Fin m × Fin m => eval (α t) (A p.1 p.2))
        (Set.Icc (-(ε / 2)) (ε / 2)) := by
      apply continuousOn_pi.2
      intro p
      exact (contDiff_evalP (A p.1 p.2)).continuous.comp_continuousOn hcont
    obtain ⟨C, hC⟩ := (isCompact_Icc).exists_bound_of_continuousOn hcA
    have hCij : ∀ t ∈ Set.Icc (-(ε / 2)) (ε / 2), ∀ i j,
        |eval (α t) (A i j)| ≤ max C 0 := by
      intro t ht i j
      have := (norm_le_pi_norm
        (fun p : Fin m × Fin m => eval (α t) (A p.1 p.2)) (i, j)).trans (hC t ht)
      simpa using this.trans (le_max_left C 0)
    let v : ℝ → (Fin m → ℝ) → (Fin m → ℝ) := fun t y i => ∑ j, eval (α t) (A i j) * y j
    let q : ℝ → (Fin m → ℝ) := fun t i => eval (α t) (Q i)
    have hv : ∀ t ∈ Set.Ioo (-(ε / 2)) (ε / 2),
        LipschitzOnWith (Real.toNNReal (m * max C 0)) (v t) Set.univ := by
      intro t ht
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro y z
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      have e : (v t y - v t z) i = ∑ j, eval (α t) (A i j) * (y j - z j) := by
        simp only [v, Pi.sub_apply, ← Finset.sum_sub_distrib, mul_sub]
      rw [e]
      calc ‖∑ j, eval (α t) (A i j) * (y j - z j)‖
          ≤ ∑ j, ‖eval (α t) (A i j) * (y j - z j)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin m, max C 0 * ‖y - z‖ := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul]
          apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
          · simpa [Real.norm_eq_abs] using hCij t (Set.Ioo_subset_Icc_self ht) i j
          · have := norm_le_pi_norm (y - z) j
            simpa using this
        _ = m * max C 0 * ‖y - z‖ := by
          simp [Finset.sum_const, Finset.card_univ]
          ring
    have hqd : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt q (v t (q t)) t := by
      intro t ht
      apply hasDerivAt_pi.2
      intro i
      have := hasDerivAt_evalP F α t (hα t ht) (Q i)
      rw [hA i] at this
      simpa [v, q, map_sum] using this
    have heq := ODE_solution_unique_of_mem_Icc (v := v) (s := fun _ => Set.univ)
      (f := q) (g := fun _ => 0) (t₀ := 0) hv ⟨by linarith, by linarith⟩
      (fun t ht => (hqd t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => hqd t (hsub (Set.Ioo_subset_Icc_self ht)))
      (fun _ _ => Set.mem_univ _)
      continuousOn_const
      (fun t _ => by
        have h0 : v t 0 = 0 := by funext i; simp [v]
        show HasDerivAt _ (v t 0) t
        rw [h0]
        exact hasDerivAt_const t (0 : Fin m → ℝ))
      (fun _ _ => Set.mem_univ _)
      (by funext i; simp [q, hα0, hx])
    refine ⟨α, ε / 2, Q i0, by linarith, hi0, hα0, fun t ht => ⟨?_, ?_⟩⟩
    · exact hα t (hsub (Set.Ioo_subset_Icc_self ht))
    · have := congrFun (heq (Set.Ioo_subset_Icc_self ht)) i0
      simpa [q] using this
