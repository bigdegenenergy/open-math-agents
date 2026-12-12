import OMAStatements.S_mo_386183

open OMA.S_mo_386183

theorem OMA.solution : type_of% @OMA.S_mo_386183.main := by
  intro R K _ _ _ _ _ _ π hπ S
  have hmemS : ∀ k : K, k ∈ S ↔ ∃ r : R, algebraMap R K r = k := fun k => by
    simp [S]
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hπK : algebraMap R K π ≠ 0 := (map_ne_zero_iff _ hinj).mpr hπ0
  have hdiv : ∀ (m : R), m ≠ 0 → ∀ q : K ⧸ S, ∃ q', m • q' = q := by
    intro m hm q
    induction q using Submodule.Quotient.induction_on with
    | H k =>
      refine ⟨Submodule.Quotient.mk ((algebraMap R K m)⁻¹ * k), ?_⟩
      rw [← Submodule.Quotient.mk_smul, Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀, one_mul]
      exact (map_ne_zero_iff _ hinj).mpr hm
  refine ⟨?_, ?_⟩
  · apply Module.Baer.injective
    intro I g
    obtain ⟨m, rfl⟩ := IsPrincipalIdealRing.principal I
    obtain rfl | h0 := eq_or_ne m 0
    · refine ⟨0, fun n hn ↦ ?_⟩
      rw [Submodule.span_zero_singleton] at hn
      subst hn
      exact (map_zero g).symm
    obtain ⟨q, hq⟩ := hdiv m h0 (g ⟨m, Submodule.subset_span (Set.mem_singleton _)⟩)
    refine ⟨LinearMap.toSpanSingleton R _ q, fun n hn ↦ ?_⟩
    rcases Submodule.mem_span_singleton.mp hn with ⟨n, rfl⟩
    rw [LinearMap.toSpanSingleton_apply, smul_assoc, hq, ← map_smul g]
    rfl
  · let f : R →ₗ[R] (K ⧸ S) :=
      LinearMap.toSpanSingleton R _ (Submodule.Quotient.mk (algebraMap R K π)⁻¹)
    have hf : ∀ r, f r = Submodule.Quotient.mk (algebraMap R K r * (algebraMap R K π)⁻¹) := by
      intro r
      simp only [f, LinearMap.toSpanSingleton_apply]
      rw [← Submodule.Quotient.mk_smul, Algebra.smul_def]
    have hker : ∀ r, f r = 0 ↔ π ∣ r := by
      intro r
      rw [hf, Submodule.Quotient.mk_eq_zero, hmemS]
      constructor
      · rintro ⟨s, hs⟩
        refine ⟨s, hinj ?_⟩
        rw [map_mul, hs, mul_comm, mul_assoc, inv_mul_cancel₀ hπK, mul_one]
      · rintro ⟨s, rfl⟩
        refine ⟨s, ?_⟩
        rw [map_mul, mul_comm (algebraMap R K π), mul_assoc, mul_inv_cancel₀ hπK, mul_one]
    have hrange : ∀ x : K ⧸ S, x ∈ f.range ↔ π • x = 0 := by
      intro x
      constructor
      · rintro ⟨r, rfl⟩
        rw [← map_smul, hker, smul_eq_mul]
        exact dvd_mul_right π r
      · induction x using Submodule.Quotient.induction_on with
        | H k =>
          intro hk
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hmemS] at hk
          obtain ⟨s, hs⟩ := hk
          refine ⟨s, ?_⟩
          rw [hf, hs, Algebra.smul_def, mul_comm, ← mul_assoc, inv_mul_cancel₀ hπK, one_mul]
    refine ⟨f, ?_, hrange, ?_⟩
    · ext r
      rw [LinearMap.mem_ker, hker, Ideal.mem_span_singleton]
    · intro x hx
      let J : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R (K ⧸ S) x)
      have hJ : ∀ r, r ∈ J ↔ r • x = 0 := fun r => by
        simp [J]
      have hJbot : J ≠ ⊥ := by
        induction x using Submodule.Quotient.induction_on with
        | H k =>
          obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) k
          have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
          intro hJ0
          have : b ∈ J := by
            rw [hJ, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hmemS]
            refine ⟨a, ?_⟩
            rw [← hab, Algebra.smul_def, mul_div_cancel₀]
            exact (map_ne_zero_iff _ hinj).mpr hb0
          rw [hJ0] at this
          exact hb0 ((Submodule.mem_bot R).mp this)
      obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hJbot hπ
      cases n with
      | zero =>
        exfalso
        apply hx
        have h1 : (1 : R) ∈ J := by
          rw [hn, pow_zero, Ideal.mem_span_singleton]
        rw [hJ, one_smul] at h1
        exact h1
      | succ m =>
        refine ⟨π ^ m, ?_, ?_⟩
        · intro hm
          rw [← hJ, hn, Ideal.mem_span_singleton,
            pow_dvd_pow_iff hπ0 hπ.not_isUnit] at hm
          omega
        · rw [hrange, smul_smul, ← pow_succ', ← hJ, hn]
          exact Ideal.mem_span_singleton_self _
