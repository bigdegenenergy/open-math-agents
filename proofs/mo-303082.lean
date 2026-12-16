import OMAStatements.S_mo_303082

namespace OMA.P_mo_303082

open MvPowerSeries OMA.S_mo_303082

variable {R : Type*} [CommRing R] {n : ℕ}

private theorem shift_substitutable (a : Fin n → R) (ha : ∀ j, IsNilpotent (a j)) :
    HasSubst (fun j : Fin n => (X j + C (a j) : MvPowerSeries (Fin n) R)) :=
  hasSubst_of_constantCoeff_nilpotent (by simpa using ha)

private noncomputable def shift (a : Fin n → R) (ha : ∀ j, IsNilpotent (a j)) :
    MvPowerSeries (Fin n) R →ₐ[R] MvPowerSeries (Fin n) R :=
  substAlgHom (shift_substitutable a ha)

private theorem shift_equation (a : Fin n → R) (ha : ∀ j, IsNilpotent (a j)) (j : Fin n) :
    shift a ha (X j - C (a j)) = X j := by
  rw [shift, map_sub, substAlgHom_X]
  change X j + C (a j) - substAlgHom (shift_substitutable a ha) (algebraMap R _ (a j)) = X j
  rw [AlgHom.commutes]
  exact add_sub_cancel_right _ _

private theorem shift_left_inverse (a : Fin n → R) (ha : ∀ j, IsNilpotent (a j))
    (f : MvPowerSeries (Fin n) R) :
    shift (fun j => -a j) (fun j => (ha j).neg) (shift a ha f) = f := by
  let hb := shift_substitutable (fun j => -a j) (fun j => (ha j).neg)
  simp only [shift, coe_substAlgHom]
  rw [subst_comp_subst_apply (shift_substitutable a ha) hb]
  have he : (fun j => subst (fun k : Fin n => X k + C (-a k)) (X j + C (a j))) =
      (X : Fin n → MvPowerSeries (Fin n) R) := by
    funext j
    rw [subst_add hb, subst_X hb, subst_C, map_neg]
    abel
  rw [he, subst_self, id_eq]

private theorem mem_sectionIdeal (a : Fin n → R) (ha : ∀ j, IsNilpotent (a j))
    (f : MvPowerSeries (Fin n) R) :
    f ∈ sectionIdeal a ha ↔ constantCoeff (shift a ha f) = 0 :=
  RingHom.mem_ker

private theorem coeff_shift_mul_X {σ : Type*} (j : σ) (m : σ →₀ ℕ)
    (f : MvPowerSeries σ R) : coeff (Finsupp.single j 1 + m) (X j * f) = coeff m f := by
  rw [X_def, coeff_add_monomial_mul, one_mul]

private theorem one_dimensional (a : Fin 1 → R) (ha : ∀ j, IsNilpotent (a j)) :
    sectionIdeal a ha = Ideal.span {sectionEquation a} ∧
    Function.Injective (fun f => sectionEquation a * f) := by
  have hinv : Function.LeftInverse (shift (fun j => -a j) (fun j => (ha j).neg))
      (shift a ha) := shift_left_inverse a ha
  have hinj := hinv.injective
  have hX : shift a ha (sectionEquation a) = X 0 := shift_equation a ha 0
  constructor
  · ext f
    rw [mem_sectionIdeal, Ideal.mem_span_singleton]
    constructor
    · intro hf
      have hdvd : (X 0 : MvPowerSeries (Fin 1) R) ∣ shift a ha f := by
        rw [X_dvd_iff]
        intro m hm
        have hz : m = 0 := by
          apply Finsupp.ext
          intro j
          have hj : j = 0 := Subsingleton.elim _ _
          simpa only [hj, Finsupp.zero_apply] using hm
        simpa only [hz, coeff_zero_eq_constantCoeff_apply] using hf
      obtain ⟨g, hg⟩ := hdvd
      let g' := shift (fun j => -a j) (fun j => (ha j).neg) g
      have hg' : shift a ha g' = g := by
        simpa only [g', neg_neg] using
          (shift_left_inverse (fun j => -a j) (fun j => (ha j).neg) g)
      refine ⟨g', hinj ?_⟩
      rw [map_mul, hX, hg', hg]
    · rintro ⟨g, rfl⟩
      rw [map_mul, hX, map_mul, constantCoeff_X, zero_mul]
  · intro f g h
    have he : X 0 * shift a ha f = X 0 * shift a ha g := by
      simpa only [map_mul, hX] using congrArg (shift a ha) h
    apply hinj
    ext m
    have hc := congrArg (coeff (Finsupp.single (0 : Fin 1) 1 + m)) he
    change coeff (Finsupp.single (0 : Fin 1) 1 + m) (X 0 * shift a ha f) =
      coeff (Finsupp.single (0 : Fin 1) 1 + m) (X 0 * shift a ha g) at hc
    rwa [coeff_shift_mul_X, coeff_shift_mul_X] at hc

private theorem coeff_linear_mul {σ : Type*} (i : σ) (f g : MvPowerSeries σ R) :
    coeff (Finsupp.single i 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single i 1) g +
        coeff (Finsupp.single i 1) f * constantCoeff g := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ, coeff_zero_eq_constantCoeff_apply]

private theorem higher_dimensional [Nontrivial R] (hn : 2 ≤ n)
    (a : Fin n → R) (ha : ∀ j, IsNilpotent (a j)) :
    ¬ ∃ f, sectionIdeal a ha = Ideal.span {f} := by
  rintro ⟨f, hf⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    simp [i, j] at hv
  have hconst : constantCoeff (shift a ha f) = 0 := by
    apply (mem_sectionIdeal a ha f).mp
    rw [hf]
    exact Ideal.mem_span_singleton_self f
  have hdiv (k : Fin n) : shift a ha f ∣ X k := by
    have hk : X k - C (a k) ∈ sectionIdeal a ha := by
      rw [mem_sectionIdeal, shift_equation, constantCoeff_X]
    rw [hf, Ideal.mem_span_singleton] at hk
    obtain ⟨g, hg⟩ := hk
    refine ⟨shift a ha g, ?_⟩
    simpa only [shift_equation, map_mul] using congrArg (shift a ha) hg
  obtain ⟨g, hg⟩ := hdiv i
  have hproduct : coeff (Finsupp.single i 1) (shift a ha f) * constantCoeff g = 1 := by
    have h := congrArg (coeff (Finsupp.single i 1)) hg
    simpa only [coeff_index_single_self_X, coeff_linear_mul, hconst, zero_mul, zero_add]
      using h.symm
  have hunit : IsUnit g :=
    isUnit_iff_constantCoeff.mpr (IsUnit.of_mul_eq_one _ (by rwa [mul_comm]))
  obtain ⟨u, hu⟩ := hunit
  have hfdvd : (X i : MvPowerSeries (Fin n) R) ∣ shift a ha f := by
    refine ⟨↑u⁻¹, ?_⟩
    rw [hg, ← hu, mul_assoc, Units.mul_inv, mul_one]
  have hbad := (X_dvd_iff.mp (hfdvd.trans (hdiv j))) (Finsupp.single j 1)
    (by simp [Ne.symm hij])
  exact one_ne_zero (by simpa only [coeff_index_single_self_X] using hbad)

end OMA.P_mo_303082

theorem OMA.solution : type_of% @OMA.S_mo_303082.main := by
  intro R _
  refine ⟨OMA.P_mo_303082.one_dimensional, ?_, ?_⟩
  · intro ι s a ha
    constructor
    · simp_rw [(OMA.P_mo_303082.one_dimensional (a _) (ha _)).1]
      exact Ideal.prod_span_singleton s _
    · classical
      induction s using Finset.induction_on with
      | empty =>
        intro f g h
        simpa only [Finset.prod_empty, one_mul] using h
      | insert i s hi ih =>
        rw [Finset.prod_insert hi]
        intro f g h
        apply ih
        apply (OMA.P_mo_303082.one_dimensional (a i) (ha i)).2
        simpa only [mul_assoc] using h
  · intro _ n hn a ha
    exact OMA.P_mo_303082.higher_dimensional hn a ha
