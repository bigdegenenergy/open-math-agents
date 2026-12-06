import OMAStatements.S_mo_102928

open OMA.S_mo_102928

namespace OMA.P_mo_102928

lemma eval_bij (J : Type) [Finite J] :
    Function.Bijective (Pi.evalAlgHom ℂ (fun _ : J => ℂ)) := by
  classical
  letI := Fintype.ofFinite J
  constructor
  · intro i j h
    by_contra hn
    have h' := congrArg (fun f : (J → ℂ) →ₐ[ℂ] ℂ => f (Pi.single i 1)) h
    change Pi.single (M := fun _ : J => ℂ) i 1 i = Pi.single (M := fun _ : J => ℂ) i 1 j at h'
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hn)] at h'
    exact one_ne_zero h'
  · intro f
    have hex : ∃ i : J, f (Pi.single i 1) ≠ 0 := by
      by_contra! h
      have he := pi_eq_sum_univ' (1 : J → ℂ)
      have he' := congrArg f he
      simp [map_sum, map_smul, h] at he'
    obtain ⟨i, hi⟩ := hex
    use i
    ext x
    have hmul : x * Pi.single i 1 = algebraMap ℂ (J → ℂ) (x i) * Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [Pi.single_eq_of_ne hj]
    have h' := congrArg f hmul
    simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply] at h'
    exact mul_right_cancel₀ hi h'.symm

end OMA.P_mo_102928

open OMA.P_mo_102928

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_102928.main := by
  classical
  intro M _ _ r hr
  letI := Fintype.ofFinite M
  constructor
  · letI : IsArtinianRing (MonoidAlgebra ℂ M) := IsArtinianRing.of_finite ℂ _
    obtain ⟨n, d, hd, h⟩ :=
      IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (SemisimpleQuotient M)
    exact ⟨n, d, fun i => (hd i).out, h⟩
  · intro I _ d hd e b hb
    let k (i : I) : Fin (d i) := ⟨0, Nat.pos_of_ne_zero (hd i)⟩
    let s : (I → ℂ) →ₐ[ℂ] Blocks d :=
      AlgHom.pi fun i => (Matrix.scalarAlgHom (Fin (d i)) ℂ).comp
        (Pi.evalAlgHom ℂ (fun _ : I => ℂ) i)
    have hs (x : I → ℂ) (i : I) : s x i = Matrix.scalar _ (x i) := rfl
    let t : (I → ℂ) →ₐ[ℂ] Center M :=
      (e.symm.toAlgHom.comp s).codRestrict (Center M) (by
        intro x
        apply Subalgebra.mem_center_iff.mpr
        intro y
        apply e.injective
        ext i
        change (e (y * e.symm (s x)) i) _ _ = (e (e.symm (s x) * y) i) _ _
        simp only [map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply, hs]
        rw [(Matrix.scalar_commute (x i) (fun a => mul_comm _ a) (e y i)).eq])
    have ht (x : I → ℂ) (i : I) :
        e (t x : SemisimpleQuotient M) i = Matrix.scalar _ (x i) := by
      change e (e.symm (s x)) i = _
      rw [e.apply_symm_apply, hs]
    have hbij : Function.Bijective t := by
      constructor
      · intro x y h
        funext i
        have hh := congrArg (fun z : Center M => e (z : SemisimpleQuotient M) i (k i) (k i)) h
        simpa [ht, Matrix.scalar_apply] using hh
      · intro z
        have hcent (i : I) : e (z : SemisimpleQuotient M) i ∈
            Set.center (Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
          rw [Semigroup.mem_center_iff]
          intro A
          let y : Blocks d := Pi.single i A
          have h := Subalgebra.mem_center_iff.mp z.property (e.symm y)
          have h' := congrArg (fun v : SemisimpleQuotient M => e v i) h
          simpa [y] using h'
        have hscalar (i : I) : ∃ a : ℂ, Matrix.scalar _ a = e (z : SemisimpleQuotient M) i := by
          simpa only [Matrix.center_eq_range, Set.mem_range] using hcent i
        choose x hx using hscalar
        refine ⟨x, Subtype.ext (e.injective (funext fun i => ?_))⟩
        exact (ht x i).trans (hx i)
    let c : Center M ≃ₐ[ℂ] (I → ℂ) := (AlgEquiv.ofBijective t hbij).symm
    have hc (z : Center M) (i : I) :
        e (z : SemisimpleQuotient M) i = Matrix.scalar _ (c z i) := by
      have hcz : t (c z) = z := (AlgEquiv.ofBijective t hbij).apply_symm_apply z
      rw [← ht, hcz]
    have hdn (i : I) : (d i : ℂ) ≠ 0 := by exact_mod_cast hd i
    let D : (I → ℂ) ≃ₗ[ℂ] (I → ℂ) :=
      LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℂ ℂ (d i : ℂ) (hdn i)
    let p : Center M ≃ₗ[ℂ] Module.Dual ℂ (Quotient r → ℂ) :=
      c.toLinearEquiv.trans (D.trans b.dualBasis.equivFun.symm)
    have hp (z : Center M) (i : I) :
        p z (b i) = (d i : ℂ) * c z i := by
      rw [← b.dualBasis_equivFun]
      change b.dualBasis.equivFun (b.dualBasis.equivFun.symm (D (c z))) i = _
      rw [LinearEquiv.apply_symm_apply]
      rfl
    have htrace (z : Center M) (i : I) :
        p z (b i) = Matrix.trace (e (z : SemisimpleQuotient M) i) := by
      rw [hp, hc, Matrix.scalar_apply, Matrix.trace_diagonal]
      simp
    have he := eval_bij (Quotient r)
    refine ⟨c, p, hc, htrace, ?_, ?_, ?_, he, ?_, ?_⟩
    · intro z i
      rw [map_smul, hp, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hdn i), one_mul]
    · intro z a ha
      apply b.ext
      intro i
      rw [htrace, ← ha]
      let f : MonoidAlgebra ℂ M →ₗ[ℂ] ℂ :=
        (Matrix.traceLinearMap (Fin (d i)) ℂ ℂ).comp ((Pi.evalAlgHom ℂ (fun j => Matrix (Fin (d j)) (Fin (d j)) ℂ) i).toLinearMap.comp
          (e.toLinearMap.comp (Ideal.Quotient.mkₐ ℂ (Ring.jacobson (MonoidAlgebra ℂ M))).toLinearMap))
      change f a = _
      have hf (m : M) (u : ℂ) : f (MonoidAlgebra.single m u) = u * blockCharacter e i m := by
        have hsm : u • MonoidAlgebra.single m (1 : ℂ) = MonoidAlgebra.single m u := by simp
        rw [← hsm, map_smul]
        rfl
      conv_lhs => rw [← MonoidAlgebra.sum_coeff_single a]
      simp only [Finsupp.sum, map_sum, hf, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, AlgHom.toLinearMap_apply, Pi.evalAlgHom_apply, hb]
    · constructor
      · intro i j h
        apply (eval_bij I).injective
        ext x
        have h' := congrArg (fun f : Center M →ₐ[ℂ] ℂ => f (c.symm x)) h
        simpa using h'
      · intro f
        obtain ⟨i, hi⟩ := (eval_bij I).surjective (f.comp c.symm.toAlgHom)
        refine ⟨i, ?_⟩
        ext z
        have h' := congrArg (fun g : (I → ℂ) →ₐ[ℂ] ℂ => g (c z)) hi
        simpa using h'
    · intro m z
      rw [p.eq_symm_apply]
      constructor
      · intro h i
        rw [← htrace, h]
        exact hb i m
      · intro h
        apply b.ext
        intro i
        rw [htrace, h]
        exact (hb i m).symm
    · intro m n
      rw [p.symm.injective.eq_iff, ← hr]
      constructor
      · intro h
        apply Quotient.exact
        apply he.injective
        ext x
        exact LinearMap.congr_fun h x
      · intro h
        rw [Quotient.sound h]
