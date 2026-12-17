import OMAStatements.S_mo_303277

open OMA.S_mo_303277

namespace OMA.P_mo_303277

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors TensorProduct Pointwise

lemma part1 {X : Scheme} {R : CommRingCat} (f : X ⟶ Spec R) [IsProper f]
    (hy : ∀ y : Spec R, topologicalKrullDim (f.fiber y) ≤ 0) :
    ∃ (A : CommRingCat) (g : R ⟶ A) (e : X ≅ Spec A),
      g.hom.Finite ∧ f = e.hom ≫ Spec.map g := by
  have hlqf : LocallyQuasiFinite f := by
    refine LocallyQuasiFinite.of_finite_preimage_singleton f fun y => ?_
    have : LocallyOfFiniteType (f.fiberToSpecResidueField y) :=
      inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd f ((Spec R).fromSpecResidueField y)))
    have : IsLocallyNoetherian (f.fiber y) :=
      LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField y)
    have : IsLocallyArtinian (f.fiber y) :=
      IsLocallyArtinian.of_topologicalKrullDim_le_zero (hy y)
    have : CompactSpace (f.fiber y) := inferInstance
    have : IsArtinianScheme (f.fiber y) := ⟨⟩
    have : Finite (f.fiber y) := IsArtinianScheme.finite
    exact Set.finite_coe_iff.mp ((f.fiberHomeo y).finite_iff.mp inferInstance)
  have hfin : IsFinite f := IsFinite.of_isProper_of_locallyQuasiFinite f
  have : IsAffine X := isAffine_of_isAffineHom f
  obtain ⟨g, hg⟩ := Spec.map_surjective (X.isoSpec.inv ≫ f)
  refine ⟨Γ(X, ⊤), g, X.isoSpec, ?_, ?_⟩
  · rw [← IsFinite.SpecMap_iff, hg]
    infer_instance
  · rw [hg, Iso.hom_inv_id_assoc]

lemma span_range_eq_top_of_integral (R A K L : Type) [CommRing R] [IsDomain R] [CommRing A]
    [IsDomain A] [Algebra R A] [Module.Finite R A] [Field K] [Algebra R K]
    [IsFractionRing R K] [Field L] [Algebra A L] [IsFractionRing A L] [Algebra K L]
    [Algebra R L] [IsScalarTower R K L] [IsScalarTower R A L] :
    Submodule.span K (Set.range (algebraMap A L)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  have hs' : algebraMap A L (s : A) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff (algebraMap A L) (IsFractionRing.injective A L)]
    exact mem_nonZeroDivisors_iff_ne_zero.mp hs
  have hint_s : IsIntegral K (algebraMap A L (s : A)) := by
    have hs_int : IsIntegral R (s : A) := Algebra.IsIntegral.isIntegral (s : A)
    have : IsIntegral R (algebraMap A L (s : A)) := by
      rw [← IsScalarTower.toAlgHom_apply R A L]
      exact hs_int.map (IsScalarTower.toAlgHom R A L)
    exact this.tower_top
  let p := minpoly K (algebraMap A L (s : A))
  have hp0 : p.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint_s hs'
  have hpa : Polynomial.aeval (algebraMap A L (s : A)) p = 0 := minpoly.aeval K _
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i • (algebraMap A L (s : A)) ^ i = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Algebra.smul_def] using hpa
  rw [Finset.sum_range_succ'] at hsum
  simp only [pow_zero, smul_eq_mul, mul_one, pow_succ'] at hsum
  have hinv_eq : (algebraMap A L (s : A))⁻¹ =
      (- (p.coeff 0)⁻¹) • ∑ i ∈ Finset.range p.natDegree,
        p.coeff (i + 1) • (algebraMap A L (s : A)) ^ i := by
    have hmul : algebraMap A L (s : A) * ((- (p.coeff 0)⁻¹) •
        ∑ i ∈ Finset.range p.natDegree, p.coeff (i + 1) • (algebraMap A L (s : A)) ^ i) = 1 := by
      rw [mul_smul_comm, Finset.mul_sum]
      have h1 : ∑ i ∈ Finset.range p.natDegree,
          algebraMap A L (s : A) * (p.coeff (i + 1) • (algebraMap A L (s : A)) ^ i) =
          ∑ i ∈ Finset.range p.natDegree,
            p.coeff (i + 1) • (algebraMap A L (s : A) * (algebraMap A L (s : A)) ^ i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.mul_smul_comm]
      rw [h1]
      have h2 : ∑ i ∈ Finset.range p.natDegree,
          p.coeff (i + 1) • (algebraMap A L (s : A) * (algebraMap A L (s : A)) ^ i) =
          - (p.coeff 0 • (1 : L)) := eq_neg_of_add_eq_zero_left hsum
      rw [h2, smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ hp0, neg_smul, one_smul, neg_neg]
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  rw [div_eq_mul_inv, hinv_eq, mul_smul_comm, Finset.mul_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
  rw [Algebra.mul_smul_comm]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨a * (s : A) ^ i, ?_⟩
  simp

lemma part2 (R A K L : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] [CommRing A] [IsDomain A] [Algebra R A]
    [FaithfulSMul R A] [Module.Finite R A] [Field K] [Algebra R K]
    [IsFractionRing R K] [Field L] [Algebra A L] [IsFractionRing A L]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R A L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Nonempty (codifferent R A K L ≃ₗ[A] dualModule R A (ModuleCat.of R R)) ∧
      ∃ I : FractionalIdeal A⁰ L, (I : Submodule A L) = codifferent R A K L ∧ I ≠ 0 := by
  have hinjRK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hinjAL : Function.Injective (algebraMap A L) := IsFractionRing.injective A L
  have hspan : Submodule.span K (Set.range (algebraMap A L)) = ⊤ :=
    span_range_eq_top_of_integral R A K L
  have hnondeg : (Algebra.traceForm K L).Nondegenerate := traceForm_nondegenerate K L
  refine ⟨?_, ?_⟩
  · have toFun_mem : ∀ x ∈ codifferent R A K L, ∀ a : A,
        ∃ r : R, algebraMap R K r = Algebra.trace K L (x * algebraMap A L a) := by
      intro x hx a
      have ha : algebraMap A L a ∈ (1 : Submodule A L) := by
        rw [Submodule.one_eq_range]
        exact ⟨a, rfl⟩
      have htr := hx (algebraMap A L a) ha
      rwa [Algebra.traceForm_apply, Submodule.mem_one] at htr
    let toDualFun (x : codifferent R A K L) :
        ((ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A)) →ₗ[R]
          ModuleCat.of R R :=
      { toFun := fun a => Classical.choose (toFun_mem x.1 x.2 a)
        map_add' := fun a b => hinjRK <| by
          let a' : A := a
          let b' : A := b
          have h1 := Classical.choose_spec (toFun_mem x.1 x.2 (a + b))
          have h2 := Classical.choose_spec (toFun_mem x.1 x.2 a)
          have h3 := Classical.choose_spec (toFun_mem x.1 x.2 b)
          rw [RingHom.map_add]
          refine h1.trans ?_
          rw [h2, h3]
          change Algebra.trace K L (x.1 * algebraMap A L (a' + b')) =
            Algebra.trace K L (x.1 * algebraMap A L a') +
            Algebra.trace K L (x.1 * algebraMap A L b')
          rw [RingHom.map_add, mul_add, map_add]
        map_smul' := fun r a => hinjRK <| by
          let a' : A := a
          have h1 := Classical.choose_spec (toFun_mem x.1 x.2 (r • a))
          have h2 := Classical.choose_spec (toFun_mem x.1 x.2 a)
          rw [RingHom.id_apply, smul_eq_mul, RingHom.map_mul]
          refine h1.trans ?_
          rw [h2]
          have hsmul : algebraMap A L (r • a) = algebraMap R K r • algebraMap A L a' := by
            rw [ModuleCat.restrictScalars.smul_def]
            change algebraMap A L (algebraMap R A r * a') = algebraMap R K r • algebraMap A L a'
            rw [RingHom.map_mul, ← IsScalarTower.algebraMap_apply R A L,
              IsScalarTower.algebraMap_apply R K L, Algebra.smul_def]
          rw [hsmul, Algebra.mul_smul_comm, LinearMap.map_smul, smul_eq_mul] }
    let toDual : codifferent R A K L →ₗ[A]
        ((ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A) →ₗ[R]
          ModuleCat.of R R) :=
      { toFun := toDualFun
        map_add' := fun x y => LinearMap.ext fun a => hinjRK <| by
          have h1 := Classical.choose_spec (toFun_mem (x + y).1 (x + y).2 a)
          have h2 := Classical.choose_spec (toFun_mem x.1 x.2 a)
          have h3 := Classical.choose_spec (toFun_mem y.1 y.2 a)
          change algebraMap R K (Classical.choose (toFun_mem (x + y).1 (x + y).2 a)) =
            algebraMap R K (Classical.choose (toFun_mem x.1 x.2 a) +
              Classical.choose (toFun_mem y.1 y.2 a))
          rw [map_add, h1, h2, h3]
          simp [add_mul]
        map_smul' := fun c x => LinearMap.ext fun a => hinjRK <| by
          let a' : A := a
          have h1 := Classical.choose_spec (toFun_mem (c • x).1 (c • x).2 a')
          have h2 := Classical.choose_spec (toFun_mem x.1 x.2 (a' * c))
          change algebraMap R K (Classical.choose (toFun_mem (c • x).1 (c • x).2 a')) =
            algebraMap R K (Classical.choose (toFun_mem x.1 x.2 (a' * c)))
          rw [h1, h2]
          simp only [Submodule.coe_smul_of_tower, Algebra.smul_def, RingHom.map_mul]
          ring_nf }
    have hbij : Function.Bijective toDual := by
      constructor
      · intro x y hxy
        ext1
        rw [← sub_eq_zero]
        apply hnondeg.1
        intro z
        have hz : z ∈ Submodule.span K (Set.range (algebraMap A L)) := hspan ▸ Submodule.mem_top
        induction hz using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨a, rfl⟩ := hw
          let a_res : ((ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A)) := a
          have hxa := congr_arg (fun f => f a_res) hxy
          have h1 := Classical.choose_spec (toFun_mem x.1 x.2 a)
          have h2 := Classical.choose_spec (toFun_mem y.1 y.2 a)
          have h12 : algebraMap R K (toDualFun x a_res) = algebraMap R K (toDualFun y a_res) :=
            congr_arg (algebraMap R K) hxa
          dsimp only [toDualFun, LinearMap.coe_mk, AddHom.coe_mk] at h12
          rw [h1, h2] at h12
          rw [Algebra.traceForm_apply, sub_mul, map_sub, sub_eq_zero]
          exact h12
        | zero => simp
        | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
        | smul k u _ hu => rw [map_smul, hu, smul_zero]
      · intro φ
        let φA : A →ₗ[R] R :=
          { toFun := fun a => φ a
            map_add' := fun a b => φ.map_add a b
            map_smul' := fun r a => by
              let a_res : ((ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A)) := a
              have h1 : φ (r • a) = φ (r • a_res) := by
                refine congr_arg (fun (x : A) => φ x) ?_
                rw [ModuleCat.restrictScalars.smul_def]
                change r • a = algebraMap R A r * a
                rw [Algebra.smul_def]
              change φ (r • a) = r * φ a
              rw [h1, φ.map_smul]
              rfl }
        have hwell : ∀ (s : A →₀ K), (∑ a ∈ s.support, s a • algebraMap A L a) = 0 →
            (∑ a ∈ s.support, s a * algebraMap R K (φA a)) = 0 := by
          intro s hs
          classical
          have hsurj_frac : ∀ x : K, ∃ (r : R) (d : R⁰), IsLocalization.mk' K r d = x :=
            fun x => let ⟨⟨r, d⟩, h⟩ := IsLocalization.mk'_surjective R⁰ x; ⟨r, d, h⟩
          choose num den hden using fun a : A => hsurj_frac (s a)
          let D : R⁰ := ∏ a ∈ s.support, den a
          have hDK : algebraMap R K (D : R) ≠ 0 := by
            rw [ne_eq, map_eq_zero_iff _ hinjRK]
            exact mem_nonZeroDivisors_iff_ne_zero.mp D.2
          suffices algebraMap R K (D : R) * ∑ a ∈ s.support, s a * algebraMap R K (φA a) = 0 by
            exact (mul_eq_zero.mp this).resolve_left hDK
          rw [Finset.mul_sum]
          have hDa : ∀ a ∈ s.support, ∃ r : R,
              algebraMap R K (D : R) * s a = algebraMap R K r := by
            intro a ha
            obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun b => (den b : R)) ha
            refine ⟨num a * q, ?_⟩
            have hD_eq : (D : R) = (den a : R) * q := by simpa [D] using hq
            rw [← hden a, hD_eq, RingHom.map_mul, mul_right_comm,
              IsLocalization.mk'_spec' K (num a) (den a), ← RingHom.map_mul]
          let rfun : A → R := fun a =>
            if ha : a ∈ s.support then Classical.choose (hDa a ha) else 0
          have hrfun : ∀ a ∈ s.support,
              algebraMap R K (D : R) * s a = algebraMap R K (rfun a) := by
            intro a ha
            dsimp only [rfun]
            rw [dif_pos ha]
            exact Classical.choose_spec (hDa a ha)
          have hA : algebraMap A L (∑ a ∈ s.support, rfun a • a) = 0 := by
            rw [map_sum]
            have : ∑ a ∈ s.support, algebraMap A L (rfun a • a) =
                algebraMap R K (D : R) • ∑ a ∈ s.support, s a • algebraMap A L a := by
              rw [Finset.smul_sum, Finset.sum_congr rfl fun a ha => ?_]
              rw [smul_smul, hrfun a ha, Algebra.smul_def, map_mul,
                ← IsScalarTower.algebraMap_apply R A L,
                IsScalarTower.algebraMap_apply R K L, Algebra.smul_def]
            rw [this, hs, smul_zero]
          have hA0 : ∑ a ∈ s.support, rfun a • a = 0 := hinjAL (hA.trans (map_zero _).symm)
          have hφ0 : φA (∑ a ∈ s.support, rfun a • a) = 0 := by rw [hA0, map_zero]
          rw [map_sum] at hφ0
          have hK0 : algebraMap R K (∑ a ∈ s.support, φA (rfun a • a)) = 0 := by
            rw [hφ0, map_zero]
          rw [map_sum] at hK0
          rw [← hK0]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [φA.map_smul, smul_eq_mul, map_mul, ← hrfun a ha, mul_assoc]
        let ψ_aux : (A →₀ K) →ₗ[K] K :=
          Finsupp.linearCombination K (fun a : A => algebraMap R K (φA a))
        have hker : LinearMap.ker (Finsupp.linearCombination K (algebraMap A L)) ≤
            LinearMap.ker ψ_aux := by
          intro s hs
          classical
          rw [LinearMap.mem_ker, Finsupp.linearCombination_apply] at hs ⊢
          change ∑ a ∈ s.support, s a • algebraMap R K (φA a) = 0
          simpa [smul_eq_mul] using hwell s (by simpa [Finsupp.sum] using hs)
        have hsurj : Function.Surjective (Finsupp.linearCombination K (algebraMap A L)) := by
          rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, hspan]
        let ψ : L →ₗ[K] K :=
          (Submodule.liftQ _ ψ_aux hker).comp
            (LinearMap.quotKerEquivOfSurjective _ hsurj).symm.toLinearMap
        have hψ : ∀ a : A, ψ (algebraMap A L a) = algebraMap R K (φA a) := by
          intro a
          have hquot : (LinearMap.quotKerEquivOfSurjective _ hsurj)
              (Submodule.Quotient.mk (Finsupp.single a 1)) = algebraMap A L a := by
            simp [LinearMap.quotKerEquivOfSurjective]
          have hquot2 : (LinearMap.quotKerEquivOfSurjective _ hsurj).symm (algebraMap A L a) =
              Submodule.Quotient.mk (Finsupp.single a 1) := by
            rw [← hquot, LinearEquiv.symm_apply_apply]
          simp only [ψ, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
            hquot2, Submodule.liftQ_apply, ψ_aux, Finsupp.linearCombination_single, one_smul]
        let x := ((Algebra.traceForm K L).toDual hnondeg).symm ψ
        have hx : (Algebra.traceForm K L).toDual hnondeg x = ψ :=
          ((Algebra.traceForm K L).toDual hnondeg).apply_symm_apply ψ
        have hxmem : x ∈ codifferent R A K L := by
          intro y hy
          rw [Submodule.one_eq_range] at hy
          obtain ⟨a, rfl⟩ := hy
          rw [Algebra.traceForm_apply, Algebra.linearMap_apply]
          have hxy : Algebra.traceForm K L x (algebraMap A L a) = ψ (algebraMap A L a) := by
            rw [← LinearMap.BilinForm.toDual_def hnondeg, hx]
          rw [Algebra.traceForm_apply] at hxy
          rw [hxy, hψ a, Submodule.mem_one]
          exact ⟨φA a, rfl⟩
        refine ⟨⟨x, hxmem⟩, LinearMap.ext fun a => hinjRK ?_⟩
        let a' : A := a
        have h1 := Classical.choose_spec (toFun_mem x hxmem a')
        have hxy : Algebra.trace K L (x * algebraMap A L a') = ψ (algebraMap A L a') := by
          rw [← Algebra.traceForm_apply, ← LinearMap.BilinForm.toDual_def hnondeg, hx]
        change algebraMap R K (Classical.choose (toFun_mem x hxmem a')) = algebraMap R K (φA a')
        rw [h1, hxy, hψ a']
    exact ⟨(LinearEquiv.ofBijective toDual hbij).trans
      (ModuleCat.CoextendScalars.equiv (algebraMap R A) (ModuleCat.of R R)).symm⟩
  · have h_ex : ∃ (n : ℕ) (b : Module.Basis (Fin n) K L),
        ∀ i, b i ∈ Set.range (algebraMap A L) := by
      let b0 := Module.Basis.ofSpan (le_of_eq hspan.symm)
      letI : Fintype _ := b0.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 K L)
      refine ⟨Fintype.card _, b0.reindex (Fintype.equivFin _), fun i => ?_⟩
      rw [Module.Basis.reindex_apply]
      exact Module.Basis.extendLe_subset _ _ _ ⟨_, rfl⟩
    obtain ⟨n, b, hb_mem⟩ := h_ex
    choose a ha using hb_mem
    have hb_int : ∀ i, IsIntegral R (b i) := by
      intro i
      rw [← ha i, ← IsScalarTower.toAlgHom_apply R A L]
      exact (Algebra.IsIntegral.isIntegral (a i)).map (IsScalarTower.toAlgHom R A L)
    have hdiscr_int : IsIntegral R (Algebra.discr K b) := Algebra.discr_isIntegral K hb_int
    obtain ⟨d0, hd0⟩ := IsIntegrallyClosed.isIntegral_iff.mp hdiscr_int
    have hd0_ne : d0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hd0
      exact Algebra.discr_not_zero_of_basis K b hd0.symm
    let d : A := algebraMap R A d0
    have hd_mem : d ∈ A⁰ :=
      mem_nonZeroDivisors_iff_ne_zero.mpr (by
        intro h
        exact hd0_ne (FaithfulSMul.algebraMap_injective R A (h.trans (map_zero _).symm)))
    have hbound : ∀ x ∈ codifferent R A K L, ∃ y : A, algebraMap A L y = d • x := by
      intro x hx
      have hinv : IsUnit (Algebra.traceMatrix K b).det := by
        simpa [← Algebra.discr_def] using Algebra.discr_isUnit_of_basis K b
      have hinj_mv : Function.Injective (Algebra.traceMatrix K b).mulVec := by
        rwa [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
      have H := Matrix.mulVec_cramer (Algebra.traceMatrix K b) fun i =>
        Algebra.trace K L (x * b i)
      rw [← Algebra.traceMatrix_of_basis_mulVec, ← Matrix.mulVec_smul, hinj_mv.eq_iff,
        Algebra.traceMatrix_of_basis_mulVec] at H
      have hcr : ∀ i, ∃ c : R,
          algebraMap R K c = ((Algebra.traceMatrix K b).cramer
            fun j => Algebra.trace K L (x * b j)) i := by
        intro i
        have hdet : _root_.IsIntegral R (((Algebra.traceMatrix K b).cramer
            fun j => Algebra.trace K L (x * b j)) i) := by
          rw [Matrix.cramer_apply]
          apply IsIntegral.det
          intro j k
          rw [Matrix.updateCol_apply]
          split
          · have hbj : b j ∈ (1 : Submodule A L) := by
              rw [Submodule.one_eq_range]
              exact ⟨a j, ha j⟩
            obtain ⟨r, hr⟩ := hx (b j) hbj
            rw [Algebra.traceForm_apply] at hr
            rw [← hr, LinearMap.toSpanSingleton_apply, Algebra.smul_def, mul_one]
            exact isIntegral_algebraMap
          · exact Algebra.isIntegral_trace ((hb_int j).mul (hb_int k))
        exact IsIntegrallyClosed.isIntegral_iff.mp hdet
      choose c hc using hcr
      refine ⟨∑ i, c i • a i, ?_⟩
      have hd_eq : algebraMap A L d = algebraMap K L (Algebra.discr K b) := by
        simp [d, ← IsScalarTower.algebraMap_apply R A L, IsScalarTower.algebraMap_apply R K L, hd0]
      rw [Algebra.smul_def, hd_eq, ← Algebra.smul_def]
      conv_rhs => rw [← b.equivFun.symm_apply_apply x, b.equivFun_symm_apply]
      rw [Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def (c i), map_mul, ← IsScalarTower.algebraMap_apply R A L,
        IsScalarTower.algebraMap_apply R K L, hc i, congr_fun H i, Pi.smul_apply, smul_eq_mul,
        ← Algebra.discr_def, ha i, map_mul, Algebra.smul_def, Algebra.smul_def, mul_assoc]
    let I : FractionalIdeal A⁰ L := ⟨codifferent R A K L, d, hd_mem, fun x hx => by
      obtain ⟨y, hy⟩ := hbound x hx
      refine ⟨y, ?_⟩
      simpa [Algebra.smul_def] using hy⟩
    refine ⟨I, rfl, ?_⟩
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := A)
    have hne : Nonempty (Fin n) := by
      by_contra h
      haveI : IsEmpty (Fin n) := not_nonempty_iff.mp h
      have h10 : (1 : L) = 0 := by
        rw [← b.sum_equivFun (1 : L)]
        exact Finset.sum_eq_zero fun i _ => IsEmpty.elim ‹_› i
      exact one_ne_zero h10
    obtain ⟨i0⟩ := hne
    let b' := (Algebra.traceForm K L).dualBasis hnondeg b
    have hb'_ne : b' i0 ≠ 0 := b'.ne_zero i0
    have hden : ∀ g ∈ s, ∃ d_g : R⁰, ∃ r_g : R,
        (d_g : R) • Algebra.trace K L (b' i0 * algebraMap A L g) = algebraMap R K r_g := by
      intro g _
      obtain ⟨⟨r_g, d_g⟩, hd_g⟩ := IsLocalization.mk'_surjective R⁰
        (Algebra.trace K L (b' i0 * algebraMap A L g))
      refine ⟨d_g, r_g, ?_⟩
      rw [← hd_g, Algebra.smul_def, IsLocalization.mk'_spec']
    choose dfun rfun hrfun using fun g (hg : g ∈ s) => hden g hg
    let D0 : R⁰ := ∏ g : {g // g ∈ s}, dfun g.1 g.2
    have hD0_ne : (D0 : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp D0.2
    have hx_mem : (D0 : R) • b' i0 ∈ codifferent R A K L := by
      intro y hy
      rw [Submodule.one_eq_range] at hy
      obtain ⟨a0, rfl⟩ := hy
      have ha0 : a0 ∈ Submodule.span R (s : Set A) := hs ▸ Submodule.mem_top
      rw [Algebra.traceForm_apply]
      induction ha0 using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun z : {z // z ∈ s} => (dfun z.1 z.2 : R))
          (Finset.mem_univ ⟨g, hg⟩)
        rw [Algebra.linearMap_apply, Submodule.mem_one]
        refine ⟨q * rfun g hg, ?_⟩
        have hD0_eq : (D0 : R) = (dfun g hg : R) * q := by simpa [D0] using hq
        rw [smul_mul_assoc, LinearMap.map_smul_of_tower, hD0_eq, mul_comm (dfun g hg : R) q,
          mul_smul, hrfun g hg, Algebra.smul_def, RingHom.map_mul]
      | zero => simp
      | add u v _ _ hu hv =>
        rw [map_add, mul_add, map_add]
        exact Submodule.add_mem _ hu hv
      | smul r u _ hu =>
        rw [Algebra.linearMap_apply] at hu ⊢
        rw [Algebra.smul_def (R := R) (A := A), RingHom.map_mul,
          ← IsScalarTower.algebraMap_apply R A L, IsScalarTower.algebraMap_apply R K L,
          ← Algebra.smul_def, mul_smul_comm, LinearMap.map_smul, smul_eq_mul,
          ← Algebra.smul_def (R := R)]
        exact Submodule.smul_mem _ r hu
    have hx_ne : (D0 : R) • b' i0 ≠ 0 := by
      intro h
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R K L, mul_eq_zero] at h
      rcases h with h1 | h2
      · rw [map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K L),
          map_eq_zero_iff _ hinjRK] at h1
        exact hD0_ne h1
      · exact hb'_ne h2
    intro hI0
    have : (D0 : R) • b' i0 ∈ (I : Submodule A L) := hx_mem
    rw [hI0, FractionalIdeal.coe_zero, Submodule.mem_bot] at this
    exact hx_ne this

lemma part3 (R A : Type) [CommRing R] [CommRing A] [Algebra R A] :
    Nonempty (dualModule ℤ A (ModuleCat.of ℤ ℤ) ≅
      dualModule R A (dualModule ℤ R (ModuleCat.of ℤ ℤ))) := by
  let e1 := ModuleCat.CoextendScalars.equiv (algebraMap ℤ A) (ModuleCat.of ℤ ℤ)
  let e2 := ModuleCat.CoextendScalars.equiv (algebraMap ℤ R) (ModuleCat.of ℤ ℤ)
  let e3 := ModuleCat.CoextendScalars.equiv (algebraMap R A) (dualModule ℤ R (ModuleCat.of ℤ ℤ))
  let toFun_inner (f : dualModule ℤ A (ModuleCat.of ℤ ℤ)) (a : A) :
      dualModule ℤ R (ModuleCat.of ℤ ℤ) :=
    e2.symm
      { toFun := fun r => f (algebraMap R A (r : R) * a)
        map_add' := fun r s => by
          let r' : R := r
          let s' : R := s
          have h : algebraMap R A (r' + s') * a = algebraMap R A r' * a + algebraMap R A s' * a := by
            rw [map_add, add_mul]
          change f (algebraMap R A (r' + s') * a) = f (algebraMap R A r' * a) + f (algebraMap R A s' * a)
          rw [h]
          exact (e1 f).map_add _ _
        map_smul' := fun n r => by
          let r' : R := r
          let x_res : ((ModuleCat.restrictScalars (algebraMap ℤ A)).obj (ModuleCat.of A A)) :=
            algebraMap R A r' * a
          have h2 := (e1 f).map_smul n x_res
          simp only [RingHom.id_apply] at h2 ⊢
          rw [← h2]
          refine congr_arg (fun (x : A) => f x) ?_
          rw [ModuleCat.restrictScalars.smul_def, ModuleCat.restrictScalars.smul_def]
          change algebraMap R A (((n : ℤ) : R) • r') * a = ((n : ℤ) : A) • (algebraMap R A r' * a)
          simp only [smul_eq_mul, map_mul, map_intCast, mul_assoc] }
  let toFun_map (f : dualModule ℤ A (ModuleCat.of ℤ ℤ)) :
      dualModule R A (dualModule ℤ R (ModuleCat.of ℤ ℤ)) :=
    e3.symm
      { toFun := fun a => toFun_inner f a
        map_add' := fun a b => ModuleCat.CoextendScalars.ext <| LinearMap.ext fun r => by
          let r' : R := r
          let a' : A := a
          let b' : A := b
          change (e2 (toFun_inner f (a' + b'))) r' =
            (e2 (toFun_inner f a' + toFun_inner f b')) r'
          simp only [toFun_inner, e2.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk]
          change f (algebraMap R A r' * (a' + b')) =
            f (algebraMap R A r' * a') + f (algebraMap R A r' * b')
          rw [mul_add]
          exact (e1 f).map_add _ _
        map_smul' := fun s a => ModuleCat.CoextendScalars.ext <| LinearMap.ext fun r => by
          let r' : R := r
          let a' : A := a
          let s' : R := s
          change (e2 (toFun_inner f (s' • a))) r' = (e2 (s' • toFun_inner f a)) r'
          rw [ModuleCat.restrictScalars.smul_def]
          change (e2 (toFun_inner f (algebraMap R A s' * a'))) r' =
            (s' • toFun_inner f a) r'
          rw [ModuleCat.CoextendScalars.smul_apply]
          dsimp only [toFun_inner]
          rw [e2.apply_symm_apply]
          change f (algebraMap R A r' * (algebraMap R A s' * a')) =
            f (algebraMap R A (r' * s') * a')
          rw [map_mul, mul_assoc] }
  let invFun_map (g : dualModule R A (dualModule ℤ R (ModuleCat.of ℤ ℤ))) :
      dualModule ℤ A (ModuleCat.of ℤ ℤ) :=
    e1.symm
      { toFun := fun a => (g a) (1 : R)
        map_add' := fun a b => by
          let a' : A := a
          let b' : A := b
          let a_res : ((ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A)) := a'
          let b_res : ((ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A)) := b'
          have h := (e3 g).map_add a_res b_res
          change ((e3 g) (a_res + b_res)) (1 : R) = ((e3 g) a_res + (e3 g) b_res) (1 : R)
          rw [h]
        map_smul' := fun n a => by
          let a' : A := a
          let a_res : ((ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A)) := a
          trans ((e3 g) ((n : R) • a_res)) (1 : R)
          · refine congr_arg (fun (x : A) => (g x) (1 : R)) ?_
            rw [ModuleCat.restrictScalars.smul_def, ModuleCat.restrictScalars.smul_def]
            change ((n : ℤ) : A) • a' = algebraMap R A (n : R) • a'
            simp
          · rw [(e3 g).map_smul]
            have h1 : (((n : R) • (e3 g) a_res)) (1 : R) = (g a') (n : R) := by
              rw [ModuleCat.CoextendScalars.smul_apply, one_mul]
            rw [h1]
            let one_res : ((ModuleCat.restrictScalars (algebraMap ℤ R)).obj (ModuleCat.of R R)) :=
              (1 : R)
            have hrm := (e2 ((e3 g) a_res)).map_smul n one_res
            change (e2 ((e3 g) a_res)) (n : R) = n • (e2 ((e3 g) a_res)) one_res
            rw [← hrm]
            refine congr_arg (fun (x : R) => (g a') x) ?_
            rw [ModuleCat.restrictScalars.smul_def]
            change (n : R) = ((n : ℤ) : R) • (1 : R)
            simp }
  let lin : dualModule ℤ A (ModuleCat.of ℤ ℤ) ≃ₗ[A]
      dualModule R A (dualModule ℤ R (ModuleCat.of ℤ ℤ)) :=
    { toFun := toFun_map
      invFun := invFun_map
      map_add' := fun f1 f2 => ModuleCat.CoextendScalars.ext <| LinearMap.ext fun a =>
        ModuleCat.CoextendScalars.ext <| LinearMap.ext fun r => by
          let a' : A := a
          let r' : R := r
          change (e2 (toFun_inner (f1 + f2) a')) r' =
            (e2 (toFun_inner f1 a' + toFun_inner f2 a')) r'
          simp only [toFun_inner, e2.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk]
          rfl
      map_smul' := fun c f => ModuleCat.CoextendScalars.ext <| LinearMap.ext fun a =>
        ModuleCat.CoextendScalars.ext <| LinearMap.ext fun r => by
          let a' : A := a
          let r' : R := r
          change (e2 (toFun_inner (c • f) a')) r' =
            (e2 ((c • toFun_map f) a')) r'
          simp only [ModuleCat.CoextendScalars.smul_apply, toFun_inner, e2.apply_symm_apply,
            toFun_map, LinearMap.coe_mk, AddHom.coe_mk]
          change f (algebraMap R A r' * a' * c) = f (algebraMap R A r' * (a' * c))
          rw [mul_assoc]
      left_inv := fun f => ModuleCat.CoextendScalars.ext <| LinearMap.ext fun a => by
        let a' : A := a
        change (e1 (invFun_map (toFun_map f))) a' = (e1 f) a'
        dsimp only [invFun_map, toFun_map]
        rw [e1.apply_symm_apply]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        change (e2 ((e3 (e3.symm _)) a')) (1 : R) = (e1 f) a'
        rw [e3.apply_symm_apply]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, toFun_inner]
        rw [e2.apply_symm_apply]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        change f (algebraMap R A (1 : R) * a') = f a'
        rw [map_one, one_mul]
      right_inv := fun g => ModuleCat.CoextendScalars.ext <| LinearMap.ext fun a =>
        ModuleCat.CoextendScalars.ext <| LinearMap.ext fun r => by
          let a' : A := a
          let r' : R := r
          let x_res : ((ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A)) :=
            algebraMap R A r' * a'
          have h1 : x_res = r' • a := by
            rw [ModuleCat.restrictScalars.smul_def]
            rfl
          have hstep : (e3 g) x_res = r' • (e3 g) a := by
            rw [h1, (e3 g).map_smul]
          change (e2 (toFun_inner (invFun_map g) a')) r' = (e2 (g a')) r'
          dsimp only [toFun_inner]
          rw [e2.apply_symm_apply]
          change (e1 (invFun_map g)) x_res = (g a') r'
          dsimp only [invFun_map]
          rw [e1.apply_symm_apply]
          change (e2 ((e3 g) x_res)) (1 : R) = (g a') r'
          rw [hstep]
          change (r' • g a) (1 : R) = (g a') r'
          rw [ModuleCat.CoextendScalars.smul_apply, one_mul] }
  exact ⟨lin.toModuleIso⟩

lemma extendBase_mul (R A K L : Type) [CommRing R] [CommRing A] [Algebra R A]
    [Field K] [Algebra R K] [Field L] [Algebra A L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R A L] (I J : Submodule R K) :
    extendBase R A K L I * extendBase R A K L J = extendBase R A K L (I * J) := by
  unfold extendBase
  rw [Submodule.span_mul_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    change algebraMap K L x * algebraMap K L y ∈ _
    rw [← map_mul]
    exact Submodule.subset_span ⟨x * y, Submodule.mul_mem_mul hx hy, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    rw [Submodule.mul_def] at hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hw
      rw [map_mul]
      exact Submodule.subset_span ⟨algebraMap K L x, ⟨x, hx, rfl⟩,
        algebraMap K L y, ⟨y, hy, rfl⟩, rfl⟩
    | zero => simp
    | add u v _ _ hu hv =>
      rw [map_add]
      exact Submodule.add_mem _ hu hv
    | smul r u _ hu =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R K L,
        IsScalarTower.algebraMap_apply R A L, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hu

lemma extendBase_one (R A K L : Type) [CommRing R] [CommRing A] [Algebra R A]
    [Field K] [Algebra R K] [Field L] [Algebra A L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R A L] :
    extendBase R A K L (1 : Submodule R K) = 1 := by
  unfold extendBase
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [Submodule.one_eq_range] at hx ⊢
    obtain ⟨r, rfl⟩ := hx
    refine ⟨algebraMap R A r, ?_⟩
    rw [Algebra.linearMap_apply, Algebra.linearMap_apply,
      ← IsScalarTower.algebraMap_apply R A L, IsScalarTower.algebraMap_apply R K L]
  · rw [Submodule.one_le]
    exact Submodule.subset_span ⟨1, Submodule.one_le.mp le_rfl, map_one _⟩

lemma tensor_submodule_equiv_mul (A L : Type) [CommRing A] [Field L] [Algebra A L]
    [IsFractionRing A L] (E F N : Submodule A L) (hEF : E * F = 1) :
    Nonempty ((N ⊗[A] F) ≃ₗ[A] ↥(N * F)) := by
  have h1 : (1 : L) ∈ E * F := hEF ▸ Submodule.one_le.mp le_rfl
  let P (z : L) := ∃ (m : ℕ) (e : Fin m → E) (f : Fin m → F), z = ∑ i, (e i).1 * (f i).1
  have hP : ∀ z ∈ E * F, P z := by
    intro z hz
    rw [Submodule.mul_def] at hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨e, he, f, hf, rfl⟩ := hw
      exact ⟨1, fun _ => ⟨e, he⟩, fun _ => ⟨f, hf⟩, by simp⟩
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨m1, e1, f1, rfl⟩ := hu
      obtain ⟨m2, e2, f2, rfl⟩ := hv
      refine ⟨m1 + m2, Fin.append e1 e2, Fin.append f1 f2, ?_⟩
      simp [Fin.sum_univ_add]
    | smul a u _ hu =>
      obtain ⟨m, e, f, rfl⟩ := hu
      refine ⟨m, fun i => a • e i, f, ?_⟩
      simp [Finset.smul_sum]
  obtain ⟨m, e, f, heq⟩ := hP 1 h1
  let μ : (N ⊗[A] F) →ₗ[A] ↥(N * F) :=
    TensorProduct.lift
      { toFun := fun n =>
          { toFun := fun y => ⟨n.1 * y.1, Submodule.mul_mem_mul n.2 y.2⟩
            map_add' := fun y1 y2 => Subtype.ext (mul_add n.1 y1.1 y2.1)
            map_smul' := fun a y => Subtype.ext (mul_smul_comm a n.1 y.1) }
        map_add' := fun n1 n2 => LinearMap.ext fun y => Subtype.ext (add_mul n1.1 n2.1 y.1)
        map_smul' := fun a n => LinearMap.ext fun y => Subtype.ext (smul_mul_assoc a n.1 y.1) }
  have hmemN : ∀ (x : ↥(N * F)) (i : Fin m), x.1 * (e i).1 ∈ N := by
    intro x i
    have hmul : x.1 * (e i).1 ∈ (N * F) * E := Submodule.mul_mem_mul x.2 (e i).2
    rw [mul_assoc, mul_comm F E, hEF, mul_one] at hmul
    exact hmul
  let ν : ↥(N * F) →ₗ[A] (N ⊗[A] F) :=
    { toFun := fun x => ∑ i : Fin m, (⟨x.1 * (e i).1, hmemN x i⟩ : N) ⊗ₜ[A] f i
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← TensorProduct.add_tmul]
        congr 1
        exact Subtype.ext (add_mul x.1 y.1 (e i).1)
      map_smul' := fun a x => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.smul_tmul']
        congr 1
        exact Subtype.ext (smul_mul_assoc a x.1 (e i).1) }
  refine ⟨LinearEquiv.ofLinearMap μ ν ?_ ?_⟩
  · ext x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, μ, ν, map_sum,
      TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum]
    change ∑ i : Fin m, x.1 * (e i).1 * (f i).1 = x.1
    simp_rw [mul_assoc, ← Finset.mul_sum, ← heq, mul_one]
  · refine TensorProduct.ext' fun n y => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, μ, ν,
      TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
    have hfe : ∀ i : Fin m, ∃ a_i : A, algebraMap A L a_i = y.1 * (e i).1 := by
      intro i
      have hmem1 : y.1 * (e i).1 ∈ (1 : Submodule A L) := by
        rw [← hEF, mul_comm]
        exact Submodule.mul_mem_mul y.2 (e i).2
      rwa [Submodule.one_eq_range] at hmem1
    choose a ha using hfe
    have hterm : ∀ i : Fin m,
        (⟨n.1 * y.1 * (e i).1, hmemN ⟨n.1 * y.1, Submodule.mul_mem_mul n.2 y.2⟩ i⟩ : N) ⊗ₜ[A] f i =
          n ⊗ₜ[A] (a i • f i) := by
      intro i
      rw [← TensorProduct.smul_tmul]
      congr 1
      apply Subtype.ext
      change n.1 * y.1 * (e i).1 = a i • n.1
      rw [mul_assoc, ← ha i, Algebra.smul_def, mul_comm]
    simp_rw [hterm, ← TensorProduct.tmul_sum]
    congr 1
    apply Subtype.ext
    rw [Submodule.coe_sum]
    have hsum : ∑ i : Fin m, (a i • f i).1 = ∑ i : Fin m, y.1 * (e i).1 * (f i).1 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change a i • (f i).1 = y.1 * (e i).1 * (f i).1
      rw [Algebra.smul_def, ha i]
    rw [hsum]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← heq, mul_one]

lemma tensor_base_equiv_extend (R A K L : Type) [CommRing R] [IsDomain R] [CommRing A]
    [Algebra R A] [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra A L]
    [IsFractionRing A L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R A L]
    (J D : Submodule R K) (hJD : J * D = 1) :
    Nonempty ((A ⊗[R] J) ≃ₗ[A] ↥(extendBase R A K L J)) := by
  have h1 : (1 : K) ∈ J * D := hJD ▸ Submodule.one_le.mp le_rfl
  let P (z : K) := ∃ (m : ℕ) (j : Fin m → J) (d : Fin m → D), z = ∑ i, (j i).1 * (d i).1
  have hP : ∀ z ∈ J * D, P z := by
    intro z hz
    rw [Submodule.mul_def] at hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, hj, d, hd, rfl⟩ := hw
      exact ⟨1, fun _ => ⟨j, hj⟩, fun _ => ⟨d, hd⟩, by simp⟩
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨m1, j1, d1, rfl⟩ := hu
      obtain ⟨m2, j2, d2, rfl⟩ := hv
      refine ⟨m1 + m2, Fin.append j1 j2, Fin.append d1 d2, ?_⟩
      simp [Fin.sum_univ_add]
    | smul r u _ hu =>
      obtain ⟨m, j, d, rfl⟩ := hu
      refine ⟨m, fun i => r • j i, d, ?_⟩
      simp [Finset.smul_sum]
  obtain ⟨m, j, d, heq⟩ := hP 1 h1
  have hinjAL : Function.Injective (algebraMap A L) := IsFractionRing.injective A L
  have hinjRK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let μ : (A ⊗[R] J) →ₗ[A] ↥(extendBase R A K L J) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun a =>
          { toFun := fun y => ⟨a • algebraMap K L y.1,
              Submodule.smul_mem _ a (Submodule.subset_span ⟨y.1, y.2, rfl⟩)⟩
            map_add' := fun y1 y2 => Subtype.ext (by simp [map_add, smul_add])
            map_smul' := fun r y => Subtype.ext (by
              simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Algebra.smul_def, map_mul,
                ← IsScalarTower.algebraMap_apply R K L]
              ring) }
        map_add' := fun a1 a2 => LinearMap.ext fun y => Subtype.ext (add_smul a1 a2 _)
        map_smul' := fun a1 a2 => LinearMap.ext fun y => Subtype.ext (mul_smul a1 a2 _) }
  have hF : extendBase R A K L J * extendBase R A K L D = 1 := by
    rw [extendBase_mul, hJD, extendBase_one]
  have hmem1 : ∀ (e : ↥(extendBase R A K L J)) (i : Fin m),
      ∃ a_i : A, algebraMap A L a_i = e.1 * algebraMap K L (d i).1 := by
    intro e i
    have hmem : e.1 * algebraMap K L (d i).1 ∈ (1 : Submodule A L) := by
      rw [← hF]
      exact Submodule.mul_mem_mul e.2 (Submodule.subset_span ⟨(d i).1, (d i).2, rfl⟩)
    rwa [Submodule.one_eq_range] at hmem
  let acoeff (e : ↥(extendBase R A K L J)) (i : Fin m) : A := Classical.choose (hmem1 e i)
  have hacoeff (e : ↥(extendBase R A K L J)) (i : Fin m) :
      algebraMap A L (acoeff e i) = e.1 * algebraMap K L (d i).1 :=
    Classical.choose_spec (hmem1 e i)
  let ν : ↥(extendBase R A K L J) →ₗ[A] (A ⊗[R] J) :=
    { toFun := fun e => ∑ i : Fin m, acoeff e i ⊗ₜ[R] j i
      map_add' := fun e1 e2 => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← TensorProduct.add_tmul]
        congr 1
        apply hinjAL
        rw [map_add, hacoeff, hacoeff, hacoeff]
        exact add_mul e1.1 e2.1 _
      map_smul' := fun c e => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.smul_tmul']
        congr 1
        apply hinjAL
        rw [RingHom.id_apply, smul_eq_mul, map_mul, hacoeff, hacoeff,
          SetLike.val_smul, Algebra.smul_def, mul_assoc] }
  refine ⟨LinearEquiv.ofLinearMap μ ν ?_ ?_⟩
  · ext e
    simp only [LinearMap.comp_apply, LinearMap.id_apply, μ, ν, map_sum,
      TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.coe_sum]
    change ∑ i : Fin m, acoeff e i • algebraMap K L (j i).1 = e.1
    have hterm : ∀ i : Fin m, acoeff e i • algebraMap K L (j i).1 =
        e.1 * algebraMap K L ((j i).1 * (d i).1) := by
      intro i
      rw [Algebra.smul_def, hacoeff, map_mul]
      ring
    simp_rw [hterm, ← Finset.mul_sum, ← map_sum, ← heq, map_one, mul_one]
  · refine TensorProduct.AlgebraTensorModule.ext fun a y => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, μ, ν,
      TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk]
    have hyd : ∀ i : Fin m, ∃ r_i : R, algebraMap R K r_i = y.1 * (d i).1 := by
      intro i
      have hmem : y.1 * (d i).1 ∈ (1 : Submodule R K) := hJD ▸ Submodule.mul_mem_mul y.2 (d i).2
      rwa [Submodule.one_eq_range] at hmem
    choose r hr using hyd
    have hterm : ∀ i : Fin m,
        acoeff ⟨a • algebraMap K L y.1,
          Submodule.smul_mem _ a (Submodule.subset_span ⟨y.1, y.2, rfl⟩)⟩ i ⊗ₜ[R] j i =
          a ⊗ₜ[R] (r i • j i) := by
      intro i
      rw [← TensorProduct.smul_tmul]
      congr 1
      apply hinjAL
      rw [hacoeff, Algebra.smul_def (r i) a, map_mul, ← IsScalarTower.algebraMap_apply R A L,
        IsScalarTower.algebraMap_apply R K L, hr i]
      change a • algebraMap K L y.1 * algebraMap K L (d i).1 =
        algebraMap K L (y.1 * (d i).1) * algebraMap A L a
      rw [Algebra.smul_def, map_mul]
      ring
    simp_rw [hterm, ← TensorProduct.tmul_sum]
    congr 1
    apply Subtype.ext
    rw [Submodule.coe_sum]
    have hK : ∑ i : Fin m, algebraMap R K (r i) * (j i).1 = y.1 := by
      simp_rw [hr, mul_assoc, mul_comm (d _).1 (j _).1]
      have hK2 : ∑ i : Fin m, y.1 * ((j i).1 * (d i).1) = y.1 * ∑ i : Fin m, (j i).1 * (d i).1 :=
        (Finset.mul_sum _ _ _).symm
      rw [hK2, ← heq, mul_one]
    simpa [Submodule.coe_smul_of_tower, Algebra.smul_def] using hK

lemma part4 (R A K L : Type) [CommRing R] [CommRing A] [IsDedekindDomain R] [Algebra R A]
    [Field K] [Algebra R K] [Algebra ℚ K] [IsFractionRing R K]
    [Field L] [Algebra A L] [Algebra K L] [Algebra R L] [Algebra ℚ L]
    [IsScalarTower ℤ ℚ K] [IsScalarTower ℤ ℚ L] [IsScalarTower ℚ K L]
    [IsScalarTower R K L] [IsScalarTower R A L] [IsScalarTower ℤ R K] [IsScalarTower ℤ A L]
    [FiniteDimensional ℚ K] [FiniteDimensional K L] [IsIntegralClosure R ℤ K]
    [Module.IsTorsionFree ℤ R] :
    let D := (↑(differentIdeal ℤ R) : FractionalIdeal R⁰ K)
    let J := (↑D⁻¹ : Submodule R K)
    let E := extendBase R A K L J
    codifferent ℤ A ℚ L = codifferent R A K L * E ∧
    (IsFractionRing A L →
      E * extendBase R A K L (D : Submodule R K) = 1 ∧
      Nonempty ((A ⊗[R] J) ≃ₗ[A] E) ∧
      (Nonempty (codifferent ℤ A ℚ L ≃ₗ[A] (A ⊗[R] J)) ↔
        Nonempty (codifferent R A K L ≃ₗ[A] A))) := by
  intro D J E
  have : CharZero K := charZero_of_inj_zero fun n hn => by
    have hq : algebraMap ℚ K (n : ℚ) = 0 := by simpa using hn
    exact Nat.cast_eq_zero.mp ((RingHom.injective (algebraMap ℚ K)).eq_iff.mp
      (hq.trans (map_zero _).symm))
  have : FiniteDimensional ℚ L := Module.Finite.trans K L
  have : Algebra.IsSeparable ℚ K := inferInstance
  have : Algebra.IsSeparable K L := inferInstance
  have : Algebra.IsSeparable ℚ L := inferInstance
  have : Module.Finite ℤ R := IsIntegralClosure.finite ℤ ℚ K R
  have hD_ne : differentIdeal ℤ R ≠ ⊥ := differentIdeal_ne_bot
  have hD0 : D ≠ 0 := by simpa [D] using hD_ne
  have hD_eq : D = (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal R⁰ K))⁻¹ :=
    coeIdeal_differentIdeal ℤ ℚ K R
  have hJ_eq : J = Submodule.traceDual ℤ ℚ (1 : Submodule R K) := by
    simp [J, hD_eq, FractionalIdeal.coe_dual_one]
  have hJD : J * (D : Submodule R K) = 1 := by
    rw [← FractionalIdeal.coe_mul, inv_mul_cancel₀ hD0, FractionalIdeal.coe_one]
  have hDJ : (D : Submodule R K) * J = 1 := by
    rw [mul_comm, hJD]
  have hprod : codifferent ℤ A ℚ L = codifferent R A K L * E := by
    apply le_antisymm
    · intro x hx
      have h1 : (1 : K) ∈ (D : Submodule R K) * J := hDJ ▸ Submodule.one_le.mp le_rfl
      rw [Submodule.mul_def] at h1
      have hdecomp : ∀ z ∈ (D : Submodule R K) * J,
          z • x ∈ codifferent R A K L * E := by
        intro z hz
        rw [Submodule.mul_def] at hz
        induction hz using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨d, hd, j, hj, rfl⟩ := hw
          have hmul : (d * j) • x = (algebraMap K L d * x) * algebraMap K L j := by
            rw [Algebra.smul_def, map_mul]
            ring
          rw [hmul]
          refine Submodule.mul_mem_mul ?_ (Submodule.subset_span ⟨j, hj, rfl⟩)
          intro y hy
          rw [Submodule.one_eq_range] at hy
          obtain ⟨a, rfl⟩ := hy
          rw [Algebra.traceForm_apply]
          have htrJ : Algebra.trace K L (x * algebraMap A L a) ∈ J := by
            rw [hJ_eq]
            intro r hr
            rw [Submodule.one_eq_range] at hr
            obtain ⟨r0, rfl⟩ := hr
            rw [Algebra.traceForm_apply, Algebra.linearMap_apply]
            have heq1 : Algebra.trace K L (x * algebraMap A L a) * algebraMap R K r0 =
                Algebra.trace K L (x * algebraMap A L (r0 • a)) := by
              rw [mul_comm, ← Algebra.smul_def (R := R), ← LinearMap.map_smul_of_tower]
              congr 1
              simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R A L]
              ring
            rw [heq1, Algebra.trace_trace (R := ℚ) (S := K) (T := L)]
            exact hx (algebraMap A L (r0 • a))
              (by rw [Submodule.one_eq_range]; exact ⟨r0 • a, rfl⟩)
          have htr1 : d * Algebra.trace K L (x * algebraMap A L a) ∈ (1 : Submodule R K) :=
            hDJ ▸ Submodule.mul_mem_mul hd htrJ
          have heq_tr : Algebra.trace K L (algebraMap K L d * x * algebraMap A L a) =
              d * Algebra.trace K L (x * algebraMap A L a) := by
            rw [mul_assoc, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
          rw [Algebra.linearMap_apply, heq_tr]
          exact htr1
        | zero => simp
        | add u v _ _ hu hv =>
          rw [add_smul]
          exact Submodule.add_mem _ hu hv
        | smul a u _ hu =>
          have hsm : (a • u) • x = algebraMap R A a • (u • x) := by
            simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R A L,
              IsScalarTower.algebraMap_apply R K L]
            ring
          rw [hsm]
          exact Submodule.smul_mem _ _ hu
      have hx1 : (1 : K) • x ∈ codifferent R A K L * E := hdecomp 1 (hDJ ▸ Submodule.one_le.mp le_rfl)
      simpa using hx1
    · rw [Submodule.mul_le]
      intro x hx y hy
      induction hy using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, hj, rfl⟩ := hw
        intro z hz
        rw [Submodule.one_eq_range] at hz
        obtain ⟨a, rfl⟩ := hz
        rw [Algebra.traceForm_apply, ← Algebra.trace_trace (R := ℚ) (S := K) (T := L),
          Algebra.linearMap_apply]
        have hcomm : x * algebraMap K L j * algebraMap A L a =
            j • (x * algebraMap A L a) := by
          rw [Algebra.smul_def]
          ring
        rw [hcomm, LinearMap.map_smul, smul_eq_mul]
        have hxtr := hx (algebraMap A L a) (by rw [Submodule.one_eq_range]; exact ⟨a, rfl⟩)
        rw [Algebra.traceForm_apply] at hxtr
        rw [hJ_eq] at hj
        have hres := hj (Algebra.trace K L (x * algebraMap A L a)) hxtr
        rwa [Algebra.traceForm_apply] at hres
      | zero => simp
      | add u v _ _ hu hv =>
        rw [mul_add]
        exact Submodule.add_mem _ hu hv
      | smul c u _ hu =>
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ c hu
  refine ⟨hprod, fun hfrac => ?_⟩
  have hEF : E * extendBase R A K L (D : Submodule R K) = 1 := by
    simp only [E]
    rw [extendBase_mul, hJD, extendBase_one]
  have ⟨eJE⟩ := tensor_base_equiv_extend R A K L J (D : Submodule R K) hJD
  refine ⟨hEF, ⟨eJE⟩, ?_⟩
  constructor
  · rintro ⟨e_abs⟩
    let F := extendBase R A K L (D : Submodule R K)
    have hE_abs : Nonempty (↥(codifferent R A K L * E) ≃ₗ[A] E) :=
      ⟨(LinearEquiv.ofEq _ _ hprod.symm).trans (e_abs.trans eJE)⟩
    obtain ⟨e_mid⟩ := hE_abs
    obtain ⟨eNF⟩ := tensor_submodule_equiv_mul A L E F (codifferent R A K L * E) hEF
    obtain ⟨eEF⟩ := tensor_submodule_equiv_mul A L E F E hEF
    have hNFE : (codifferent R A K L * E) * F = codifferent R A K L := by
      rw [mul_assoc, hEF, mul_one]
    have e_lhs : codifferent R A K L ≃ₗ[A] (↥(codifferent R A K L * E) ⊗[A] F) :=
      (LinearEquiv.ofEq _ _ hNFE.symm).trans eNF.symm
    have e_ten : (↥(codifferent R A K L * E) ⊗[A] F) ≃ₗ[A] (E ⊗[A] F) :=
      TensorProduct.AlgebraTensorModule.congr e_mid (LinearEquiv.refl A F)
    have e_one : ↥(1 : Submodule A L) ≃ₗ[A] A :=
      ((LinearEquiv.ofInjective (Algebra.linearMap A L) (IsFractionRing.injective A L)).trans
        (LinearEquiv.ofEq _ _ (Submodule.one_eq_range (R := A) (A := L)).symm)).symm
    have e_rhs : (E ⊗[A] F) ≃ₗ[A] A :=
      eEF.trans ((LinearEquiv.ofEq _ _ hEF).trans e_one)
    exact ⟨e_lhs.trans (e_ten.trans e_rhs)⟩
  · rintro ⟨e_rel⟩
    let m : L := (e_rel.symm 1).1
    have hm_ne : m ≠ 0 := by
      intro h
      have h0 : e_rel.symm 1 = 0 := Subtype.ext h
      have h10 : (1 : A) = 0 := e_rel.symm.injective (h0.trans (map_zero _).symm)
      have h10L : (1 : L) = 0 := by simpa using congr_arg (algebraMap A L) h10
      exact one_ne_zero h10L
    have hcod_span : codifferent R A K L = Submodule.span A {m} := by
      apply le_antisymm
      · intro x hx
        have hx' := e_rel.symm_apply_apply ⟨x, hx⟩
        have hx1 : (⟨x, hx⟩ : codifferent R A K L) = e_rel ⟨x, hx⟩ • e_rel.symm 1 := by
          conv_lhs => rw [← hx', ← mul_one (e_rel ⟨x, hx⟩), ← smul_eq_mul, map_smul]
        rw [Submodule.mem_span_singleton]
        refine ⟨e_rel ⟨x, hx⟩, ?_⟩
        exact congr_arg Subtype.val hx1.symm
      · rw [Submodule.span_singleton_le_iff_mem]
        exact (e_rel.symm 1).2
    have hmul_span : ∀ z, z ∈ codifferent R A K L * E ↔ ∃ y ∈ E, m * y = z := by
      intro z
      rw [hcod_span, Submodule.mem_span_singleton_mul]
    have hmul_bij : Function.Bijective
        ((LinearMap.mulLeft A m).restrict (p := E) (q := codifferent R A K L * E) fun y hy =>
          (hmul_span _).mpr ⟨y, hy, rfl⟩) := by
      constructor
      · intro y1 y2 hy
        apply Subtype.ext
        have h1 : m * y1.1 = m * y2.1 := congr_arg Subtype.val hy
        exact mul_left_cancel₀ hm_ne h1
      · rintro ⟨z, hz⟩
        obtain ⟨y, hy, rfl⟩ := (hmul_span z).mp hz
        exact ⟨⟨y, hy⟩, rfl⟩
    let e_mE : E ≃ₗ[A] ↥(codifferent R A K L * E) :=
      LinearEquiv.ofBijective _ hmul_bij
    exact ⟨(LinearEquiv.ofEq _ _ hprod).trans (e_mE.symm.trans eJE.symm)⟩

end OMA.P_mo_303277

theorem OMA.solution : type_of% @OMA.S_mo_303277.main :=
  ⟨fun f _ hy => OMA.P_mo_303277.part1 f hy,
   fun R A K L => OMA.P_mo_303277.part2 R A K L,
   fun R A => OMA.P_mo_303277.part3 R A,
   fun R A K L => OMA.P_mo_303277.part4 R A K L⟩
