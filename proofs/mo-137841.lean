import OMAStatements.S_mo_137841

open OMA.S_mo_137841
open scoped TensorProduct

namespace OMA.P_mo_137841

noncomputable section

/-! Section 1: Complexification of subfields of `ℝ` -/

/-- The subfield `K(i) ⊆ ℂ` attached to a subfield `K ⊆ ℝ`. -/
def complexify (K : Subfield ℝ) : Subfield ℂ where
  carrier := {z : ℂ | z.re ∈ K ∧ z.im ∈ K}
  zero_mem' := ⟨K.zero_mem, K.zero_mem⟩
  one_mem' := ⟨K.one_mem, K.zero_mem⟩
  add_mem' := fun {a b} ha hb => ⟨K.add_mem ha.1 hb.1, K.add_mem ha.2 hb.2⟩
  neg_mem' := fun {a} ha => ⟨K.neg_mem ha.1, K.neg_mem ha.2⟩
  mul_mem' := fun {a b} ha hb =>
    ⟨K.sub_mem (K.mul_mem ha.1 hb.1) (K.mul_mem ha.2 hb.2),
     K.add_mem (K.mul_mem ha.1 hb.2) (K.mul_mem ha.2 hb.1)⟩
  inv_mem' := fun {a} ha => by
    have hns : Complex.normSq a ∈ K := by
      rw [Complex.normSq_apply]
      exact K.add_mem (K.mul_mem ha.1 ha.1) (K.mul_mem ha.2 ha.2)
    refine ⟨?_, ?_⟩
    · simp only [Complex.inv_re]
      exact K.div_mem ha.1 hns
    · simp only [Complex.inv_im]
      exact K.div_mem (K.neg_mem ha.2) hns

lemma mem_complexify {K : Subfield ℝ} {z : ℂ} :
    z ∈ complexify K ↔ z.re ∈ K ∧ z.im ∈ K := Iff.rfl

lemma complexify_mono {K₁ K₂ : Subfield ℝ} (h : K₁ ≤ K₂) :
    complexify K₁ ≤ complexify K₂ :=
  fun _ hz => ⟨h hz.1, h hz.2⟩

lemma star_mem_complexify {K : Subfield ℝ} {z : ℂ} (hz : z ∈ complexify K) :
    star z ∈ complexify K :=
  ⟨hz.1, K.neg_mem hz.2⟩

lemma ofReal_mem_complexify {K : Subfield ℝ} {x : ℝ} (hx : x ∈ K) :
    (x : ℂ) ∈ complexify K :=
  ⟨hx, K.zero_mem⟩

lemma I_mem_complexify (K : Subfield ℝ) : Complex.I ∈ complexify K :=
  ⟨K.zero_mem, K.one_mem⟩

/-- Inclusion `K →+* complexify K`. -/
def ofRealComplexify (K : Subfield ℝ) : K →+* complexify K where
  toFun x := ⟨(x.1 : ℂ), ofReal_mem_complexify x.2⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

instance instAlgebraComplexify (K : Subfield ℝ) : Algebra K (complexify K) :=
  (ofRealComplexify K).toAlgebra

lemma coe_algebraMap_complexify (K : Subfield ℝ) (x : K) :
    ((algebraMap K (complexify K) x : complexify K) : ℂ) = ((x : ℝ) : ℂ) := rfl

lemma complexify_finite (K : Subfield ℝ) : Module.Finite K (complexify K) := by
  let b : Fin 2 → complexify K := ![1, ⟨Complex.I, I_mem_complexify K⟩]
  refine Module.Finite.of_basis (Module.Basis.mk (v := b) ?_ ?_)
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : (∑ i : Fin 2, g i • b i).1.re = 0 := by rw [hg]; rfl
    have h1 : (∑ i : Fin 2, g i • b i).1.im = 0 := by rw [hg]; rfl
    simp only [Fin.sum_univ_two, b, Matrix.cons_val_zero, Matrix.cons_val_one,
      Algebra.smul_def, Subfield.coe_add, Subfield.coe_mul, OneMemClass.coe_one,
      mul_one, Complex.add_re, Complex.add_im] at h0 h1
    have hg0 : g 0 = 0 := by
      ext
      simpa [coe_algebraMap_complexify] using h0
    have hg1 : g 1 = 0 := by
      ext
      simpa [coe_algebraMap_complexify] using h1
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  · intro z _
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![⟨z.1.re, z.2.1⟩, ⟨z.1.im, z.2.2⟩], ?_⟩
    ext
    simp [Fin.sum_univ_two, b, Algebra.smul_def, coe_algebraMap_complexify]

lemma complexify_countable (K : Subfield ℝ) [Countable K] : Countable (complexify K) := by
  let f : complexify K → K × K := fun z => (⟨z.1.re, z.2.1⟩, ⟨z.1.im, z.2.2⟩)
  have hf : Function.Injective f := by
    intro a b hab
    have h1 : a.1.re = b.1.re := congrArg (fun p => p.1.1) hab
    have h2 : a.1.im = b.1.im := congrArg (fun p => p.2.1) hab
    exact Subtype.ext (Complex.ext h1 h2)
  exact hf.countable

lemma no_sqrt_two_complexify {K : Subfield ℝ} (h2 : ∀ x ∈ K, x ^ 2 ≠ 2) :
    ∀ z ∈ complexify K, z ^ 2 ≠ 2 := by
  intro z hz hsq
  have hre : z.re ^ 2 - z.im ^ 2 = 2 := by
    have := congrArg Complex.re hsq
    simpa [sq, Complex.mul_re] using this
  have him : 2 * z.re * z.im = 0 := by
    have := congrArg Complex.im hsq
    simp only [sq, Complex.mul_im] at this
    have h2i : (2 : ℂ).im = 0 := by simp
    rw [h2i] at this
    linear_combination this
  rcases mul_eq_zero.mp him with h1 | him0
  · rcases mul_eq_zero.mp h1 with h20 | hre0
    · norm_num at h20
    · rw [hre0] at hre
      have : z.im ^ 2 ≥ 0 := sq_nonneg z.im
      linarith
  · rw [him0] at hre
    have : z.re ^ 2 = 2 := by linarith
    exact h2 z.re hz.1 this

lemma not_isAlgClosed_complexify {K : Subfield ℝ} (h2 : ∀ x ∈ K, x ^ 2 ≠ 2) :
    ¬ IsAlgClosed (complexify K) := by
  intro hAC
  let p : Polynomial (complexify K) := Polynomial.X ^ 2 - Polynomial.C 2
  have hdeg : p.degree ≠ 0 := by
    have hd : p.natDegree = 2 := by
      have : p = Polynomial.X ^ 2 + Polynomial.C (-2 : complexify K) := by
        simp [p, sub_eq_add_neg]
      rw [this]
      compute_degree!
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hd; norm_num at hd), hd]
    norm_num
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg
  have hsq : r.1 ^ 2 = 2 := by
    have h0 : r ^ 2 - 2 = 0 := by
      simpa [p, Polynomial.IsRoot] using hr
    have h1 : r ^ 2 = 2 := sub_eq_zero.mp h0
    have e2 : ((2 : complexify K) : ℂ) = 2 := by
      have : (2 : complexify K) = 1 + 1 := by norm_num
      rw [this]; push_cast; norm_num
    have h3 : ((r ^ 2 : complexify K) : ℂ) = ((2 : complexify K) : ℂ) := congrArg Subtype.val h1
    rw [e2] at h3
    simpa using h3
  exact no_sqrt_two_complexify h2 r.1 r.2 hsq


lemma no_sqrt_two_bot : ∀ x ∈ (⊥ : Subfield ℝ), x ^ 2 ≠ 2 := by
  intro x hx hsq
  have hx' : x ∈ (Rat.castHom ℝ).fieldRange := (bot_le : (⊥ : Subfield ℝ) ≤ _) hx
  obtain ⟨q, rfl⟩ := RingHom.mem_fieldRange.mp hx'
  have hsq' : (q : ℝ) ^ 2 = 2 := hsq
  have hq : (q : ℝ) = Real.sqrt 2 ∨ (q : ℝ) = -Real.sqrt 2 := by
    have h1 : ((q : ℝ) - Real.sqrt 2) * ((q : ℝ) + Real.sqrt 2) = 0 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linear_combination hsq' - h2
    rcases mul_eq_zero.mp h1 with h | h
    · left; linarith
    · right; linarith
  rcases hq with h | h
  · exact irrational_sqrt_two ⟨q, h⟩
  · exact irrational_sqrt_two ⟨-q, by push_cast; linarith⟩

/-- Complex conjugation restricted to `complexify K`. -/
def conjComplexify (K : Subfield ℝ) : complexify K ≃+* complexify K where
  toFun z := ⟨star z.1, star_mem_complexify z.2⟩
  invFun z := ⟨star z.1, star_mem_complexify z.2⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_add' a b := by ext <;> simp

lemma countable_subfield_closure {F : Type*} [Field F] {s : Set F} (hs : s.Countable) :
    Countable (Subfield.closure s) := by
  haveI : Countable s := hs.to_subtype
  rw [← Cardinal.mk_le_aleph0_iff]
  exact (Subfield.cardinalMk_closure_le_max s).trans (max_le Cardinal.mk_le_aleph0 le_rfl)

lemma countable_finset {α : Type*} [Countable α] : Countable (Finset α) := inferInstance

lemma countable_mvPolynomial {ι R : Type*} [Finite ι] [CommSemiring R] [Countable R] :
    Countable (MvPolynomial ι R) := by
  haveI : Countable ι := Finite.to_countable
  have h := MvPolynomial.cardinalMk_le_max_lift (σ := ι) (R := R)
  have h2 : Cardinal.mk (MvPolynomial ι R) ≤ Cardinal.aleph0 :=
    h.trans (max_le (max_le (Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0)
      (Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0)) le_rfl)
  exact Cardinal.mk_le_aleph0_iff.mp h2

/-! Section 2: Nullstellensatz tensor product domain theorem -/

lemma exists_algHom_apply_ne_zero {k A : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    {a : A} (ha : a ≠ 0) : ∃ φ : A →ₐ[k] k, φ a ≠ 0 := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType k A›
  let P : Ideal (MvPolynomial (Fin n) k) := RingHom.ker f.toRingHom
  have hP : P.IsPrime := RingHom.ker_isPrime f.toRingHom
  obtain ⟨p, hp⟩ := hf a
  have hpP : p ∉ P := by
    intro hmem
    apply ha
    rw [← hp]
    exact hmem
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := k) P] at hpP
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hpP
  push_neg at hpP
  obtain ⟨x, hx, hxne⟩ := hpP
  let e : (MvPolynomial (Fin n) k ⧸ P) ≃ₐ[k] A := Ideal.quotientKerAlgEquivOfSurjective hf
  let g : (MvPolynomial (Fin n) k ⧸ P) →ₐ[k] k :=
    Ideal.Quotient.liftₐ P (MvPolynomial.aeval x) (fun q hq => hx q hq)
  refine ⟨g.comp e.symm.toAlgHom, ?_⟩
  have he0 : e (Ideal.Quotient.mk P p) = f p := rfl
  have he : e.symm a = Ideal.Quotient.mk P p := by
    rw [AlgEquiv.symm_apply_eq, he0, hp]
  have hg : g (Ideal.Quotient.mk P p) = MvPolynomial.aeval x p := rfl
  show g (e.symm a) ≠ 0
  rw [he, hg]
  exact hxne

lemma isDomain_tensorProduct_of_isAlgClosed {k A B : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing B] [IsDomain B] [Algebra k B] :
    IsDomain (A ⊗[k] B) := by
  classical
  let b := Module.Basis.ofVectorSpace k B
  haveI hne : Nontrivial (A ⊗[k] B) := by
    let φ0 : A →ₐ[k] k := (exists_algHom_apply_ne_zero (k := k) (a := (1 : A)) one_ne_zero).choose
    let ψ : A ⊗[k] B →ₐ[k] B :=
      Algebra.TensorProduct.lift ((Algebra.ofId k B).comp φ0) (AlgHom.id k B)
        (fun _ _ => Commute.all _ _)
    exact RingHom.domain_nontrivial ψ.toRingHom
  suffices hnz : NoZeroDivisors (A ⊗[k] B) from NoZeroDivisors.to_isDomain _
  refine ⟨fun {x y} hxy => ?_⟩
  by_contra h
  push_neg at h
  obtain ⟨hx, hy⟩ := h
  let e : A ⊗[k] B ≃ₗ[A] (Module.Basis.ofVectorSpaceIndex k B →₀ A) :=
    (Algebra.TensorProduct.basis A b).repr
  have hx0 : e x ≠ 0 := fun h0 => hx (e.injective (by rw [h0, map_zero]))
  have hy0 : e y ≠ 0 := fun h0 => hy (e.injective (by rw [h0, map_zero]))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hx0
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hy0
  have hij : e x i * e y j ≠ 0 := mul_ne_zero hi hj
  obtain ⟨φ, hφ⟩ := exists_algHom_apply_ne_zero (k := k) hij
  have hφi : φ (e x i) ≠ 0 := fun h0 => hφ (by rw [map_mul, h0, zero_mul])
  have hφj : φ (e y j) ≠ 0 := fun h0 => hφ (by rw [map_mul, h0, mul_zero])
  let ψ : A ⊗[k] B →ₐ[k] B :=
    Algebra.TensorProduct.lift ((Algebra.ofId k B).comp φ) (AlgHom.id k B)
      (fun _ _ => Commute.all _ _)
  have hcoord : ∀ (z : A ⊗[k] B) (idx : Module.Basis.ofVectorSpaceIndex k B),
      b.repr (ψ z) idx = φ (e z idx) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => intro idx; simp
    | tmul a v =>
      intro idx
      have h1 : ψ (a ⊗ₜ[k] v) = φ a • v := by
        have h0 : ψ (a ⊗ₜ[k] v) = ((Algebra.ofId k B).comp φ) a * (AlgHom.id k B) v :=
          Algebra.TensorProduct.lift_tmul _ _ _ _ _
        rw [h0, Algebra.smul_def]
        all_goals rfl
      have h2 : e (a ⊗ₜ[k] v) =
          a • Finsupp.mapRange (algebraMap k A) (map_zero _) (b.repr v) := by
        simp [e]
      rw [h1, h2, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.mapRange_apply,
        smul_eq_mul, smul_eq_mul, map_mul, AlgHom.commutes]
      all_goals rfl
    | add z₁ z₂ hz₁ hz₂ =>
      intro idx
      rw [map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hz₁ idx, hz₂ idx,
        map_add]
  have hψx : ψ x ≠ 0 := by
    intro h0
    apply hφi
    rw [← hcoord x i, h0, map_zero, Finsupp.zero_apply]
  have hψy : ψ y ≠ 0 := by
    intro h0
    apply hφj
    rw [← hcoord y j, h0, map_zero, Finsupp.zero_apply]
  have hψxy : ψ x * ψ y = 0 := by rw [← map_mul, hxy, map_zero]
  exact mul_ne_zero hψx hψy hψxy

lemma exists_ringHom_of_isAlgebraic {R F M : Type*} [Field R] [Field F] [Algebra R F]
    [Algebra.IsAlgebraic R F] [Field M] [IsAlgClosed M] (g : R →+* M) :
    ∃ f : F →+* M, ∀ c : R, f (algebraMap R F c) = g c := by
  letI : Algebra R M := g.toAlgebra
  let f : F →ₐ[R] M := IsAlgClosed.lift
  exact ⟨f.toRingHom, f.commutes⟩

/-- Extend an involution `eL : L ≃+* L` (with `eL ∘ eL = id`) to an automorphism of
`AlgebraicClosure L`. -/
lemma exists_algClosure_equiv {L : Type*} [Field L] (eL : L ≃+* L)
    (heL : ∀ c : L, eL (eL c) = c) :
    ∃ eE : AlgebraicClosure L ≃+* AlgebraicClosure L,
      ∀ c : L, eE (algebraMap L (AlgebraicClosure L) c) =
        algebraMap L (AlgebraicClosure L) (eL c) := by
  let E := AlgebraicClosure L
  obtain ⟨f, hf⟩ := exists_ringHom_of_isAlgebraic (F := E) (M := E)
    ((algebraMap L E).comp eL.toRingHom)
  let ff : E →ₐ[L] E :=
    { toRingHom := f.comp f
      commutes' := fun c => by simp [hf, heL] }
  have hff_bij : Function.Bijective ff := Algebra.IsAlgebraic.algHom_bijective ff
  have hf_surj : Function.Surjective f := fun y => by
    obtain ⟨x, hx⟩ := hff_bij.2 y
    exact ⟨f x, hx⟩
  have hf_inj : Function.Injective f := f.injective
  exact ⟨RingEquiv.ofBijective f ⟨hf_inj, hf_surj⟩, hf⟩

/-! Section 3: Algebraically independent reals over a countable subfield `K ≤ ℝ` -/

lemma countable_subalgebra_adjoin {K : Subfield ℝ} [Countable K] {ι : Type*} [Finite ι]
    (u : ι → ℝ) : Countable (Algebra.adjoin K (Set.range u)) := by
  haveI : Countable (MvPolynomial ι K) := countable_mvPolynomial
  have hsurj : Function.Surjective
      (MvPolynomial.aeval (R := K) u |>.rangeRestrict) :=
    AlgHom.rangeRestrict_surjective _
  have hrange : (MvPolynomial.aeval (R := K) u).range = Algebra.adjoin K (Set.range u) := by
    rw [MvPolynomial.aeval_range]
  rw [← hrange]
  exact hsurj.countable

lemma exists_transcendental_real {K : Subfield ℝ} (S : Subalgebra K ℝ) [Countable S] :
    ∃ a : ℝ, Transcendental S a := by
  by_contra h
  have h' : ∀ a : ℝ, IsAlgebraic S a := fun a => by
    by_contra ha
    exact h ⟨a, ha⟩
  haveI : FaithfulSMul S ℝ :=
    (faithfulSMul_iff_algebraMap_injective S ℝ).mpr (fun a b hab => Subtype.ext hab)
  haveI : Algebra.IsAlgebraic S ℝ := ⟨h'⟩
  have hc := Algebra.IsAlgebraic.cardinalMk_le_max S ℝ
  have hle : Cardinal.mk ℝ ≤ Cardinal.aleph0 := hc.trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  rw [Cardinal.mk_real] at hle
  exact absurd hle (not_le.mpr Cardinal.aleph0_lt_continuum)

lemma exists_algebraicIndependent_real (K : Subfield ℝ) [Countable K] (m : ℕ) :
    ∃ u : Fin m → ℝ, AlgebraicIndependent K u := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, algebraicIndependent_empty_type_iff.mpr (algebraMap K ℝ).injective⟩
  | succ m ih =>
    obtain ⟨u, hu⟩ := ih
    haveI : Countable (Algebra.adjoin K (Set.range u)) := countable_subalgebra_adjoin u
    obtain ⟨a, ha⟩ := exists_transcendental_real (Algebra.adjoin K (Set.range u))
    have hopt : AlgebraicIndependent K (fun o : Option (Fin m) => o.elim a u) :=
      (hu.option_iff_transcendental a).mpr ha
    let e : Fin (m + 1) ≃ Option (Fin m) := finSuccEquiv m
    have hfin := hopt.comp e e.injective
    exact ⟨_, hfin⟩

lemma algebraicIndependent_ofReal_complexify {K : Subfield ℝ} {ι : Type*}
    {u : ι → ℝ} (hu : AlgebraicIndependent K u) :
    AlgebraicIndependent (complexify K) (fun i => (u i : ℂ)) := by
  letI : Algebra K ℂ := ((algebraMap ℝ ℂ).comp K.subtype).toAlgebra
  haveI : @IsScalarTower K (complexify K) ℂ Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun x => rfl)
  haveI : Module.Finite K (complexify K) := complexify_finite K
  let f : ℝ →ₐ[K] ℂ := { Complex.ofRealHom with commutes' := fun _ => rfl }
  have h1 : AlgebraicIndependent K (f ∘ u) := hu.map' (f := f) Complex.ofReal_injective
  exact h1.extendScalars (complexify K)

lemma exists_algebraicIndependent_complex_conj (K : Subfield ℝ) [Countable K] (d : ℕ) :
    ∃ z : Fin d → ℂ, AlgebraicIndependent (complexify K) (Sum.elim z (star ∘ z)) := by
  obtain ⟨u₀, hu₀⟩ := exists_algebraicIndependent_real K (d + d)
  let e := finSumFinEquiv (m := d) (n := d)
  let u : Fin d ⊕ Fin d → ℝ := u₀ ∘ e
  have hu : AlgebraicIndependent K u := hu₀.comp e e.injective
  have huC : AlgebraicIndependent (complexify K) (fun i => (u i : ℂ)) :=
    algebraicIndependent_ofReal_complexify hu
  let z : Fin d → ℂ := fun j => (u (Sum.inl j) : ℂ) + (u (Sum.inr j) : ℂ) * Complex.I
  refine ⟨z, ?_⟩
  let I_L : complexify K := ⟨Complex.I, I_mem_complexify K⟩
  let two_L : complexify K := 2
  let Xl : Fin d → MvPolynomial (Fin d ⊕ Fin d) (complexify K) := fun j => MvPolynomial.X (Sum.inl j)
  let Xr : Fin d → MvPolynomial (Fin d ⊕ Fin d) (complexify K) := fun j => MvPolynomial.X (Sum.inr j)
  let Φ : MvPolynomial (Fin d ⊕ Fin d) (complexify K) →ₐ[complexify K]
      MvPolynomial (Fin d ⊕ Fin d) (complexify K) :=
    MvPolynomial.aeval (Sum.elim (fun j => Xl j + MvPolynomial.C I_L * Xr j)
      (fun j => Xl j - MvPolynomial.C I_L * Xr j))
  let Ψ : MvPolynomial (Fin d ⊕ Fin d) (complexify K) →ₐ[complexify K]
      MvPolynomial (Fin d ⊕ Fin d) (complexify K) :=
    MvPolynomial.aeval (Sum.elim (fun j => MvPolynomial.C (two_L⁻¹) * (Xl j + Xr j))
      (fun j => MvPolynomial.C ((two_L * I_L)⁻¹) * (Xl j - Xr j)))
  have htwo_ne : (two_L : complexify K) ≠ 0 := by
    intro h
    have h' : ((2 : complexify K) : ℂ) = 0 := congrArg Subtype.val h
    have e2 : ((2 : complexify K) : ℂ) = 2 := by
      have : (2 : complexify K) = 1 + 1 := by norm_num
      rw [this]; push_cast; norm_num
    rw [e2] at h'
    norm_num at h'
  have hI_ne : (I_L : complexify K) ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    exact Complex.I_ne_zero this
  have hIb : I_L * (two_L * I_L)⁻¹ = two_L⁻¹ := by
    rw [mul_inv, mul_comm two_L⁻¹, ← mul_assoc, mul_inv_cancel₀ hI_ne, one_mul]
  have h1 : two_L⁻¹ + I_L * (two_L * I_L)⁻¹ = 1 := by
    rw [hIb, ← two_mul]
    exact mul_inv_cancel₀ htwo_ne
  have h0 : two_L⁻¹ - I_L * (two_L * I_L)⁻¹ = 0 := by rw [hIb, sub_self]
  have e1 : (MvPolynomial.C (two_L⁻¹) : MvPolynomial (Fin d ⊕ Fin d) (complexify K)) +
      MvPolynomial.C I_L * MvPolynomial.C ((two_L * I_L)⁻¹) = 1 := by
    rw [← map_mul, ← map_add, h1, map_one]
  have e0 : (MvPolynomial.C (two_L⁻¹) : MvPolynomial (Fin d ⊕ Fin d) (complexify K)) -
      MvPolynomial.C I_L * MvPolynomial.C ((two_L * I_L)⁻¹) = 0 := by
    rw [← map_mul, ← map_sub, h0, map_zero]
  have hΦl : ∀ j, Φ (Xl j) = Xl j + MvPolynomial.C I_L * Xr j := fun j =>
    MvPolynomial.aeval_X _ _
  have hΦr : ∀ j, Φ (Xr j) = Xl j - MvPolynomial.C I_L * Xr j := fun j =>
    MvPolynomial.aeval_X _ _
  have hΨl : ∀ j, Ψ (Xl j) = MvPolynomial.C (two_L⁻¹) * (Xl j + Xr j) := fun j =>
    MvPolynomial.aeval_X _ _
  have hΨr : ∀ j, Ψ (Xr j) = MvPolynomial.C ((two_L * I_L)⁻¹) * (Xl j - Xr j) := fun j =>
    MvPolynomial.aeval_X _ _
  have hΨC : ∀ c : complexify K, Ψ (MvPolynomial.C c) = MvPolynomial.C c := fun c =>
    MvPolynomial.aeval_C _ c
  have hΨΦ : Ψ.comp Φ = AlgHom.id (complexify K) _ := by
    refine MvPolynomial.algHom_ext fun s => ?_
    cases s with
    | inl j =>
      show Ψ (Φ (Xl j)) = Xl j
      rw [hΦl, map_add, map_mul, hΨl, hΨr, hΨC]
      linear_combination (Xl j) * e1 + (Xr j) * e0
    | inr j =>
      show Ψ (Φ (Xr j)) = Xr j
      rw [hΦr, map_sub, map_mul, hΨl, hΨr, hΨC]
      linear_combination (Xl j) * e0 + (Xr j) * e1
  have hΨΦ' : ∀ p, Ψ (Φ p) = p := fun p => AlgHom.congr_fun hΨΦ p
  have hΦ_inj : Function.Injective Φ := Function.LeftInverse.injective hΨΦ'
  have hcomp : (MvPolynomial.aeval (R := complexify K) (fun i => (u i : ℂ))).comp Φ =
      MvPolynomial.aeval (R := complexify K) (Sum.elim z (star ∘ z)) := by
    refine MvPolynomial.algHom_ext fun s => ?_
    cases s with
    | inl j =>
      show MvPolynomial.aeval (fun i => (u i : ℂ)) (Φ (Xl j)) =
        MvPolynomial.aeval (Sum.elim z (star ∘ z)) (MvPolynomial.X (Sum.inl j))
      rw [hΦl, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, Sum.elim_inl]
      show (u (Sum.inl j) : ℂ) + Complex.I * (u (Sum.inr j) : ℂ) =
        (u (Sum.inl j) : ℂ) + (u (Sum.inr j) : ℂ) * Complex.I
      ring
    | inr j =>
      show MvPolynomial.aeval (fun i => (u i : ℂ)) (Φ (Xr j)) =
        MvPolynomial.aeval (Sum.elim z (star ∘ z)) (MvPolynomial.X (Sum.inr j))
      rw [hΦr, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, Sum.elim_inr]
      show (u (Sum.inl j) : ℂ) - Complex.I * (u (Sum.inr j) : ℂ) =
        star ((u (Sum.inl j) : ℂ) + (u (Sum.inr j) : ℂ) * Complex.I)
      apply Complex.ext <;> simp
  rw [algebraicIndependent_iff_injective_aeval] at huC ⊢
  rw [← hcomp]
  exact huC.comp hΦ_inj

/-! Section 4: twisted algebras and the Step Lemma -/

/-- `A` with the `L`-algebra structure twisted by `σ`. -/
def Tw {L : Type*} [CommRing L] (_σ : L →+* L) (A : Type*) : Type _ := A

instance twCommRing {L : Type*} [CommRing L] (σ : L →+* L) (A : Type*) [CommRing A] :
    CommRing (Tw σ A) := inferInstanceAs (CommRing A)

instance twAlgebra {L : Type*} [CommRing L] (σ : L →+* L) (A : Type*) [CommRing A]
    [Algebra L A] : Algebra L (Tw σ A) :=
  RingHom.toAlgebra (R := L) (S := Tw σ A) ((algebraMap L A).comp σ)

/-- Semilinear tensor map `e ⊗ p ↦ τ e ⊗ g p`. -/
def semiTensor {L E P Q : Type*} [CommRing L] [CommRing E] [Algebra L E]
    [AddCommGroup P] [Module L P] [AddCommGroup Q] [Module L Q]
    (σ : L →+* L) (τ : E →+* E)
    (hτ : ∀ c : L, τ (algebraMap L E c) = algebraMap L E (σ c))
    (g : P →+ Q) (hg : ∀ (c : L) (p : P), g (c • p) = σ c • g p) :
    E ⊗[L] P →+ E ⊗[L] Q :=
  TensorProduct.liftAddHom
    { toFun := fun e =>
        { toFun := fun p => τ e ⊗ₜ[L] g p
          map_zero' := by
            show τ e ⊗ₜ[L] g 0 = 0
            rw [map_zero, TensorProduct.tmul_zero]
          map_add' := fun a b => by
            show τ e ⊗ₜ[L] g (a + b) = τ e ⊗ₜ[L] g a + τ e ⊗ₜ[L] g b
            rw [map_add, TensorProduct.tmul_add] }
      map_zero' := AddMonoidHom.ext fun p => by
        show τ 0 ⊗ₜ[L] g p = 0
        rw [map_zero, TensorProduct.zero_tmul]
      map_add' := fun e1 e2 => AddMonoidHom.ext fun p => by
        show τ (e1 + e2) ⊗ₜ[L] g p = τ e1 ⊗ₜ[L] g p + τ e2 ⊗ₜ[L] g p
        rw [map_add, TensorProduct.add_tmul] }
    (fun c e p => by
      show τ (c • e) ⊗ₜ[L] g p = τ e ⊗ₜ[L] g (c • p)
      rw [hg, Algebra.smul_def, map_mul, hτ, ← Algebra.smul_def, TensorProduct.smul_tmul])

lemma tw_isDomain {L E A : Type*} [CommRing L] [CommRing E] [Algebra L E] [CommRing A]
    [Algebra L A] (σ : L →+* L) (hσ : ∀ c : L, σ (σ c) = c) (τ : E ≃+* E)
    (hτ : ∀ c : L, τ (algebraMap L E c) = algebraMap L E (σ c))
    (h : IsDomain (E ⊗[L] A)) : IsDomain (E ⊗[L] Tw σ A) := by
  let g : Tw σ A →+ A := AddMonoidHom.id A
  let g' : A →+ Tw σ A := AddMonoidHom.id A
  have hg : ∀ (c : L) (p : Tw σ A), g (c • p) = σ c • g p := fun c p => by
    show algebraMap L A (σ c) * g p = σ c • g p
    rw [Algebra.smul_def]
  have hg' : ∀ (c : L) (a : A), g' (c • a) = σ c • g' a := fun c a => by
    show c • a = algebraMap L A (σ (σ c)) * a
    rw [hσ, Algebra.smul_def]
  have hτ1 : ∀ c : L, τ.toRingHom (algebraMap L E c) = algebraMap L E (σ c) := hτ
  have hτ' : ∀ c : L, τ.symm.toRingHom (algebraMap L E c) = algebraMap L E (σ c) := fun c => by
    show τ.symm (algebraMap L E c) = algebraMap L E (σ c)
    rw [RingEquiv.symm_apply_eq, hτ, hσ]
  let Ψ₀ : E ⊗[L] Tw σ A →+ E ⊗[L] A := semiTensor σ τ.toRingHom hτ1 g hg
  let Ψ' : E ⊗[L] A →+ E ⊗[L] Tw σ A := semiTensor σ τ.symm.toRingHom hτ' g' hg'
  have hΨ₀ : ∀ (e : E) (a : Tw σ A), Ψ₀ (e ⊗ₜ[L] a) = τ e ⊗ₜ[L] g a := fun _ _ => rfl
  have hΨ' : ∀ (e : E) (a : A), Ψ' (e ⊗ₜ[L] a) = τ.symm e ⊗ₜ[L] g' a := fun _ _ => rfl
  have hmul : ∀ x y, Ψ₀ (x * y) = Ψ₀ x * Ψ₀ y := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => rw [zero_mul, map_zero, zero_mul]
    | add x1 x2 h1 h2 => rw [add_mul, map_add, map_add, h1, h2, add_mul]
    | tmul e a =>
      induction y using TensorProduct.induction_on with
      | zero => rw [mul_zero, map_zero, mul_zero]
      | add y1 y2 h1 h2 => rw [mul_add, map_add, map_add, h1, h2, mul_add]
      | tmul e' a' =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, hΨ₀, hΨ₀, hΨ₀,
          Algebra.TensorProduct.tmul_mul_tmul, RingEquiv.map_mul]
        all_goals rfl
  let Ψ : E ⊗[L] Tw σ A →+* E ⊗[L] A :=
    { toFun := Ψ₀
      map_one' := by
        show Ψ₀ ((1 : E) ⊗ₜ[L] (1 : Tw σ A)) = (1 : E) ⊗ₜ[L] (1 : A)
        rw [hΨ₀, RingEquiv.map_one]
        all_goals rfl
      map_mul' := hmul
      map_zero' := map_zero Ψ₀
      map_add' := map_add Ψ₀ }
  have hleft : ∀ x, Ψ' (Ψ x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul e a =>
      show Ψ' (Ψ₀ (e ⊗ₜ[L] a)) = e ⊗ₜ[L] a
      rw [hΨ₀, hΨ', RingEquiv.symm_apply_apply]
      all_goals rfl
  exact Function.Injective.isDomain Ψ (Function.LeftInverse.injective hleft)

lemma isDomain_of_ringEquiv' {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S)
    (h : IsDomain S) : IsDomain R :=
  Function.Injective.isDomain e.toRingHom e.injective

lemma isDomain_big {L A A' : Type*} [Field L] [CommRing A] [Algebra L A]
    [Algebra.FiniteType L A] [CommRing A'] [Algebra L A']
    (h1 : IsDomain (AlgebraicClosure L ⊗[L] A)) (h2 : IsDomain (AlgebraicClosure L ⊗[L] A')) :
    IsDomain (AlgebraicClosure L ⊗[L] (A ⊗[L] A')) := by
  have h3 : IsDomain ((AlgebraicClosure L ⊗[L] A) ⊗[AlgebraicClosure L]
      (AlgebraicClosure L ⊗[L] A')) :=
    isDomain_tensorProduct_of_isAlgClosed
  have e1 := Algebra.TensorProduct.cancelBaseChange L (AlgebraicClosure L) (AlgebraicClosure L)
    (AlgebraicClosure L ⊗[L] A) A'
  have e2 := Algebra.TensorProduct.assoc L L L (AlgebraicClosure L) A A'
  have h4 : IsDomain ((AlgebraicClosure L ⊗[L] A) ⊗[L] A') :=
    isDomain_of_ringEquiv' e1.symm.toRingEquiv h3
  exact isDomain_of_ringEquiv' e2.symm.toRingEquiv h4

lemma no_sqrt_two_tensor {L B E : Type*} [Field L] [CommRing B] [Algebra L B] [Field E]
    [Algebra L E] [IsAlgClosed E] (hdom : IsDomain (E ⊗[L] B)) (hL : ∀ c : L, c * c ≠ 1 + 1)
    (b1 b2 : B) (h : b1 * b1 = b2 * b2 + b2 * b2) : b2 = 0 := by
  obtain ⟨s, hs⟩ : ∃ s : E, s * s = 1 + 1 := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 + 1 : E) (n := 2) (by norm_num)
    exact ⟨s, by rw [← hs, pow_two]⟩
  have key : ∀ s' : E, s' * s' = 1 + 1 → (1 : E) ⊗ₜ[L] b1 = s' ⊗ₜ[L] b2 → b2 = 0 := by
    intro s' hs' heq
    have hnot : s' ∉ LinearMap.range (Algebra.linearMap L E) := by
      rintro ⟨c, hc⟩
      apply hL c
      apply (algebraMap L E).injective
      have hc' : algebraMap L E c = s' := hc
      rw [map_mul, map_add, map_one, hc', hs']
    obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
    have hf1 : f 1 = 0 := LinearMap.mem_ker.mp (hker ⟨1, (algebraMap L E).map_one⟩)
    have h3 := congrArg (fun w => (TensorProduct.lid L B) ((LinearMap.rTensor B f) w)) heq
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hf1, zero_smul] at h3
    rcases smul_eq_zero.mp h3.symm with h4 | h4
    · exact absurd h4 hf
    · exact h4
  have e1 : ((1 : E) ⊗ₜ[L] b1 - s ⊗ₜ[L] b2) * ((1 : E) ⊗ₜ[L] b1 + s ⊗ₜ[L] b2) = 0 := by
    have hexp : ((1 : E) ⊗ₜ[L] b1 - s ⊗ₜ[L] b2) * ((1 : E) ⊗ₜ[L] b1 + s ⊗ₜ[L] b2)
        = (1 : E) ⊗ₜ[L] (b1 * b1) - (s * s) ⊗ₜ[L] (b2 * b2) := by
      simp only [sub_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        mul_comm b2 b1]
      abel
    rw [hexp, hs, h, TensorProduct.add_tmul, TensorProduct.tmul_add, sub_self]
  rcases mul_eq_zero.mp e1 with h5 | h5
  · exact key s hs (sub_eq_zero.mp h5)
  · refine key (-s) (by rw [neg_mul_neg, hs]) ?_
    rw [TensorProduct.neg_tmul]
    exact eq_neg_of_add_eq_zero_left h5

lemma isIntegral_of_comp {R R' S T : Type*} [CommRing R] [CommRing R'] [CommRing S]
    [CommRing T] [Algebra R' T] (f : R →+* S) (j : R →+* R') (g : S →+* T)
    (hc : (algebraMap R' T).comp j = g.comp f) {s : S} (hs : f.IsIntegralElem s) :
    IsIntegral R' (g s) := by
  obtain ⟨p, hp, h0⟩ := hs
  refine ⟨p.map j, hp.map j, ?_⟩
  rw [Polynomial.eval₂_map, hc, ← Polynomial.hom_eval₂, h0, map_zero]

set_option maxHeartbeats 1600000 in
lemma step_abstract (K : Subfield ℝ) [Countable K] (h2 : ∀ x ∈ K, x ^ 2 ≠ 2)
    {A : Type} [CommRing A] [Algebra (complexify K) A] [Algebra.FiniteType (complexify K) A]
    (hdom : IsDomain (A ⊗[complexify K] AlgebraicClosure (complexify K)))
    {n : ℕ} (gen : Fin n → A) :
    ∃ (K' : Subfield ℝ) (_ : K ≤ K'), Countable K' ∧ (∀ x ∈ K', x ^ 2 ≠ 2) ∧
      ∃ φ : A →+* ℂ, (∀ c : complexify K, φ (algebraMap (complexify K) A c) = (c : ℂ)) ∧
        ∀ i, φ (gen i) ∈ complexify K' := by
  classical
  let σ : complexify K →+* complexify K := (conjComplexify K).toRingHom
  have hσ : ∀ c : complexify K, σ (σ c) = c := fun c => by
    apply Subtype.ext
    show star (star (c : ℂ)) = (c : ℂ)
    exact star_star _
  obtain ⟨τ, hτ⟩ := exists_algClosure_equiv (conjComplexify K) hσ
  have hL : ∀ c : complexify K, c * c ≠ 1 + 1 := fun c hc => by
    have e : ((c : ℂ) * (c : ℂ)) = 1 + 1 := congrArg Subtype.val hc
    refine no_sqrt_two_complexify h2 c.1 c.2 ?_
    rw [pow_two, e]
    norm_num
  have hE1 : IsDomain (AlgebraicClosure (complexify K) ⊗[complexify K] A) :=
    isDomain_of_ringEquiv'
      (Algebra.TensorProduct.comm (complexify K) (AlgebraicClosure (complexify K)) A).toRingEquiv
      hdom
  have hE2 : IsDomain (AlgebraicClosure (complexify K) ⊗[complexify K] Tw σ A) :=
    tw_isDomain σ hσ τ hτ hE1
  have hE3 : IsDomain (AlgebraicClosure (complexify K) ⊗[complexify K]
      (A ⊗[complexify K] Tw σ A)) := isDomain_big hE1 hE2
  have hinjB : Function.Injective (Algebra.TensorProduct.includeRight :
      (A ⊗[complexify K] Tw σ A) →ₐ[complexify K]
        AlgebraicClosure (complexify K) ⊗[complexify K] (A ⊗[complexify K] Tw σ A)) :=
    Algebra.TensorProduct.includeRight_injective
      (algebraMap (complexify K) (AlgebraicClosure (complexify K))).injective
  haveI hB : IsDomain (A ⊗[complexify K] Tw σ A) := Function.Injective.isDomain _ hinjB
  have hinjA : Function.Injective (Algebra.TensorProduct.includeRight :
      A →ₐ[complexify K] AlgebraicClosure (complexify K) ⊗[complexify K] A) :=
    Algebra.TensorProduct.includeRight_injective
      (algebraMap (complexify K) (AlgebraicClosure (complexify K))).injective
  haveI hA : IsDomain A := Function.Injective.isDomain _ hinjA
  obtain ⟨d, N, hNinj, hNint⟩ := exists_integral_inj_algHom_of_fg (complexify K) A
  obtain ⟨z, hz⟩ := exists_algebraicIndependent_complex_conj K d
  have hz1 : AlgebraicIndependent (complexify K) z := hz.comp Sum.inl Sum.inl_injective
  letI algPA : Algebra (MvPolynomial (Fin d) (complexify K)) A := N.toRingHom.toAlgebra
  letI algPC : Algebra (MvPolynomial (Fin d) (complexify K)) ℂ :=
    (MvPolynomial.aeval (R := complexify K) z).toRingHom.toAlgebra
  haveI : FaithfulSMul (MvPolynomial (Fin d) (complexify K)) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hNinj
  haveI : FaithfulSMul (MvPolynomial (Fin d) (complexify K)) ℂ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hz1
  haveI : Algebra.IsIntegral (MvPolynomial (Fin d) (complexify K)) A := ⟨fun a => hNint a⟩
  let φ₀ : A →ₐ[MvPolynomial (Fin d) (complexify K)] ℂ := IsAlgClosed.lift
  have hφ₀N : ∀ p : MvPolynomial (Fin d) (complexify K),
      φ₀ (N p) = MvPolynomial.aeval z p := fun p => φ₀.commutes p
  have hφc : ∀ c : complexify K,
      φ₀ (algebraMap (complexify K) A c) = algebraMap (complexify K) ℂ c := fun c => by
    rw [← N.commutes c, hφ₀N]
    exact (MvPolynomial.aeval (R := complexify K) z).commutes c
  let φ : A →ₐ[complexify K] ℂ := { toRingHom := φ₀.toRingHom, commutes' := hφc }
  have hφφ₀ : ∀ a : A, φ a = φ₀ a := fun _ => rfl
  let φ' : Tw σ A →ₐ[complexify K] ℂ :=
    { toRingHom := (starRingEnd ℂ).comp φ.toRingHom
      commutes' := fun c => by
        show (starRingEnd ℂ) (φ (algebraMap (complexify K) A (σ c))) =
          algebraMap (complexify K) ℂ c
        rw [φ.commutes]
        show star (star (c : ℂ)) = (c : ℂ)
        exact star_star _ }
  have hφ' : ∀ a : A, φ' (a : Tw σ A) = (starRingEnd ℂ) (φ a) := fun _ => rfl
  let Φ : A ⊗[complexify K] Tw σ A →ₐ[complexify K] ℂ :=
    Algebra.TensorProduct.lift φ φ' (fun _ _ => Commute.all _ _)
  have hΦl : ∀ a : A, Φ (a ⊗ₜ[complexify K] (1 : Tw σ A)) = φ a := fun a => by
    have e : Φ (a ⊗ₜ[complexify K] (1 : Tw σ A)) = φ a * φ' 1 :=
      Algebra.TensorProduct.lift_tmul _ _ _ _ _
    rw [e, map_one, mul_one]
  have hΦr : ∀ a : A, Φ ((1 : A) ⊗ₜ[complexify K] (a : Tw σ A)) = (starRingEnd ℂ) (φ a) :=
    fun a => by
      have e : Φ ((1 : A) ⊗ₜ[complexify K] (a : Tw σ A)) = φ 1 * φ' (a : Tw σ A) :=
        Algebra.TensorProduct.lift_tmul _ _ _ _ _
      rw [e, map_one, one_mul, hφ']
  let t : Fin d → A := fun j => N (MvPolynomial.X j)
  have hφt : ∀ j, φ (t j) = z j := fun j => by
    rw [hφφ₀]
    show φ₀ (N (MvPolynomial.X j)) = z j
    rw [hφ₀N, MvPolynomial.aeval_X]
  let ρ : MvPolynomial (Fin d ⊕ Fin d) (complexify K) →ₐ[complexify K]
      A ⊗[complexify K] Tw σ A :=
    MvPolynomial.aeval (Sum.elim (fun j => t j ⊗ₜ[complexify K] (1 : Tw σ A))
      (fun j => (1 : A) ⊗ₜ[complexify K] (t j : Tw σ A)))
  have hρl : ∀ j, ρ (MvPolynomial.X (Sum.inl j)) = t j ⊗ₜ[complexify K] (1 : Tw σ A) :=
    fun j => MvPolynomial.aeval_X _ _
  have hρr : ∀ j, ρ (MvPolynomial.X (Sum.inr j)) =
      TensorProduct.tmul (complexify K) (M := A) (N := Tw σ A) 1 (t j) :=
    fun j => MvPolynomial.aeval_X _ _
  have hΦρ : Φ.comp ρ = MvPolynomial.aeval (R := complexify K) (Sum.elim z (star ∘ z)) := by
    refine MvPolynomial.algHom_ext fun s => ?_
    cases s with
    | inl j =>
      show Φ (ρ (MvPolynomial.X (Sum.inl j))) =
        MvPolynomial.aeval (Sum.elim z (star ∘ z)) (MvPolynomial.X (Sum.inl j))
      rw [hρl, hΦl, hφt, MvPolynomial.aeval_X, Sum.elim_inl]
    | inr j =>
      show Φ (ρ (MvPolynomial.X (Sum.inr j))) =
        MvPolynomial.aeval (Sum.elim z (star ∘ z)) (MvPolynomial.X (Sum.inr j))
      rw [hρr, hΦr, hφt, MvPolynomial.aeval_X, Sum.elim_inr]
      all_goals rfl
  have hΦρ_inj : Function.Injective (Φ.comp ρ) := by
    rw [hΦρ]
    exact hz
  letI algP2 : Algebra (MvPolynomial (Fin d ⊕ Fin d) (complexify K))
      (A ⊗[complexify K] Tw σ A) := ρ.toRingHom.toAlgebra
  have hc1 : (algebraMap (MvPolynomial (Fin d ⊕ Fin d) (complexify K))
      (A ⊗[complexify K] Tw σ A)).comp
        (MvPolynomial.rename Sum.inl : MvPolynomial (Fin d) (complexify K) →ₐ[complexify K]
          MvPolynomial (Fin d ⊕ Fin d) (complexify K)).toRingHom =
      (Algebra.TensorProduct.includeLeft : A →ₐ[complexify K]
        A ⊗[complexify K] Tw σ A).toRingHom.comp N.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · show ρ (MvPolynomial.rename Sum.inl (MvPolynomial.C c)) =
        (N (MvPolynomial.C c)) ⊗ₜ[complexify K] (1 : Tw σ A)
      rw [MvPolynomial.rename_C]
      have e1 : ρ (MvPolynomial.C c) =
          algebraMap (complexify K) (A ⊗[complexify K] Tw σ A) c := MvPolynomial.aeval_C _ c
      have e2 : N (MvPolynomial.C c) = algebraMap (complexify K) A c :=
        N.commutes c
      rw [e1, e2]
      all_goals rfl
    · show ρ (MvPolynomial.rename Sum.inl (MvPolynomial.X i)) =
        (N (MvPolynomial.X i)) ⊗ₜ[complexify K] (1 : Tw σ A)
      rw [MvPolynomial.rename_X]
      exact hρl i
  have hc2 : (algebraMap (MvPolynomial (Fin d ⊕ Fin d) (complexify K))
      (A ⊗[complexify K] Tw σ A)).comp
        ((MvPolynomial.rename Sum.inr : MvPolynomial (Fin d) (complexify K) →ₐ[complexify K]
          MvPolynomial (Fin d ⊕ Fin d) (complexify K)).toRingHom.comp (MvPolynomial.map σ)) =
      (Algebra.TensorProduct.includeRight : Tw σ A →ₐ[complexify K]
        A ⊗[complexify K] Tw σ A).toRingHom.comp
        (N.toRingHom : MvPolynomial (Fin d) (complexify K) →+* Tw σ A) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · show ρ (MvPolynomial.rename Sum.inr (MvPolynomial.map σ (MvPolynomial.C c))) =
        TensorProduct.tmul (complexify K) (M := A) (N := Tw σ A) 1 (N (MvPolynomial.C c))
      rw [MvPolynomial.map_C, MvPolynomial.rename_C]
      have e1 : ρ (MvPolynomial.C (σ c)) =
          algebraMap (complexify K) (A ⊗[complexify K] Tw σ A) (σ c) :=
        MvPolynomial.aeval_C _ (σ c)
      have hx : algebraMap (complexify K) (Tw σ A) (σ c) = N (MvPolynomial.C c) := by
        show algebraMap (complexify K) A (σ (σ c)) = N (MvPolynomial.C c)
        rw [hσ]
        exact (N.commutes c).symm
      rw [e1, Algebra.TensorProduct.algebraMap_apply']
      exact congrArg (TensorProduct.tmul (complexify K) (M := A) (N := Tw σ A) 1) hx
    · show ρ (MvPolynomial.rename Sum.inr (MvPolynomial.map σ (MvPolynomial.X i))) =
        TensorProduct.tmul (complexify K) (M := A) (N := Tw σ A) 1 (N (MvPolynomial.X i))
      rw [MvPolynomial.map_X, MvPolynomial.rename_X]
      exact hρr i
  have hint1 : ∀ a : A, IsIntegral (MvPolynomial (Fin d ⊕ Fin d) (complexify K))
      (a ⊗ₜ[complexify K] (1 : Tw σ A)) := fun a =>
    isIntegral_of_comp N.toRingHom _
      (Algebra.TensorProduct.includeLeft : A →ₐ[complexify K]
        A ⊗[complexify K] Tw σ A).toRingHom hc1 (hNint a)
  have hint2 : ∀ a : Tw σ A, IsIntegral (MvPolynomial (Fin d ⊕ Fin d) (complexify K))
      ((1 : A) ⊗ₜ[complexify K] a) := fun a =>
    isIntegral_of_comp (N.toRingHom : MvPolynomial (Fin d) (complexify K) →+* Tw σ A) _
      (Algebra.TensorProduct.includeRight : Tw σ A →ₐ[complexify K]
        A ⊗[complexify K] Tw σ A).toRingHom hc2 (hNint a)
  haveI hIntB : Algebra.IsIntegral (MvPolynomial (Fin d ⊕ Fin d) (complexify K))
      (A ⊗[complexify K] Tw σ A) := by
    refine ⟨fun b => ?_⟩
    induction b using TensorProduct.induction_on with
    | zero => exact isIntegral_zero
    | tmul a a' =>
      have hsplit : a ⊗ₜ[complexify K] a' =
          (a ⊗ₜ[complexify K] (1 : Tw σ A)) * ((1 : A) ⊗ₜ[complexify K] a') := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hsplit]
      exact (hint1 a).mul (hint2 a')
    | add x y hx hy => exact hx.add hy
  have hΦinj : Function.Injective Φ := by
    have hker : RingHom.ker Φ.toRingHom = ⊥ := by
      apply Ideal.eq_bot_of_comap_eq_bot (R := MvPolynomial (Fin d ⊕ Fin d) (complexify K))
      rw [eq_bot_iff]
      intro p hp
      rw [Ideal.mem_comap, RingHom.mem_ker] at hp
      rw [Ideal.mem_bot]
      refine hΦρ_inj ?_
      rw [map_zero]
      exact hp
    exact (RingHom.injective_iff_ker_eq_bot Φ.toRingHom).mpr hker
  -- the field of quotients of the image of `Φ`
  have hT : ∀ b, Φ b ∈ Subfield.closure (Set.range fun b => Φ b) :=
    fun b => Subfield.subset_closure ⟨b, rfl⟩
  have hTK : ∀ c : complexify K, (c : ℂ) ∈ Subfield.closure (Set.range fun b => Φ b) :=
    fun c => by
      have h := hT (algebraMap (complexify K) _ c)
      rw [AlgHom.commutes] at h
      exact h
  have hTφ : ∀ a : A, φ a ∈ Subfield.closure (Set.range fun b => Φ b) := fun a => by
    have h := hT (a ⊗ₜ[complexify K] (1 : Tw σ A))
    rw [hΦl] at h
    exact h
  have hTstar : ∀ a : A,
      (starRingEnd ℂ) (φ a) ∈ Subfield.closure (Set.range fun b => Φ b) := fun a => by
    have h := hT ((1 : A) ⊗ₜ[complexify K] (a : Tw σ A))
    rw [hΦr] at h
    exact h
  have hTI : Complex.I ∈ Subfield.closure (Set.range fun b => Φ b) :=
    hTK ⟨Complex.I, I_mem_complexify K⟩
  have hT2 : (2 : ℂ) ∈ Subfield.closure (Set.range fun b => Φ b) := by
    have h := (Subfield.closure (Set.range fun b => Φ b)).add_mem
      (Subfield.one_mem _) (Subfield.one_mem _)
    have e : (1 : ℂ) + 1 = 2 := by norm_num
    rw [e] at h
    exact h
  have hle : Subfield.closure ((K : Set ℝ) ∪ Set.range (fun i => (φ (gen i)).re) ∪
      Set.range (fun i => (φ (gen i)).im)) ≤
      (Subfield.closure (Set.range fun b => Φ b)).comap Complex.ofRealHom := by
    apply Subfield.closure_le.mpr
    rintro x ((hx | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · show (x : ℂ) ∈ Subfield.closure (Set.range fun b => Φ b)
      exact hTK ⟨(x : ℂ), ofReal_mem_complexify hx⟩
    · show (((φ (gen i)).re : ℝ) : ℂ) ∈ Subfield.closure (Set.range fun b => Φ b)
      rw [Complex.re_eq_add_conj]
      exact Subfield.div_mem _ (Subfield.add_mem _ (hTφ _) (hTstar _)) hT2
    · show (((φ (gen i)).im : ℝ) : ℂ) ∈ Subfield.closure (Set.range fun b => Φ b)
      rw [Complex.im_eq_sub_conj]
      exact Subfield.div_mem _ (Subfield.sub_mem _ (hTφ _) (hTstar _))
        (Subfield.mul_mem _ hT2 hTI)
  have hrange : Subring.closure (Set.range fun b => Φ b) = Φ.toRingHom.range := by
    apply le_antisymm
    · apply Subring.closure_le.mpr
      rintro _ ⟨b, rfl⟩
      exact RingHom.mem_range.mpr ⟨b, rfl⟩
    · intro y hy
      obtain ⟨b, rfl⟩ := RingHom.mem_range.mp hy
      exact Subring.subset_closure ⟨b, rfl⟩
  refine ⟨Subfield.closure ((K : Set ℝ) ∪ Set.range (fun i => (φ (gen i)).re) ∪
      Set.range (fun i => (φ (gen i)).im)),
    fun x hx => Subfield.subset_closure (Or.inl (Or.inl hx)), ?_, ?_, φ.toRingHom,
    fun c => φ.commutes c, fun i =>
      ⟨Subfield.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩)),
        Subfield.subset_closure (Or.inr ⟨i, rfl⟩)⟩⟩
  · exact countable_subfield_closure
      (((Set.to_countable (K : Set ℝ)).union (Set.countable_range _)).union
        (Set.countable_range _))
  · intro x hx hx2
    have hxT : (x : ℂ) ∈ Subfield.closure (Set.range fun b => Φ b) := hle hx
    obtain ⟨y, hy, w, hw, hyw⟩ := Subfield.mem_closure_iff.mp hxT
    rw [hrange] at hy hw
    obtain ⟨b1, rfl⟩ := RingHom.mem_range.mp hy
    obtain ⟨b2, rfl⟩ := RingHom.mem_range.mp hw
    have hyw' : Φ b1 / Φ b2 = (x : ℂ) := hyw
    have hxx : x * x = 1 + 1 := by rw [← pow_two, hx2]; norm_num
    have hx2' : (x : ℂ) * (x : ℂ) = 1 + 1 := by exact_mod_cast hxx
    by_cases h0 : Φ b2 = 0
    · rw [h0, div_zero] at hyw'
      rw [← hyw'] at hx2'
      norm_num at hx2'
    · have h1 : Φ b1 = (x : ℂ) * Φ b2 := (div_eq_iff h0).mp hyw'
      have h3 : Φ (b1 * b1) = Φ (b2 * b2 + b2 * b2) := by
        rw [map_mul, map_add, map_mul, h1]
        linear_combination (Φ b2 * Φ b2) * hx2'
      have h4 := hΦinj h3
      have h5 : b2 = 0 := no_sqrt_two_tensor hE3 hL b1 b2 h4
      exact h0 (by rw [h5, map_zero])

lemma step_lemma (K : Subfield ℝ) [Countable K] (h2 : ∀ x ∈ K, x ^ 2 ≠ 2)
    (n : ℕ) (S : Finset (MvPolynomial (Fin n) (complexify K)))
    (hdom : IsDomain ((MvPolynomial (Fin n) (complexify K) ⧸
        Ideal.span (S : Set (MvPolynomial (Fin n) (complexify K)))) ⊗[complexify K]
      AlgebraicClosure (complexify K))) :
    ∃ (K' : Subfield ℝ) (hKK' : K ≤ K'), Countable K' ∧ (∀ x ∈ K', x ^ 2 ≠ 2) ∧
      ∃ a : Fin n → complexify K', ∀ p ∈ S,
        MvPolynomial.eval₂ (Subfield.inclusion (complexify_mono hKK')) a p = 0 := by
  haveI : Algebra.FiniteType (complexify K) (MvPolynomial (Fin n) (complexify K) ⧸
      Ideal.span (S : Set (MvPolynomial (Fin n) (complexify K)))) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ (complexify K) _)
      (Ideal.Quotient.mkₐ_surjective _ _)
  obtain ⟨K', hKK', hc, hns, φ, hφc, hφm⟩ := step_abstract K h2 hdom
    (fun i => Ideal.Quotient.mk (Ideal.span (S : Set (MvPolynomial (Fin n) (complexify K))))
      (MvPolynomial.X i))
  refine ⟨K', hKK', hc, hns, fun i => ⟨_, hφm i⟩, fun p hp => ?_⟩
  apply Subtype.ext
  have hval : ∀ r : MvPolynomial (Fin n) (complexify K),
      ((MvPolynomial.eval₂ (Subfield.inclusion (complexify_mono hKK'))
        (fun i => (⟨_, hφm i⟩ : complexify K')) r : complexify K') : ℂ) =
      φ (Ideal.Quotient.mk (Ideal.span (S : Set (MvPolynomial (Fin n) (complexify K)))) r) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.eval₂_C]
      exact (hφc c).symm
    | add p q hp hq =>
      rw [MvPolynomial.eval₂_add, Subfield.coe_add, hp, hq, RingHom.map_add, RingHom.map_add]
    | mul_X p i hp =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Subfield.coe_mul, hp, RingHom.map_mul,
        RingHom.map_mul]
  have e0 : φ (Ideal.Quotient.mk (Ideal.span (S : Set (MvPolynomial (Fin n) (complexify K)))) p)
      = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp), map_zero]
  exact (hval p).trans e0

/-- State at step `k` of the ω-chain: a countable subfield `K ≤ ℝ` with `√2 ∉ K`. -/
structure Stage where
  K : Subfield ℝ
  countable : Countable K
  no_sqrt_two : ∀ x ∈ K, x ^ 2 ≠ 2

instance (st : Stage) : Countable st.K := st.countable

/-- Enumerate all pairs `(n, S)` of a dimension `n` and finite set of polynomials over `complexify K`. -/
def enumStage (st : Stage) : ℕ → Σ n : ℕ, Finset (MvPolynomial (Fin n) (complexify st.K)) := by
  haveI : Countable (complexify st.K) := complexify_countable st.K
  haveI : ∀ n : ℕ, Countable (MvPolynomial (Fin n) (complexify st.K)) := fun _ => countable_mvPolynomial
  haveI : ∀ n : ℕ, Countable (Finset (MvPolynomial (Fin n) (complexify st.K))) := fun _ => countable_finset
  haveI : Countable (Σ n : ℕ, Finset (MvPolynomial (Fin n) (complexify st.K))) := inferInstance
  exact (exists_surjective_nat (Σ n : ℕ, Finset (MvPolynomial (Fin n) (complexify st.K)))).choose

lemma enumStage_surjective (st : Stage) : Function.Surjective (enumStage st) := by
  haveI : Countable (complexify st.K) := complexify_countable st.K
  haveI : ∀ n : ℕ, Countable (MvPolynomial (Fin n) (complexify st.K)) := fun _ => countable_mvPolynomial
  haveI : ∀ n : ℕ, Countable (Finset (MvPolynomial (Fin n) (complexify st.K))) := fun _ => countable_finset
  haveI : Countable (Σ n : ℕ, Finset (MvPolynomial (Fin n) (complexify st.K))) := inferInstance
  exact (exists_surjective_nat (Σ n : ℕ, Finset (MvPolynomial (Fin n) (complexify st.K)))).choose_spec

open Classical in
/-- One step of the chain, taking `(st_m, st_k, hle, j)` to the next stage. -/
def stepStage (st_m st_k : Stage) (hle : st_m.K ≤ st_k.K) (j : ℕ) : Stage :=
  let inc : complexify st_m.K →+* complexify st_k.K := Subfield.inclusion (complexify_mono hle)
  let prob := enumStage st_m j
  let n := prob.1
  let S_k : Finset (MvPolynomial (Fin n) (complexify st_k.K)) :=
    prob.2.image (MvPolynomial.map inc)
  if hdom : IsDomain ((MvPolynomial (Fin n) (complexify st_k.K) ⧸ Ideal.span (S_k : Set (MvPolynomial (Fin n) (complexify st_k.K)))) ⊗[complexify st_k.K]
      AlgebraicClosure (complexify st_k.K)) then
    let hstep := step_lemma st_k.K st_k.no_sqrt_two n S_k hdom
    ⟨hstep.choose, hstep.choose_spec.choose_spec.1, hstep.choose_spec.choose_spec.2.1⟩
  else
    st_k

lemma stepStage_le (st_m st_k : Stage) (hle : st_m.K ≤ st_k.K) (j : ℕ) :
    st_k.K ≤ (stepStage st_m st_k hle j).K := by
  dsimp only [stepStage]
  split_ifs with hdom
  · exact (step_lemma st_k.K st_k.no_sqrt_two _ _ hdom).choose_spec.choose
  · exact le_rfl

lemma stepStage_congr {a a' b b' : Stage} {h : a.K ≤ b.K} {h' : a'.K ≤ b'.K} {j j' : ℕ}
    (ha : a = a') (hb : b = b') (hj : j = j') :
    stepStage a b h j = stepStage a' b' h' j' := by
  subst ha; subst hb; subst hj; rfl

/-- Build the chain `k ↦ (st₀, ..., st_k)` together with monotonicity proofs. -/
def chainAux : ∀ k : ℕ, { f : Fin (k + 1) → Stage // ∀ i j : Fin (k + 1), i ≤ j → (f i).K ≤ (f j).K }
  | 0 => ⟨fun _ => ⟨⊥, by
        have h : (⊥ : Subfield ℝ) = Subfield.closure ∅ := by simp
        rw [h]; exact countable_subfield_closure Set.countable_empty,
      no_sqrt_two_bot⟩, fun _ _ _ => le_rfl⟩
  | k + 1 => by
      let prev := chainAux k
      let f := prev.1
      let hf := prev.2
      let st_k := f (Fin.last k)
      let p := Nat.unpair k
      let m := p.1
      let j := p.2
      have hmk : m ≤ k := Nat.unpair_left_le k
      let st_m := f ⟨m, Nat.lt_succ_of_le hmk⟩
      have hle_mk : st_m.K ≤ st_k.K := hf ⟨m, Nat.lt_succ_of_le hmk⟩ (Fin.last k) hmk
      let nextStage : Stage := stepStage st_m st_k hle_mk j
      have hstep_le : st_k.K ≤ nextStage.K := stepStage_le st_m st_k hle_mk j
      refine ⟨Fin.snoc f nextStage, fun a b => ?_⟩
      refine Fin.lastCases (fun hab => ?_) (fun a' hab => ?_) a
      · have hb : b = Fin.last (k + 1) := le_antisymm (Fin.le_last b) hab
        subst hb
        simp
      · revert hab
        refine Fin.lastCases (fun _ => ?_) (fun b' hab => ?_) b
        · simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact le_trans (hf a' (Fin.last k) (Fin.le_last a')) hstep_le
        · simp only [Fin.snoc_castSucc]
          exact hf a' b' (Fin.castSucc_le_castSucc_iff.mp hab)

def stageSeq (k : ℕ) : Stage := (chainAux k).1 (Fin.last k)

lemma chainAux_castSucc (k : ℕ) (i : Fin (k + 1)) :
    (chainAux (k + 1)).1 i.castSucc = (chainAux k).1 i := by
  simp [chainAux]

lemma chainAux_eq_stageSeq : ∀ (k : ℕ) (i : Fin (k + 1)),
    (chainAux k).1 i = stageSeq i.1
  | 0, i => by
      have hi : i = 0 := Fin.eq_zero i
      subst hi; rfl
  | k + 1, i => by
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · rfl
      · rw [chainAux_castSucc]
        exact chainAux_eq_stageSeq k i'

lemma stageSeq_mono {a b : ℕ} (h : a ≤ b) : (stageSeq a).K ≤ (stageSeq b).K := by
  have h1 := (chainAux b).2 ⟨a, Nat.lt_succ_of_le h⟩ (Fin.last b) h
  rw [chainAux_eq_stageSeq, chainAux_eq_stageSeq] at h1
  exact h1

def K_final : Subfield ℝ := ⨆ k : ℕ, (stageSeq k).K

abbrev L_final : Subfield ℂ := complexify K_final

lemma stageSeq_le_K_final (k : ℕ) : (stageSeq k).K ≤ K_final :=
  le_iSup (fun m => (stageSeq m).K) k

lemma mem_K_final_iff {x : ℝ} : x ∈ K_final ↔ ∃ k : ℕ, x ∈ (stageSeq k).K := by
  have hdir : Directed (· ≤ ·) (fun k => (stageSeq k).K) :=
    fun a b => ⟨max a b, stageSeq_mono (le_max_left a b), stageSeq_mono (le_max_right a b)⟩
  exact Subfield.mem_iSup_of_directed hdir

lemma mem_L_final_iff {z : ℂ} : z ∈ L_final ↔ ∃ k : ℕ, z ∈ complexify (stageSeq k).K := by
  constructor
  · intro hz
    obtain ⟨k₁, hk₁⟩ := mem_K_final_iff.mp hz.1
    obtain ⟨k₂, hk₂⟩ := mem_K_final_iff.mp hz.2
    exact ⟨max k₁ k₂,
      stageSeq_mono (le_max_left k₁ k₂) hk₁,
      stageSeq_mono (le_max_right k₁ k₂) hk₂⟩
  · rintro ⟨k, hk⟩
    exact complexify_mono (stageSeq_le_K_final k) hk

lemma no_sqrt_two_K_final : ∀ x ∈ K_final, x ^ 2 ≠ 2 := by
  intro x hx
  obtain ⟨k, hk⟩ := mem_K_final_iff.mp hx
  exact (stageSeq k).no_sqrt_two x hk

lemma stageSeq_step_solves (m j : ℕ) :
    let k := Nat.pair m j
    let st_m := stageSeq m
    let st_k := stageSeq k
    let hmk : m ≤ k := by
      have : (Nat.unpair k).1 = m := by simp [k]
      rw [← this]; exact Nat.unpair_left_le k
    let inc : complexify st_m.K →+* complexify st_k.K :=
      Subfield.inclusion (complexify_mono (stageSeq_mono hmk))
    let prob := enumStage st_m j
    let n := prob.1
    let S_k : Finset (MvPolynomial (Fin n) (complexify st_k.K)) :=
      prob.2.image (MvPolynomial.map inc)
    IsDomain ((MvPolynomial (Fin n) (complexify st_k.K) ⧸ Ideal.span (S_k : Set (MvPolynomial (Fin n) (complexify st_k.K)))) ⊗[complexify st_k.K]
      AlgebraicClosure (complexify st_k.K)) →
    ∃ a : Fin n → complexify (stageSeq (k + 1)).K, ∀ p ∈ S_k,
      MvPolynomial.aeval a (MvPolynomial.map (Subfield.inclusion (complexify_mono (stageSeq_mono (Nat.le_succ k)))) p) = 0 := by
  intro k st_m st_k hmk inc prob n S_k hdom
  have hstep_eq : stageSeq (k + 1) =
      ⟨(step_lemma st_k.K st_k.no_sqrt_two n S_k hdom).choose,
       (step_lemma st_k.K st_k.no_sqrt_two n S_k hdom).choose_spec.choose_spec.1,
       (step_lemma st_k.K st_k.no_sqrt_two n S_k hdom).choose_spec.choose_spec.2.1⟩ := by
    have hunp : Nat.unpair k = (m, j) := Nat.unpair_pair m j
    have h1 : stageSeq (k + 1) = stepStage st_m st_k (stageSeq_mono hmk) j := by
      simp only [stageSeq, chainAux, Fin.snoc_last]
      refine stepStage_congr ?_ rfl (by simp [hunp])
      rw [chainAux_eq_stageSeq]
      simp [st_m, hunp]
    rw [h1]
    dsimp only [stepStage]
    exact dif_pos hdom
  obtain ⟨a, ha⟩ := (step_lemma st_k.K st_k.no_sqrt_two n S_k hdom).choose_spec.choose_spec.2.2
  refine ⟨fun i => ⟨(a i).1, ?_⟩, fun p hp => ?_⟩
  · rw [hstep_eq]; exact (a i).2
  · apply Subtype.ext
    have h1 : ∀ r : MvPolynomial (Fin n) (complexify st_k.K),
        (MvPolynomial.aeval (fun i => (⟨(a i).1, by rw [hstep_eq]; exact (a i).2⟩ :
          complexify (stageSeq (k + 1)).K))
          (MvPolynomial.map (Subfield.inclusion (complexify_mono (stageSeq_mono (Nat.le_succ k)))) r)).1 =
        (MvPolynomial.eval₂
          (Subfield.inclusion (complexify_mono (step_lemma st_k.K st_k.no_sqrt_two n S_k hdom).choose_spec.choose))
          a r).1 := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c => simp only [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.eval₂_C]; rfl
      | add p₁ p₂ hp' hq' =>
        rw [map_add, map_add, MvPolynomial.eval₂_add, Subfield.coe_add, Subfield.coe_add, hp', hq']
      | mul_X p₁ i hp' =>
        rw [map_mul, map_mul, MvPolynomial.eval₂_mul, Subfield.coe_mul, Subfield.coe_mul, hp']
        simp only [MvPolynomial.map_X, MvPolynomial.aeval_X, MvPolynomial.eval₂_X]
    rw [h1 p, ha p hp]
    rfl

/-- Pull back a finite set of polynomials over `L_final` to some `complexify (stageSeq m).K`. -/
lemma exists_stage_of_finset_mvPolynomial {n : ℕ}
    (S : Finset (MvPolynomial (Fin n) L_final)) :
    ∃ (m : ℕ) (S_m : Finset (MvPolynomial (Fin n) (complexify (stageSeq m).K))),
      S_m.image (MvPolynomial.map (Subfield.inclusion (complexify_mono (stageSeq_le_K_final m)))) = S := by
  classical
  -- Collect all coefficients of all polynomials in S
  let coeffs : Finset L_final := S.biUnion (fun p => p.support.image (fun d => p.coeff d))
  have hex : ∃ m : ℕ, ∀ c ∈ coeffs, c.1 ∈ complexify (stageSeq m).K := by
    induction coeffs using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert c s _ ih =>
      obtain ⟨m₁, hm₁⟩ := mem_L_final_iff.mp c.2
      obtain ⟨m₂, hm₂⟩ := ih
      refine ⟨max m₁ m₂, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact complexify_mono (stageSeq_mono (le_max_left m₁ m₂)) hm₁
      · exact complexify_mono (stageSeq_mono (le_max_right m₁ m₂)) (hm₂ x hxs)
  obtain ⟨m, hm⟩ := hex
  let inc : complexify (stageSeq m).K →+* L_final :=
    Subfield.inclusion (complexify_mono (stageSeq_le_K_final m))
  let pull : MvPolynomial (Fin n) L_final → MvPolynomial (Fin n) (complexify (stageSeq m).K) :=
    fun p => ∑ d ∈ p.support,
      MvPolynomial.monomial d (if h : (p.coeff d).1 ∈ complexify (stageSeq m).K then ⟨(p.coeff d).1, h⟩ else 0)
  have hmap_pull : ∀ q ∈ S, MvPolynomial.map inc (pull q) = q := by
    intro q hq
    ext d
    simp only [pull, map_sum, MvPolynomial.map_monomial, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ q.support
    · rw [Finset.sum_eq_single d]
      · have hc : (q.coeff d).1 ∈ complexify (stageSeq m).K :=
          hm (q.coeff d) (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩)
        simp only [↓reduceIte, hc]
        rfl
      · intro b _ hbd; simp [hbd]
      · intro h; exact absurd hd h
    · rw [Finset.sum_eq_zero]
      · exact congrArg Subtype.val (MvPolynomial.notMem_support_iff.mp hd).symm
      · intro b hb; have hbd : b ≠ d := fun h => hd (h ▸ hb); simp [hbd]
  refine ⟨m, S.image pull, ?_⟩
  ext p
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    have := hmap_pull q hq
    rwa [this]
  · intro hp
    exact ⟨pull p, ⟨p, hp, rfl⟩, hmap_pull p hp⟩

lemma tensor_quot_equiv {L E : Type*} [Field L] [Field E] [Algebra L E] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) L)) :
    Nonempty (E ⊗[L] (MvPolynomial (Fin n) L ⧸ I) ≃ₐ[E]
      (MvPolynomial (Fin n) E ⧸ I.map (MvPolynomial.map (algebraMap L E)))) := by
  have hkey : ∀ p : MvPolynomial (Fin n) L,
      MvPolynomial.algebraTensorAlgEquiv L E ((1 : E) ⊗ₜ[L] p) =
        MvPolynomial.map (algebraMap L E) p := fun p => by
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  have hIJ : I.map (MvPolynomial.map (algebraMap L E)) =
      (I.map (Algebra.TensorProduct.includeRight (R := L) (A := E)
        (B := MvPolynomial (Fin n) L))).map
        ((MvPolynomial.algebraTensorAlgEquiv L E :
          E ⊗[L] MvPolynomial (Fin n) L ≃ₐ[E] MvPolynomial (Fin n) E) :
          E ⊗[L] MvPolynomial (Fin n) L →+* MvPolynomial (Fin n) E) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, ← hkey p]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hp)
    · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro p hp
      show MvPolynomial.algebraTensorAlgEquiv L E ((1 : E) ⊗ₜ[L] p) ∈
        I.map (MvPolynomial.map (algebraMap L E))
      rw [hkey p]
      exact Ideal.mem_map_of_mem _ hp
  exact ⟨(Algebra.TensorProduct.tensorQuotientEquiv (R := L) E (MvPolynomial (Fin n) L) E I).trans
    (Ideal.quotientEquivAlg _ _ (MvPolynomial.algebraTensorAlgEquiv L E) hIJ)⟩

lemma isDomain_descent_aux {L₁ L₂ : Type} [Field L₁] [Field L₂] [Algebra L₁ L₂]
    (Q₁ Q₂ : Type) [CommRing Q₁] [Algebra L₁ Q₁] [CommRing Q₂] [Algebra L₂ Q₂]
    (eT : L₂ ⊗[L₁] Q₁ ≃ₐ[L₂] Q₂) (hdom : IsDomain (Q₂ ⊗[L₂] AlgebraicClosure L₂)) :
    IsDomain (Q₁ ⊗[L₁] AlgebraicClosure L₁) := by
  have h1 : IsDomain (AlgebraicClosure L₂ ⊗[L₂] Q₂) :=
    isDomain_of_ringEquiv'
      (Algebra.TensorProduct.comm L₂ (AlgebraicClosure L₂) Q₂).toRingEquiv hdom
  have h2 : IsDomain (AlgebraicClosure L₂ ⊗[L₂] (L₂ ⊗[L₁] Q₁)) :=
    isDomain_of_ringEquiv' (Algebra.TensorProduct.congr
      (AlgEquiv.refl (R := L₂) (A₁ := AlgebraicClosure L₂)) eT).toRingEquiv h1
  have h3 : IsDomain (AlgebraicClosure L₂ ⊗[L₁] Q₁) :=
    isDomain_of_ringEquiv' (Algebra.TensorProduct.cancelBaseChange L₁ L₂ L₂
      (AlgebraicClosure L₂) Q₁).symm.toRingEquiv h2
  let jE : AlgebraicClosure L₁ →ₐ[L₁] AlgebraicClosure L₂ := IsAlgClosed.lift
  let φ : AlgebraicClosure L₁ ⊗[L₁] Q₁ →ₐ[L₁] AlgebraicClosure L₂ ⊗[L₁] Q₁ :=
    Algebra.TensorProduct.map jE (AlgHom.id L₁ Q₁)
  have hflat := Module.Flat.rTensor_preserves_injective_linearMap (M := Q₁) jE.toLinearMap
    (fun a b h => jE.toRingHom.injective h)
  have hfun : ∀ x, φ x = (jE.toLinearMap.rTensor Q₁) x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul a b => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hφinj : Function.Injective φ := fun x y hxy => hflat (by rw [← hfun, ← hfun, hxy])
  have h4 : IsDomain (AlgebraicClosure L₁ ⊗[L₁] Q₁) :=
    Function.Injective.isDomain φ hφinj
  exact isDomain_of_ringEquiv'
    (Algebra.TensorProduct.comm L₁ Q₁ (AlgebraicClosure L₁)).toRingEquiv h4

lemma isDomain_descent {L₁ L₂ : Type} [Field L₁] [Field L₂] (inc : L₁ →+* L₂)
    {n : ℕ} (S₁ : Set (MvPolynomial (Fin n) L₁))
    (hdom : IsDomain ((MvPolynomial (Fin n) L₂ ⧸
        Ideal.span (MvPolynomial.map inc '' S₁)) ⊗[L₂]
      AlgebraicClosure L₂)) :
    IsDomain ((MvPolynomial (Fin n) L₁ ⧸ Ideal.span S₁) ⊗[L₁] AlgebraicClosure L₁) := by
  letI : Algebra L₁ L₂ := inc.toAlgebra
  have hspan : (Ideal.span S₁).map (MvPolynomial.map (algebraMap L₁ L₂)) =
      Ideal.span (MvPolynomial.map inc '' S₁) := Ideal.map_span _ _
  obtain ⟨eT⟩ := tensor_quot_equiv (L := L₁) (E := L₂) (Ideal.span S₁)
  rw [hspan] at eT
  exact isDomain_descent_aux _ _ eT hdom

theorem isPAC_L_final : IsPAC L_final := by
  intro A _ _ hft hdom
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  let I : Ideal (MvPolynomial (Fin n) L_final) := RingHom.ker f.toRingHom
  have hfg : I.FG := IsNoetherian.noetherian I
  obtain ⟨S, hS⟩ := hfg
  obtain ⟨m, S_m, hSm⟩ := exists_stage_of_finset_mvPolynomial S
  obtain ⟨j, hj⟩ := enumStage_surjective (stageSeq m) ⟨n, S_m⟩
  let k := Nat.pair m j
  have hmk : m ≤ k := by
    have : (Nat.unpair k).1 = m := by simp [k]
    rw [← this]; exact Nat.unpair_left_le k
  let inc_mk : complexify (stageSeq m).K →+* complexify (stageSeq k).K :=
    Subfield.inclusion (complexify_mono (stageSeq_mono hmk))
  let inc_kF : complexify (stageSeq k).K →+* L_final :=
    Subfield.inclusion (complexify_mono (stageSeq_le_K_final k))
  let S_k : Finset (MvPolynomial (Fin n) (complexify (stageSeq k).K)) :=
    S_m.image (MvPolynomial.map inc_mk)
  have hSk_img : S_k.image (MvPolynomial.map inc_kF) = S := by
    rw [← hSm, Finset.image_image]
    congr 1
    ext q
    simp [Function.comp_apply, MvPolynomial.map_map]
    rfl
  have hQ_dom : IsDomain ((MvPolynomial (Fin n) L_final ⧸
      Ideal.span (MvPolynomial.map inc_kF '' (S_k : Set (MvPolynomial (Fin n) (complexify (stageSeq k).K))))) ⊗[L_final]
      AlgebraicClosure L_final) := by
    rw [← Finset.coe_image, hSk_img, hS]
    let eQ : (MvPolynomial (Fin n) L_final ⧸ I) ≃ₐ[L_final] A :=
      Ideal.quotientKerAlgEquivOfSurjective hf
    let e := Algebra.TensorProduct.congr eQ (AlgEquiv.refl (R := L_final) (A₁ := AlgebraicClosure L_final))
    exact e.injective.isDomain e.toRingHom
  have hSk_dom : IsDomain ((MvPolynomial (Fin n) (complexify (stageSeq k).K) ⧸
      Ideal.span (S_k : Set (MvPolynomial (Fin n) (complexify (stageSeq k).K)))) ⊗[complexify (stageSeq k).K]
      AlgebraicClosure (complexify (stageSeq k).K)) :=
    isDomain_descent inc_kF (S_k : Set (MvPolynomial (Fin n) (complexify (stageSeq k).K))) hQ_dom
  have hsol := stageSeq_step_solves m j
  dsimp only at hsol
  rw [hj] at hsol
  obtain ⟨a_k1, ha_k1⟩ := hsol hSk_dom
  let a : Fin n → L_final := fun i =>
    Subfield.inclusion (complexify_mono (stageSeq_le_K_final (k + 1))) (a_k1 i)
  have ha_S : ∀ p ∈ S, MvPolynomial.aeval a p = 0 := by
    intro p hp
    rw [← hSk_img] at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hzero := ha_k1 q hq
    apply Subtype.ext
    have hval : ∀ r : MvPolynomial (Fin n) (complexify (stageSeq k).K),
        (MvPolynomial.aeval a (MvPolynomial.map inc_kF r)).1 =
        (MvPolynomial.aeval a_k1
          (MvPolynomial.map (Subfield.inclusion (complexify_mono (stageSeq_mono (Nat.le_succ k)))) r)).1 := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c => simp only [MvPolynomial.map_C, MvPolynomial.aeval_C]; rfl
      | add p₁ p₂ h₁ h₂ =>
        rw [map_add, map_add, map_add, map_add, Subfield.coe_add, Subfield.coe_add, h₁, h₂]
      | mul_X p₁ i h₁ =>
        rw [map_mul, map_mul, map_mul, map_mul, Subfield.coe_mul, Subfield.coe_mul, h₁]
        simp [a]; left; rfl
    rw [hval q, hzero]
    rfl
  have ha_I : ∀ p ∈ I, MvPolynomial.aeval a p = 0 := by
    rw [← hS]
    intro p hp
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
      (fun r _ _ h₁ => by simp only [smul_eq_mul, map_mul, h₁, mul_zero]) hp
    exact ha_S
  let eQ : (MvPolynomial (Fin n) L_final ⧸ I) ≃ₐ[L_final] A :=
    Ideal.quotientKerAlgEquivOfSurjective hf
  let g : (MvPolynomial (Fin n) L_final ⧸ I) →ₐ[L_final] L_final :=
    Ideal.Quotient.liftₐ I (MvPolynomial.aeval a) ha_I
  exact ⟨g.comp eQ.symm.toAlgHom⟩

end

end OMA.P_mo_137841

theorem OMA.solution : type_of% @OMA.S_mo_137841.main := by
  exact ⟨OMA.P_mo_137841.K_final, OMA.P_mo_137841.L_final,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    OMA.P_mo_137841.complexify_finite OMA.P_mo_137841.K_final,
    OMA.P_mo_137841.isPAC_L_final,
    OMA.P_mo_137841.not_isAlgClosed_complexify OMA.P_mo_137841.no_sqrt_two_K_final⟩
