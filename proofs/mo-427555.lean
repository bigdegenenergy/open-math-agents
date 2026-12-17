import OMAStatements.S_mo_427555
import Mathlib

open OMA.S_mo_427555

namespace OMA.P_mo_427555

open scoped RestrictedProduct TensorProduct

section General

variable {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
  (S : ι → Type*) [∀ i, SetLike (S i) (F i)] [∀ i, SubringClass (S i) (F i)] (O : ∀ i, S i)

noncomputable def ind (s : Set ι) : Πʳ i, [F i, O i] :=
  ⟨fun i => @ite _ (i ∈ s) (Classical.propDecidable _) 1 0, Filter.Eventually.of_forall fun i => by
    dsimp only
    split_ifs
    · exact one_mem _
    · exact zero_mem _⟩

lemma ind_apply (s : Set ι) (i : ι) :
    ind F S O s i = @ite _ (i ∈ s) (Classical.propDecidable _) 1 0 := rfl

lemma ind_idem (s : Set ι) : IsIdempotentElem (ind F S O s) := by
  apply RestrictedProduct.ext
  intro i
  rw [RestrictedProduct.mul_apply]
  by_cases h : i ∈ s <;> simp [ind_apply, h]

noncomputable def isoIdem : Set ι ≃o {e : Πʳ i, [F i, O i] // IsIdempotentElem e} where
  toFun s := ⟨ind F S O s, ind_idem F S O s⟩
  invFun e := {i | e.1 i = 1}
  left_inv s := Set.ext fun i => by
    by_cases h : i ∈ s <;> simp [ind_apply, h]
  right_inv e := by
    apply Subtype.ext
    apply RestrictedProduct.ext
    intro i
    have h2 : e.1 i * e.1 i = e.1 i := by rw [← RestrictedProduct.mul_apply, e.2.eq]
    by_cases h : e.1 i = 1
    · simp [ind_apply, h]
    · have h3 : e.1 i * (e.1 i - 1) = 0 := by rw [mul_sub, h2, mul_one, sub_self]
      rcases mul_eq_zero.1 h3 with h4 | h4
      · simp [ind_apply, h, h4]
      · exact absurd (sub_eq_zero.1 h4) h
  map_rel_iff' {s t} := by
    show ind F S O s * ind F S O t = ind F S O s ↔ s ⊆ t
    constructor
    · intro h i hi
      have h5 := congrArg (fun x => x i) h
      simp only [RestrictedProduct.mul_apply] at h5
      by_contra hti
      simp [ind_apply, hi, hti] at h5
    · intro h
      apply RestrictedProduct.ext
      intro i
      rw [RestrictedProduct.mul_apply]
      by_cases hi : i ∈ s
      · simp [ind_apply, hi, h hi]
      · simp [ind_apply, hi]

end General

section Rank

universe u

lemma finrank_one_of {B : Type u} [CommRing B] [Nontrivial B] {P Q : Type*} [AddCommGroup P]
    [Module B P] [AddCommGroup Q] [Module B Q] [Subsingleton Q] (eP : P ≃ₗ[B] B) {n : ℕ}
    (E : (P × (Q × Q)) ≃ₗ[B] (Fin n → B)) : n = 1 := by
  let G : (P × (Q × Q)) ≃ₗ[B] P :=
    { LinearMap.fst B P (Q × Q) with
      invFun := fun p => (p, 0)
      left_inv := fun x => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun p => rfl }
  have h1 := (E.symm.trans (G.trans eP)).finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_self] at h1
  exact h1

lemma finrank_two_of {B : Type u} [CommRing B] [Nontrivial B] {P Q : Type*} [AddCommGroup P]
    [Module B P] [AddCommGroup Q] [Module B Q] [Subsingleton P] (eQ : Q ≃ₗ[B] B) {n : ℕ}
    (E : (P × (Q × Q)) ≃ₗ[B] (Fin n → B)) : n = 2 := by
  let G : (P × (Q × Q)) ≃ₗ[B] (Q × Q) :=
    { LinearMap.snd B P (Q × Q) with
      invFun := fun q => (0, q)
      left_inv := fun x => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun q => rfl }
  have h1 := (E.symm.trans (G.trans (eQ.prodCongr eQ))).finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_self] at h1
  exact h1

noncomputable def bcEquiv {A : Type u} [CommRing A] (e : A) {n : ℕ}
    (φ : SplitCover e ≃ₗ[A] (Fin n → A)) (B : Type u) [CommRing B] [Algebra A B] :
    ((B ⧸ (Ideal.span ({1 - e} : Set A)).map (algebraMap A B)) ×
      ((B ⧸ (Ideal.span ({e} : Set A)).map (algebraMap A B)) ×
        (B ⧸ (Ideal.span ({e} : Set A)).map (algebraMap A B)))) ≃ₗ[B] (Fin n → B) :=
  ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B
      (Ideal.span ({1 - e} : Set A))).toLinearEquiv.prodCongr
      ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B
        (Ideal.span ({e} : Set A))).toLinearEquiv.prodCongr
        (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B
          (Ideal.span ({e} : Set A))).toLinearEquiv)) ≪≫ₗ
    (LinearEquiv.refl B _).prodCongr (TensorProduct.prodRight A B B _ _).symm ≪≫ₗ
    (TensorProduct.prodRight A B B _ _).symm ≪≫ₗ
    LinearEquiv.baseChange A B _ _ φ ≪≫ₗ
    TensorProduct.piScalarRight A B B (Fin n)

lemma splitCover_isEmpty {A : Type u} [CommRing A] (e : A) (he : IsIdempotentElem e)
    (h0 : e ≠ 0) (h1 : e ≠ 1) (n : ℕ) : IsEmpty (SplitCover e ≃ₗ[A] (Fin n → A)) := by
  refine ⟨fun φ => ?_⟩
  have hunit : ∀ u : A, IsIdempotentElem u → IsUnit u → u = 1 := fun u hu hU =>
    hU.mul_left_cancel (by rw [hu.eq, mul_one])
  have hne1 : Ideal.span ({1 - e} : Set A) ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hU
    have := hunit _ he.one_sub hU
    exact h0 (by linear_combination -this)
  have hne2 : Ideal.span ({e} : Set A) ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact fun hU => h1 (hunit _ he hU)
  haveI : Nontrivial (A ⧸ Ideal.span ({1 - e} : Set A)) := Ideal.Quotient.nontrivial_iff.2 hne1
  haveI : Nontrivial (A ⧸ Ideal.span ({e} : Set A)) := Ideal.Quotient.nontrivial_iff.2 hne2
  have hn1 : n = 1 := by
    have E := bcEquiv e φ (A ⧸ Ideal.span ({1 - e} : Set A))
    rw [Ideal.Quotient.algebraMap_eq] at E
    have hbot : (Ideal.span ({1 - e} : Set A)).map (Ideal.Quotient.mk (Ideal.span ({1 - e} : Set A)))
        = ⊥ := Ideal.map_quotient_self _
    have htop : (Ideal.span ({e} : Set A)).map (Ideal.Quotient.mk (Ideal.span ({1 - e} : Set A)))
        = ⊤ := by
      rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
      have : Ideal.Quotient.mk (Ideal.span ({1 - e} : Set A)) e = 1 := by
        rw [← map_one (Ideal.Quotient.mk (Ideal.span ({1 - e} : Set A))), Ideal.Quotient.eq]
        exact Ideal.mem_span_singleton.2 ⟨-1, by ring⟩
      rw [this]
      exact isUnit_one
    haveI : Subsingleton ((A ⧸ Ideal.span ({1 - e} : Set A)) ⧸
        (Ideal.span ({e} : Set A)).map (Ideal.Quotient.mk (Ideal.span ({1 - e} : Set A)))) :=
      Ideal.Quotient.subsingleton_iff.2 htop
    exact finrank_one_of (Submodule.quotEquivOfEqBot _ hbot) E
  have hn2 : n = 2 := by
    have E := bcEquiv e φ (A ⧸ Ideal.span ({e} : Set A))
    rw [Ideal.Quotient.algebraMap_eq] at E
    have hbot : (Ideal.span ({e} : Set A)).map (Ideal.Quotient.mk (Ideal.span ({e} : Set A)))
        = ⊥ := Ideal.map_quotient_self _
    have htop : (Ideal.span ({1 - e} : Set A)).map (Ideal.Quotient.mk (Ideal.span ({e} : Set A)))
        = ⊤ := by
      rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
      have h5 : Ideal.Quotient.mk (Ideal.span ({e} : Set A)) e = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self e)
      rw [map_sub, map_one, h5, sub_zero]
      exact isUnit_one
    haveI : Subsingleton ((A ⧸ Ideal.span ({e} : Set A)) ⧸
        (Ideal.span ({1 - e} : Set A)).map (Ideal.Quotient.mk (Ideal.span ({e} : Set A)))) :=
      Ideal.Quotient.subsingleton_iff.2 htop
    exact finrank_two_of (Submodule.quotEquivOfEqBot _ hbot) E
  omega

end Rank

theorem part1 : ∀ {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
        (S : ι → Type*) [∀ i, SetLike (S i) (F i)] [∀ i, SubringClass (S i) (F i)]
        (O : ∀ i, S i),
        let A := Πʳ i, [F i, O i]
        Nonempty (Set ι ≃o TopologicalSpace.Clopens (PrimeSpectrum A)) ∧
        (Nontrivial ι → ¬ PreconnectedSpace (PrimeSpectrum A)) ∧
        (∀ v : ι,
          let ev : A →+* F v := RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) v
          Function.Surjective ev ∧
          (RingHom.ker ev).IsMaximal ∧
          Nonempty (A ⧸ RingHom.ker ev ≃+* F v) ∧
          ∃ hp : (RingHom.ker ev).IsPrime,
            IsClopen ({(⟨RingHom.ker ev, hp⟩ : PrimeSpectrum A)} : Set (PrimeSpectrum A))) ∧
        (Nontrivial ι →
          ∃ e : A, IsIdempotentElem e ∧
            ∀ n : ℕ, IsEmpty (SplitCover e ≃ₗ[A] (Fin n → A))) := by
  intro ι F _ S _ _ O A
  let f : Set ι ≃o TopologicalSpace.Clopens (PrimeSpectrum A) :=
    (isoIdem F S O).trans (PrimeSpectrum.isIdempotentElemEquivClopens (R := A))
  refine ⟨⟨f⟩, ?_, ?_, ?_⟩
  · intro hnt hpc
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    have hcl := (f {i}).isClopen
    rcases isClopen_iff.1 hcl with h | h
    · have h6 : f {i} = f ⊥ := by
        rw [f.map_bot]
        exact TopologicalSpace.Clopens.ext (by simpa using h)
      have h7 := f.injective h6
      simp at h7
    · have h6 : f {i} = f ⊤ := by
        rw [f.map_top]
        exact TopologicalSpace.Clopens.ext (by simpa using h)
      have h7 := f.injective h6
      have hj : j ∈ ({i} : Set ι) := by rw [h7]; exact Set.mem_univ j
      exact hij (Set.mem_singleton_iff.1 hj).symm
  · intro v ev
    have hsurj : Function.Surjective ev := by
      classical
      intro y
      exact ⟨RestrictedProduct.single O v y, RestrictedProduct.single_eq_same O v y⟩
    have hmax : (RingHom.ker ev).IsMaximal := RingHom.ker_isMaximal_of_surjective ev hsurj
    refine ⟨hsurj, hmax, ⟨RingHom.quotientKerEquivOfSurjective hsurj⟩, hmax.isPrime, ?_⟩
    constructor
    · exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hmax
    · have hset : ({(⟨RingHom.ker ev, hmax.isPrime⟩ : PrimeSpectrum A)} : Set (PrimeSpectrum A)) =
          (PrimeSpectrum.basicOpen (ind F S O {v}) : Set (PrimeSpectrum A)) := by
        ext q
        simp only [Set.mem_singleton_iff, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
        constructor
        · rintro rfl
          rw [RingHom.mem_ker]
          change ¬ (ind F S O {v}) v = 0
          simp [ind_apply]
        · intro hq
          have hle : RingHom.ker ev ≤ q.asIdeal := by
            intro x hx
            have hxv : x v = 0 := by
              rw [RingHom.mem_ker] at hx
              exact hx
            have h0 : x * ind F S O {v} = 0 := by
              apply RestrictedProduct.ext
              intro i
              rw [RestrictedProduct.mul_apply, RestrictedProduct.zero_apply]
              by_cases hi : i = v
              · subst hi
                simp [hxv]
              · simp [ind_apply, hi]
            have h8 : x * ind F S O {v} ∈ q.asIdeal := h0 ▸ q.asIdeal.zero_mem
            exact (q.isPrime.mem_or_mem h8).resolve_right hq
          have h9 := hmax.eq_of_le q.isPrime.ne_top hle
          exact PrimeSpectrum.ext h9.symm
      rw [hset]
      exact (PrimeSpectrum.basicOpen _).isOpen
  · intro hnt
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    refine ⟨ind F S O {i}, ind_idem F S O {i}, fun n => splitCover_isEmpty _ (ind_idem F S O {i})
      ?_ ?_ n⟩
    · intro h
      have h5 := congrArg (fun x => x i) h
      simp [ind_apply] at h5
    · intro h
      have h5 := congrArg (fun x => x j) h
      simp [ind_apply, hij.symm] at h5

end OMA.P_mo_427555

theorem OMA.solution : type_of% @OMA.S_mo_427555.main := by
  refine ⟨fun F _ S _ _ O => OMA.P_mo_427555.part1 F S O, ?_⟩
  intro R _ _ K _ _ _
  exact OMA.P_mo_427555.part1 (fun v : IsDedekindDomain.HeightOneSpectrum R => v.adicCompletion K)
    _ (fun v : IsDedekindDomain.HeightOneSpectrum R => v.adicCompletionIntegers K)
