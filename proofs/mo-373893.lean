import OMAStatements.S_mo_373893

open OMA.S_mo_373893 MvPolynomial

namespace OMA.P_mo_373893

lemma multichoose_mono_left {a b d : ℕ} (h : a ≤ b) : a.multichoose d ≤ b.multichoose d := by
  induction d with
  | zero => simp
  | succ d _ =>
    rw [Nat.multichoose_eq, Nat.multichoose_eq]
    exact Nat.choose_le_choose _ (by omega)

lemma finrank_homogeneousSubmodule {k : Type*} [Field k] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (d : ℕ) :
    Module.finrank k (homogeneousSubmodule σ k d) = (Fintype.card σ).multichoose d := by
  have h1 : homogeneousSubmodule σ k d =
      AddMonoidAlgebra.supported k k {m : σ →₀ ℕ | m.degree = d} :=
    homogeneousSubmodule_eq_finsupp_supported σ k d
  rw [h1]
  let e1 : AddMonoidAlgebra.supported k k {m : σ →₀ ℕ | m.degree = d} ≃ₗ[k]
      ({m : σ →₀ ℕ // m.degree = d} →₀ k) :=
    AddMonoidAlgebra.supportedEquivFinsupp {m : σ →₀ ℕ | m.degree = d}
  rw [e1.finrank_eq]
  let e2 : Sym σ d ≃ {m : σ →₀ ℕ // m.degree = d} :=
    { toFun := fun s => ⟨Multiset.toFinsupp s.1, by
        have hdeg : (Multiset.toFinsupp s.1).toMultiset.card = (Multiset.toFinsupp s.1).degree :=
          Finsupp.card_toMultiset (Multiset.toFinsupp s.1)
        simpa [s.2] using hdeg.symm⟩
      invFun := fun m => ⟨m.1.toMultiset, by
        rw [Finsupp.card_toMultiset]
        exact m.2⟩
      left_inv := fun s => by ext; simp
      right_inv := fun m => by ext; simp }
  letI : Fintype {m : σ →₀ ℕ // m.degree = d} := Fintype.ofEquiv (Sym σ d) e2
  rw [Module.finrank_finsupp_self, Fintype.card_congr e2.symm, Sym.card_sym_eq_multichoose]

lemma height_eq_card_of_isMaximal (K : Type*) [Field K] :
    ∀ (m : ℕ) (M : Ideal (MvPolynomial (Fin m) K)) [M.IsMaximal], M.height = m
  | 0, M, hM => by
    have e : MvPolynomial (Fin 0) K ≃+* K := MvPolynomial.isEmptyRingEquiv K (Fin 0)
    have hM' : (M.map e.toRingHom).IsMaximal := Ideal.map_isMaximal_of_equiv e
    have hbot : M.map e.toRingHom = ⊥ :=
      (Ideal.bot_isMaximal.eq_of_le hM'.ne_top bot_le).symm
    have h1 : (M.map e.toRingHom).height = M.height := RingEquiv.height_map e M
    rw [← h1, hbot]
    simp
  | m + 1, M, hM => by
    let e := (MvPolynomial.finSuccEquiv K m).toRingEquiv
    let P : Ideal (Polynomial (MvPolynomial (Fin m) K)) := M.map e.toRingHom
    have hP : P.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have hht : P.height = M.height := RingEquiv.height_map e M
    let q : Ideal (MvPolynomial (Fin m) K) := P.comap Polynomial.C
    have hq : q.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
    have hlo : P.LiesOver q := ⟨rfl⟩
    have hstep : P.height = q.height + 1 := Polynomial.height_eq_height_add_one q P
    have hih : q.height = m := height_eq_card_of_isMaximal K m q
    rw [← hht, hstep, hih]
    norm_cast

lemma exists_transcendence_finset {k : Type*} [Field k] {N : ℕ}
    (p : Ideal (MvPolynomial (Fin N) k)) [p.IsPrime] :
    ∃ S : Finset (Fin N),
      IsTranscendenceBasis k (fun i : S => Ideal.Quotient.mk p (X i.1)) := by
  let x : Fin N → MvPolynomial (Fin N) k ⧸ p := fun i => Ideal.Quotient.mk p (X i)
  have htop : Algebra.adjoin k (Set.range x) = ⊤ := by
    rw [eq_top_iff]
    intro a ha_top
    clear ha_top
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mkₐ k p f ∈ Algebra.adjoin k (Set.range x)
    induction f using MvPolynomial.induction_on with
    | C c =>
      change Ideal.Quotient.mkₐ k p (algebraMap k _ c) ∈ Algebra.adjoin k (Set.range x)
      rw [AlgHom.commutes]
      exact Subalgebra.algebraMap_mem _ c
    | add f₁ f₂ hf₁ hf₂ =>
      rw [map_add]
      exact Subalgebra.add_mem _ hf₁ hf₂
    | mul_X f i hf =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hf (Algebra.subset_adjoin ⟨i, rfl⟩)
  have halg_top : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) (MvPolynomial (Fin N) k ⧸ p) := by
    constructor
    intro a
    have ha : a ∈ Algebra.adjoin k (Set.range x) := htop.symm ▸ trivial
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin k (Set.range x))
  obtain ⟨t, ht_sub, ht_basis⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range x)
  have ht_fin : t.Finite := (Set.finite_range x).subset ht_sub
  let chooseIdx : t → Fin N := fun a => Classical.choose (ht_sub a.2)
  have hchoose : ∀ a : t, x (chooseIdx a) = a.1 := fun a => Classical.choose_spec (ht_sub a.2)
  have hinj : Function.Injective chooseIdx := by
    intro a b hab
    ext
    rw [← hchoose a, ← hchoose b, hab]
  let S : Finset (Fin N) :=
    ht_fin.toFinset.attach.image (fun a => chooseIdx ⟨a.1, ht_fin.mem_toFinset.mp a.2⟩)
  have hmemS : ∀ i : Fin N, i ∈ S ↔ ∃ a : t, chooseIdx a = i := by
    intro i
    simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ht_fin.mem_toFinset.mp ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ht_fin.mem_toFinset.mpr ha, rfl⟩
  let eSt : t ≃ S :=
    { toFun := fun a => ⟨chooseIdx a, (hmemS _).mpr ⟨a, rfl⟩⟩
      invFun := fun i => Classical.choose ((hmemS i.1).mp i.2)
      left_inv := fun a =>
        hinj (Classical.choose_spec ((hmemS (chooseIdx a)).mp ((hmemS _).mpr ⟨a, rfl⟩)))
      right_inv := fun i => Subtype.ext (Classical.choose_spec ((hmemS i.1).mp i.2)) }
  have hxeSt : (fun i : S => x i.1) ∘ eSt = ((↑) : t → MvPolynomial (Fin N) k ⧸ p) := by
    ext a
    exact hchoose a
  refine ⟨S, ?_⟩
  have h1 := ht_basis.comp_equiv eSt.symm
  convert h1 using 1
  ext i
  have h2 := congrFun hxeSt (eSt.symm i)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at h2
  exact h2

lemma height_eq_card_of_fractionRing_algebraic {σ : Type*} [Fintype σ] {B K : Type*}
    [CommRing B] [IsDomain B] [Field K] [Algebra B K] [IsFractionRing B K]
    (p₁ : Ideal (MvPolynomial σ B)) [p₁.IsPrime]
    (hdisjM : Disjoint
      (((nonZeroDivisors B).map (C : B →+* MvPolynomial σ B)) : Set (MvPolynomial σ B))
      (p₁ : Set (MvPolynomial σ B)))
    (hX_alg : ∀ j : σ, ∃ Q : Polynomial B, Q ≠ 0 ∧
      Polynomial.eval₂ (C : B →+* MvPolynomial σ B) (X j) Q ∈ p₁) :
    p₁.height = (Fintype.card σ : ℕ) := by
  letI : Algebra (MvPolynomial σ B) (MvPolynomial σ K) := MvPolynomial.algebraMvPolynomial
  have : IsLocalization ((nonZeroDivisors B).map (C : B →+* MvPolynomial σ B))
      (MvPolynomial σ K) := MvPolynomial.isLocalization (nonZeroDivisors B) K
  let p₂ : Ideal (MvPolynomial σ K) := p₁.map (algebraMap (MvPolynomial σ B) (MvPolynomial σ K))
  have hp₂_prime : p₂.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint ((nonZeroDivisors B).map C) (MvPolynomial σ K) p₁
      ‹p₁.IsPrime› hdisjM
  have hp₂_ht : p₂.height = p₁.height :=
    IsLocalization.height_map_of_disjoint ((nonZeroDivisors B).map C) p₁ hdisjM
  have hp₂_max : p₂.IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have hX_int : ∀ j : σ, IsIntegral K (Ideal.Quotient.mk p₂ (X j)) := by
      intro j
      apply IsAlgebraic.isIntegral
      obtain ⟨Q, hQ0, hrB_mem⟩ := hX_alg j
      let QK : Polynomial K := Q.map (algebraMap B K)
      have hQK0 : QK ≠ 0 := by
        intro hQK
        apply hQ0
        refine Polynomial.ext fun n => ?_
        have := congrArg (fun q => Polynomial.coeff q n) hQK
        simp only [QK, Polynomial.coeff_map, Polynomial.coeff_zero] at this
        exact IsFractionRing.injective B K (by simpa using this)
      refine ⟨QK, hQK0, ?_⟩
      have hrK_mem : MvPolynomial.map (algebraMap B K)
          (Polynomial.eval₂ (C : B →+* MvPolynomial σ B) (X j) Q) ∈ p₂ :=
        Ideal.mem_map_of_mem _ hrB_mem
      have hrK_eq : Polynomial.aeval (Ideal.Quotient.mk p₂ (X j)) QK =
          Ideal.Quotient.mk p₂ (MvPolynomial.map (algebraMap B K)
            (Polynomial.eval₂ (C : B →+* MvPolynomial σ B) (X j) Q)) := by
        simp only [Polynomial.aeval_def, QK, Polynomial.eval₂_map, Polynomial.hom_eval₂]
        congr 1
        · refine RingHom.ext fun b => ?_
          simp only [RingHom.comp_apply, MvPolynomial.map_C]
          rfl
        · simp [MvPolynomial.map_X]
      rw [hrK_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact hrK_mem
    have : Algebra.IsIntegral K (MvPolynomial σ K ⧸ p₂) := by
      rw [Algebra.isIntegral_def]
      intro a
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      induction f using MvPolynomial.induction_on with
      | C c =>
        exact isIntegral_algebraMap
      | add f₁ f₂ hf₁ hf₂ =>
        rw [map_add]
        exact hf₁.add hf₂
      | mul_X f j hf =>
        rw [map_mul]
        exact hf.mul (hX_int j)
    exact isField_of_isIntegral_of_isField' (Field.toIsField K)
  let e_fin : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let e₃ := (MvPolynomial.renameEquiv K e_fin).toRingEquiv
  let p₃ : Ideal (MvPolynomial (Fin (Fintype.card σ)) K) := p₂.map e₃.toRingHom
  have : p₃.IsMaximal := Ideal.map_isMaximal_of_equiv e₃
  have hp₃_ht : p₃.height = p₂.height := RingEquiv.height_map e₃ p₂
  have hcard : p₃.height = (Fintype.card σ : ℕ) := height_eq_card_of_isMaximal K (Fintype.card σ) p₃
  rw [← hp₂_ht, ← hp₃_ht, hcard]

lemma exists_disjoint_finset_of_isPrime {k : Type*} [Field k] {N : ℕ}
    (p : Ideal (MvPolynomial (Fin N) k)) [p.IsPrime] :
    ∃ S : Finset (Fin N), ((N - S.card : ℕ) : ℕ∞) ≤ p.height ∧
      ∀ g : MvPolynomial S k, MvPolynomial.rename (Subtype.val : S → Fin N) g ∈ p → g = 0 := by
  obtain ⟨S, hS_basis⟩ := exists_transcendence_finset p
  have hS_indep : AlgebraicIndependent k (fun i : S => Ideal.Quotient.mk p (X i.1)) := hS_basis.1
  have hcomp : MvPolynomial.aeval (fun i : S => Ideal.Quotient.mk p (X i.1)) =
      (Ideal.Quotient.mkₐ k p).comp (MvPolynomial.rename (Subtype.val : S → Fin N)) := by
    ext i
    simp
  have hdisj_fn : ∀ g : MvPolynomial S k,
      MvPolynomial.rename (Subtype.val : S → Fin N) g ∈ p → g = 0 := by
    intro g hg
    have h0 : MvPolynomial.aeval (fun i : S => Ideal.Quotient.mk p (X i.1)) g = 0 := by
      rw [hcomp, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hg
    exact hS_indep (by simpa [map_zero] using h0)
  refine ⟨S, ?_, hdisj_fn⟩
  let σ := {i : Fin N // i ∉ S}
  let B := MvPolynomial S k
  let e_idx : Fin N ≃ σ ⊕ S := (Equiv.sumCompl (· ∈ S)).symm.trans (Equiv.sumComm S σ)
  let e1 : MvPolynomial (Fin N) k ≃ₐ[k] MvPolynomial (σ ⊕ S) k :=
    MvPolynomial.renameEquiv k e_idx
  let e2 : MvPolynomial (σ ⊕ S) k ≃ₐ[k] MvPolynomial σ B :=
    MvPolynomial.sumAlgEquiv k σ S
  let e : MvPolynomial (Fin N) k ≃ₐ[k] MvPolynomial σ B := e1.trans e2
  have he_symm_C : ∀ b : B, e.symm (C b) = MvPolynomial.rename (Subtype.val : S → Fin N) b := by
    intro b
    induction b using MvPolynomial.induction_on with
    | C c =>
      change e1.symm (e2.symm (C (C c))) = MvPolynomial.rename (Subtype.val : S → Fin N) (C c)
      rw [MvPolynomial.sumAlgEquiv_symm_C_C]
      simp [e1]
    | add b₁ b₂ hb₁ hb₂ =>
      simp [map_add, hb₁, hb₂]
    | mul_X b i hb =>
      simp only [map_mul, hb, MvPolynomial.rename_X]
      congr 1
      change e1.symm (e2.symm (C (X i))) = X i.1
      rw [MvPolynomial.sumAlgEquiv_symm_C_X]
      simp [e1, e_idx]
      rfl
  have he_symm_X : ∀ j : σ, e.symm (X j) = X j.1 := by
    intro j
    change e1.symm (e2.symm (X j)) = X j.1
    rw [MvPolynomial.sumAlgEquiv_symm_X]
    simp [e1, e_idx]
    rfl
  let p₁ : Ideal (MvPolynomial σ B) := p.map e.toRingHom
  have hp₁_prime : p₁.IsPrime := Ideal.map_isPrime_of_equiv e.toRingEquiv
  have hp₁_ht : p₁.height = p.height := RingEquiv.height_map e.toRingEquiv p
  have hdisjM : Disjoint
      (((nonZeroDivisors B).map (C : B →+* MvPolynomial σ B)) : Set (MvPolynomial σ B))
      (p₁ : Set (MvPolynomial σ B)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨b, hb, rfl⟩ hmem
    have hmem' : e.symm (C b) ∈ p := by
      obtain ⟨y, hy, hy'⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp hmem
      change e y = C b at hy'
      rw [← hy', AlgEquiv.symm_apply_apply]
      exact hy
    rw [he_symm_C] at hmem'
    exact nonZeroDivisors.ne_zero hb (hdisj_fn b hmem')
  have hX_alg : ∀ j : σ, ∃ Q : Polynomial B, Q ≠ 0 ∧
      Polynomial.eval₂ (C : B →+* MvPolynomial σ B) (X j) Q ∈ p₁ := by
    intro j
    have hS_alg : Algebra.IsAlgebraic
        (Algebra.adjoin k (Set.range (fun i : S => Ideal.Quotient.mk p (X i.1))))
        (MvPolynomial (Fin N) k ⧸ p) :=
      (isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mp hS_basis).2
    obtain ⟨P, hP0, hPev⟩ := hS_alg.isAlgebraic (Ideal.Quotient.mk p (X j.1))
    let T := Algebra.adjoin k (Set.range (fun i : S => Ideal.Quotient.mk p (X i.1)))
    have hrange : (MvPolynomial.aeval (fun i : S => Ideal.Quotient.mk p (X i.1))).range = T := by
      apply le_antisymm
      · rintro _ ⟨b, rfl⟩
        induction b using MvPolynomial.induction_on with
        | C c =>
          simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C]
          exact Subalgebra.algebraMap_mem T c
        | add b₁ b₂ hb₁ hb₂ =>
          rw [map_add]
          exact Subalgebra.add_mem T hb₁ hb₂
        | mul_X b i hb =>
          rw [map_mul]
          simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
          exact Subalgebra.mul_mem T hb (Algebra.subset_adjoin ⟨i, rfl⟩)
      · rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact ⟨X i, MvPolynomial.aeval_X _ i⟩
    let eB : B ≃ₐ[k] T :=
      (AlgEquiv.ofInjective (MvPolynomial.aeval (fun i : S => Ideal.Quotient.mk p (X i.1)))
        hS_indep).trans (Subalgebra.equivOfEq _ _ hrange)
    let Q : Polynomial B := P.map eB.symm.toRingHom
    have hQ0 : Q ≠ 0 := by
      intro hQ
      apply hP0
      refine Polynomial.ext fun n => ?_
      have := congrArg (fun q => Polynomial.coeff q n) hQ
      simp only [Q, Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact eB.symm.injective (by simpa using this)
    refine ⟨Q, hQ0, ?_⟩
    have hmem_p : e.symm (Polynomial.eval₂ (C : B →+* MvPolynomial σ B) (X j) Q) ∈ p := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      let φ : MvPolynomial σ B →+* MvPolynomial (Fin N) k ⧸ p :=
        ((Ideal.Quotient.mkₐ k p).comp e.symm.toAlgHom).toRingHom
      change φ (Polynomial.eval₂ C (X j) Q) = 0
      rw [Polynomial.hom_eval₂]
      have hφC : φ.comp C = (algebraMap T (MvPolynomial (Fin N) k ⧸ p)).comp eB.toRingHom := by
        refine RingHom.ext fun b => ?_
        change Ideal.Quotient.mk p (e.symm (C b)) = (eB b).1
        rw [he_symm_C]
        have h1 : (eB b).1 = MvPolynomial.aeval (fun i : S => Ideal.Quotient.mk p (X i.1)) b := rfl
        rw [h1, hcomp]
        rfl
      have hφX : φ (X j) = Ideal.Quotient.mk p (X j.1) := by
        change Ideal.Quotient.mk p (e.symm (X j)) = Ideal.Quotient.mk p (X j.1)
        rw [he_symm_X]
      rw [hφC, hφX]
      have hQmap : Polynomial.eval₂
          ((algebraMap T (MvPolynomial (Fin N) k ⧸ p)).comp eB.toRingHom)
          (Ideal.Quotient.mk p (X j.1)) Q =
          Polynomial.eval₂ (algebraMap T (MvPolynomial (Fin N) k ⧸ p))
            (Ideal.Quotient.mk p (X j.1)) P := by
        simp only [Q, Polynomial.eval₂_map]
        congr 1
        refine RingHom.ext fun y => ?_
        simp
      rw [hQmap]
      exact hPev
    have : e (e.symm (Polynomial.eval₂ (C : B →+* MvPolynomial σ B) (X j) Q)) ∈ p₁ :=
      Ideal.mem_map_of_mem e.toRingHom hmem_p
    simpa using this
  have hht := height_eq_card_of_fractionRing_algebraic (K := FractionRing B) p₁ hdisjM hX_alg
  have hcard : Fintype.card σ = N - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  rw [← hp₁_ht, hht, hcard]

lemma part1 (k : Type) [Field k] (N r : ℕ) (hr : r ≤ N)
    (f : Fin r → MvPolynomial (Fin N) k) (p : Ideal (MvPolynomial (Fin N) k))
    (hp : p ∈ (Ideal.span (Set.range f)).minimalPrimes) (d : ℕ) :
    Module.finrank k (idealPiece (Ideal.span (Set.range f)) d) ≤
      Module.finrank k (idealPiece p d) ∧
    Module.finrank k (idealPiece p d) ≤ N.multichoose d - (N - r).multichoose d := by
  have hp_prime : p.IsPrime := hp.1.1
  have hIp : Ideal.span (Set.range f) ≤ p := hp.1.2
  have hhom_fin : Module.Finite k (homogeneousSubmodule (Fin N) k d) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin N) k d)
  have hpiece_le : idealPiece p d ≤ homogeneousSubmodule (Fin N) k d := inf_le_right
  have hpiece_fin : Module.Finite k (idealPiece p d) := by
    let incl : idealPiece p d →ₗ[k] homogeneousSubmodule (Fin N) k d :=
      Submodule.inclusion hpiece_le
    exact Module.Finite.of_injective incl (Submodule.inclusion_injective hpiece_le)
  constructor
  · exact Submodule.finrank_mono (inf_le_inf_right _ (by exact hIp))
  · have hht : p.height ≤ r := by
      classical
      let fs : Finset (MvPolynomial (Fin N) k) := Finset.univ.image f
      have hspan : Ideal.span (Set.range f) = Ideal.span (fs : Set (MvPolynomial (Fin N) k)) := by
        simp [fs]
      have hp' : p ∈ (Ideal.span (fs : Set (MvPolynomial (Fin N) k))).minimalPrimes := by
        rwa [← hspan]
      have h1 : p.height ≤ fs.card :=
        Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp'
      have h2 : fs.card ≤ r := by
        calc fs.card ≤ Finset.univ.card := Finset.card_image_le
          _ = r := Fintype.card_fin r
      exact h1.trans (by exact_mod_cast h2)
    obtain ⟨S, hS_ht, hS_disj⟩ := exists_disjoint_finset_of_isPrime p
    have hNS_le : N - S.card ≤ r := by
      have : ((N - S.card : ℕ) : ℕ∞) ≤ (r : ℕ∞) := hS_ht.trans hht
      exact Nat.cast_le.mp this
    have hNr_le : N - r ≤ S.card := by omega
    let ren : MvPolynomial S k →ₗ[k] MvPolynomial (Fin N) k :=
      (MvPolynomial.rename (Subtype.val : S → Fin N)).toLinearMap
    let V : Submodule k (MvPolynomial (Fin N) k) :=
      Submodule.map ren (homogeneousSubmodule S k d)
    have hV_le : V ≤ homogeneousSubmodule (Fin N) k d := by
      rintro _ ⟨g, hg, rfl⟩
      exact MvPolynomial.IsHomogeneous.rename_isHomogeneous hg
    have hV_disj : V ⊓ idealPiece p d = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨⟨g, _, rfl⟩, hmem_p, _⟩
      have hg0 : g = 0 := hS_disj g hmem_p
      simp [ren, hg0]
    have hsup_le : V ⊔ idealPiece p d ≤ homogeneousSubmodule (Fin N) k d :=
      sup_le hV_le hpiece_le
    have hV_fin : Module.Finite k V := by
      let incl : V →ₗ[k] homogeneousSubmodule (Fin N) k d := Submodule.inclusion hV_le
      exact Module.Finite.of_injective incl (Submodule.inclusion_injective hV_le)
    have hsum : Module.finrank k V + Module.finrank k (idealPiece p d) ≤
        Module.finrank k (homogeneousSubmodule (Fin N) k d) := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq V (idealPiece p d)
      rw [hV_disj, finrank_bot, add_zero] at h1
      rw [← h1]
      exact Submodule.finrank_mono hsup_le
    have hV_dim : Module.finrank k V = S.card.multichoose d := by
      let f_inj : homogeneousSubmodule S k d →ₗ[k] MvPolynomial (Fin N) k :=
        ren.comp (homogeneousSubmodule S k d).subtype
      have hinj : Function.Injective f_inj :=
        (MvPolynomial.rename_injective (Subtype.val : S → Fin N) Subtype.val_injective).comp
          (Submodule.injective_subtype _)
      have hrange : LinearMap.range f_inj = V := by
        ext x
        simp [f_inj, V]
      have hdim := (LinearEquiv.ofInjective f_inj hinj).finrank_eq
      rw [hrange] at hdim
      rw [← hdim, finrank_homogeneousSubmodule, Fintype.card_coe]
    have hhom_dim : Module.finrank k (homogeneousSubmodule (Fin N) k d) = N.multichoose d := by
      rw [finrank_homogeneousSubmodule, Fintype.card_fin]
    rw [hV_dim, hhom_dim] at hsum
    have hmono : (N - r).multichoose d ≤ S.card.multichoose d := multichoose_mono_left hNr_le
    omega

lemma irreducible_X1_sq_add_X2_sq :
    Irreducible ((X 1 : MvPolynomial (Fin 3) ℚ) ^ 2 + X 2 ^ 2) := by
  let g : MvPolynomial (Fin 3) ℚ := X 1 ^ 2 + X 2 ^ 2
  have hg_hom : g.IsHomogeneous 2 := by
    apply MvPolynomial.IsHomogeneous.add
    · simpa using (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 3)).pow 2
    · simpa using (MvPolynomial.isHomogeneous_X ℚ (2 : Fin 3)).pow 2
  have hg_ne : g ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (fun i : Fin 3 => if i = 1 then (1 : ℚ) else 0)) h0
    simp [g] at this
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨u, hu'⟩ := hu.exists_right_inv
    have := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (0 : ℚ))) hu'
    norm_num [g] at this
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => hg_ne (by simp [g, hab, h])
    have hb0 : b ≠ 0 := fun h => hg_ne (by simp [g, hab, h])
    let φ : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial ℚ :=
      MvPolynomial.aeval (fun i : Fin 3 => if i = 1 then Polynomial.X else if i = 2 then 1 else 0)
    have hφg : φ g = Polynomial.X ^ 2 + 1 := by
      simp [φ, g]
    have hφab : φ a * φ b = Polynomial.X ^ 2 + 1 := by
      rw [← map_mul, ← hab, hφg]
    have hdeg_g : g.totalDegree = 2 := by
      apply le_antisymm
      · exact hg_hom.totalDegree_le
      · have hmem : Finsupp.single (1 : Fin 3) 2 ∈ g.support := by
          rw [MvPolynomial.mem_support_iff]
          have hc : MvPolynomial.coeff (Finsupp.single (1 : Fin 3) 2) g = 1 := by
            have hne12 : Finsupp.single (2 : Fin 3) 2 ≠ Finsupp.single (1 : Fin 3) 2 := by
              intro h
              have := congrArg (fun f => f 1) h
              simp at this
            simp [g, MvPolynomial.coeff_X_pow, hne12]
          rw [hc]
          norm_num
        have := MvPolynomial.le_totalDegree hmem
        simpa [Finsupp.degree] using this
    have htot_le : ∀ c : MvPolynomial (Fin 3) ℚ, (φ c).natDegree ≤ c.totalDegree := by
      intro c
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      have hφc : φ c = ∑ m ∈ c.support, Polynomial.C (c.coeff m) *
          (Polynomial.X ^ (m 1) * (1 : Polynomial ℚ) ^ (m 2) * (0 : Polynomial ℚ) ^ (m 0)) := by
        conv_lhs => rw [c.as_sum, map_sum]
        apply Finset.sum_congr rfl
        intro m _
        dsimp only [φ]
        rw [MvPolynomial.aeval_monomial]
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
        simp only [Polynomial.algebraMap_eq, Fin.reduceEq, ↓reduceIte]
        ring
      rw [hφc, Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro m hm
      by_cases hm0 : m 0 = 0
      · simp only [hm0, pow_zero, one_pow, mul_one, Polynomial.coeff_C_mul_X_pow]
        have hm1 : m 1 < n := by
          have h1 : m.degree ≤ c.totalDegree := MvPolynomial.le_totalDegree hm
          have h2 : m 1 ≤ m.degree := by
            by_cases h : m 1 = 0
            · omega
            · rw [Finsupp.degree]
              exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h)
          omega
        simp [Nat.ne_of_gt hm1]
      · simp [zero_pow hm0]
    have htot_a_le : (φ a).natDegree ≤ a.totalDegree := htot_le a
    have htot_b_le : (φ b).natDegree ≤ b.totalDegree := htot_le b
    by_cases ha_deg : a.totalDegree = 0
    · left
      have haC : a = C (a.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha_deg
      have hne : a.coeff 0 ≠ 0 := by
        intro hc
        exact ha0 (by rw [haC, hc, map_zero])
      rw [haC]
      exact (IsUnit.mk0 _ hne).map C
    · by_cases hb_deg : b.totalDegree = 0
      · right
        have hbC : b = C (b.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb_deg
        have hne : b.coeff 0 ≠ 0 := by
          intro hc
          exact hb0 (by rw [hbC, hc, map_zero])
        rw [hbC]
        exact (IsUnit.mk0 _ hne).map C
      · exfalso
        have htot : a.totalDegree + b.totalDegree = 2 := by
          have h1 := MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0
          rw [← hab, hdeg_g] at h1
          exact h1.symm
        have ha1 : a.totalDegree = 1 := by omega
        have hb1 : b.totalDegree = 1 := by omega
        have hφa0 : φ a ≠ 0 := by
          intro h0
          have : (Polynomial.X : Polynomial ℚ) ^ 2 + 1 = 0 := by rw [← hφab, h0, zero_mul]
          have := congrArg (Polynomial.eval 0) this
          norm_num at this
        have hφb0 : φ b ≠ 0 := by
          intro h0
          have : (Polynomial.X : Polynomial ℚ) ^ 2 + 1 = 0 := by rw [← hφab, h0, mul_zero]
          have := congrArg (Polynomial.eval 0) this
          norm_num at this
        have hdeg_sum : (φ a).natDegree + (φ b).natDegree = 2 := by
          rw [← Polynomial.natDegree_mul hφa0 hφb0, hφab]
          compute_degree!
        have hφa1 : (φ a).natDegree = 1 := by omega
        have hcoeff1 : (φ a).coeff 1 ≠ 0 := by
          rw [← hφa1]
          exact Polynomial.leadingCoeff_ne_zero.mpr hφa0
        let r : ℚ := -((φ a).coeff 0) / ((φ a).coeff 1)
        have hroot : Polynomial.eval r (φ a) = 0 := by
          rw [Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hφa1.le)]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            r]
          field_simp [hcoeff1]
          ring
        have hroot2 : r ^ 2 + 1 = 0 := by
          have := congrArg (Polynomial.eval r) hφab
          simp only [Polynomial.eval_mul, hroot, zero_mul, Polynomial.eval_add, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_one] at this
          exact this.symm
        nlinarith [sq_nonneg r]

lemma part2 :
    ∃ (f : MvPolynomial (Fin 3) ℚ) (p q : Ideal (MvPolynomial (Fin 3) ℚ)),
      f.IsHomogeneous 3 ∧ f ≠ 0 ∧
      p ∈ (Ideal.span {f}).minimalPrimes ∧ q ∈ (Ideal.span {f}).minimalPrimes ∧
      Module.finrank ℚ (idealPiece p 1) ≠ Module.finrank ℚ (idealPiece q 1) := by
  let g₁ : MvPolynomial (Fin 3) ℚ := X 0
  let g₂ : MvPolynomial (Fin 3) ℚ := X 1 ^ 2 + X 2 ^ 2
  let f : MvPolynomial (Fin 3) ℚ := g₁ * g₂
  let p : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span {g₁}
  let q : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span {g₂}
  have hg₁_ne : g₁ ≠ 0 := MvPolynomial.X_ne_zero 0
  have hg₂_ne : g₂ ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (fun i : Fin 3 => if i = 1 then (1 : ℚ) else 0)) h0
    simp [g₂] at this
  have hf_hom : f.IsHomogeneous 3 := by
    have h1 : g₁.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℚ 0
    have h2 : g₂.IsHomogeneous 2 := by
      apply MvPolynomial.IsHomogeneous.add
      · simpa using (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 3)).pow 2
      · simpa using (MvPolynomial.isHomogeneous_X ℚ (2 : Fin 3)).pow 2
    simpa [f] using h1.mul h2
  have hf_ne : f ≠ 0 := mul_ne_zero hg₁_ne hg₂_ne
  have hp_prime : p.IsPrime := by
    let e := (MvPolynomial.finSuccEquiv ℚ 2).toRingEquiv
    have heX : e.symm Polynomial.X = g₁ := by
      apply e.injective
      simpa [e, g₁] using (MvPolynomial.finSuccEquiv_X_zero (R := ℚ) (n := 2)).symm
    have hX_prime : (Ideal.span {(Polynomial.X : Polynomial (MvPolynomial (Fin 2) ℚ))}).IsPrime := by
      rw [Ideal.span_singleton_prime Polynomial.X_ne_zero]
      exact Polynomial.prime_X
    have hp_eq : p = (Ideal.span {(Polynomial.X : Polynomial (MvPolynomial (Fin 2) ℚ))}).map
        e.symm.toRingHom := by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun x => Ideal.span {x}) heX.symm
    rw [hp_eq]
    exact Ideal.map_isPrime_of_equiv e.symm
  have hq_prime : q.IsPrime := by
    rw [Ideal.span_singleton_prime hg₂_ne]
    exact UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_X1_sq_add_X2_sq
  have hp_min : p ∈ (Ideal.span {f}).minimalPrimes := by
    refine ⟨⟨hp_prime, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mul_mem_right g₂ p (Ideal.subset_span rfl)))⟩, ?_⟩
    intro P ⟨hP_prime, hIfP⟩ hPp
    have hfP : g₁ * g₂ ∈ P := hIfP (Ideal.subset_span rfl)
    rcases hP_prime.mem_or_mem hfP with h1 | h2
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h1)
    · exfalso
      have hg₂p : g₂ ∈ p := hPp h2
      rw [Ideal.mem_span_singleton] at hg₂p
      obtain ⟨u, hu⟩ := hg₂p
      have := congrArg (MvPolynomial.eval (fun i : Fin 3 => if i = 1 then (1 : ℚ) else 0)) hu
      simp [g₁, g₂] at this
  have hq_min : q ∈ (Ideal.span {f}).minimalPrimes := by
    refine ⟨⟨hq_prime, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mul_mem_left q g₁ (Ideal.subset_span rfl)))⟩, ?_⟩
    intro P ⟨hP_prime, hIfP⟩ hPq
    have hfP : g₁ * g₂ ∈ P := hIfP (Ideal.subset_span rfl)
    rcases hP_prime.mem_or_mem hfP with h1 | h2
    · exfalso
      have hg₁q : g₁ ∈ q := hPq h1
      rw [Ideal.mem_span_singleton] at hg₁q
      obtain ⟨u, hu⟩ := hg₁q
      have := congrArg (MvPolynomial.eval (fun i : Fin 3 => if i = 0 then (1 : ℚ) else 0)) hu
      simp [g₁, g₂] at this
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2)
  have hdim_p : 0 < Module.finrank ℚ (idealPiece p 1) := by
    have hhom_fin : Module.Finite ℚ (homogeneousSubmodule (Fin 3) ℚ 1) :=
      Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 3) ℚ 1)
    have : Module.Finite ℚ (idealPiece p 1) := by
      let incl : idealPiece p 1 →ₗ[ℚ] homogeneousSubmodule (Fin 3) ℚ 1 :=
        Submodule.inclusion inf_le_right
      exact Module.Finite.of_injective incl (Submodule.inclusion_injective inf_le_right)
    have hmem : g₁ ∈ idealPiece p 1 :=
      ⟨Ideal.subset_span rfl, MvPolynomial.isHomogeneous_X ℚ 0⟩
    have hnt : Nontrivial (idealPiece p 1) := ⟨⟨⟨g₁, hmem⟩, 0, by simp [hg₁_ne]⟩⟩
    exact Module.finrank_pos
  have hq_bot : idealPiece q 1 = ⊥ := by
    rw [eq_bot_iff]
    intro h ⟨hq_mem, hhom⟩
    rw [Submodule.mem_bot]
    change h ∈ q at hq_mem
    rw [Ideal.mem_span_singleton] at hq_mem
    obtain ⟨u, hu⟩ := hq_mem
    ext m
    rw [MvPolynomial.coeff_zero]
    by_cases hdeg : m.degree = 1
    · have hex : ∃ i : Fin 3, m = Finsupp.single i 1 := by
        have hsum : m 0 + m 1 + m 2 = 1 := by
          have : m.degree = ∑ i : Fin 3, m i := by
            rw [Finsupp.degree_apply]
            exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)
          rw [Fin.sum_univ_three] at this
          omega
        by_cases h0 : m 0 = 1
        · refine ⟨0, ?_⟩
          ext j
          fin_cases j <;> simp <;> omega
        · by_cases h1 : m 1 = 1
          · refine ⟨1, ?_⟩
            ext j
            fin_cases j <;> simp <;> omega
          · refine ⟨2, ?_⟩
            ext j
            fin_cases j <;> simp <;> omega
      obtain ⟨i, rfl⟩ := hex
      let ψ : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial ℚ :=
        MvPolynomial.aeval (fun j : Fin 3 => if j = i then Polynomial.X else 0)
      have hψg₂ : Polynomial.X ^ 2 ∣ ψ g₂ := by
        fin_cases i
        · simp [ψ, g₂]
        · simp [ψ, g₂]
        · simp [ψ, g₂]
      have hψh_dvd : Polynomial.X ^ 2 ∣ ψ h := by
        rw [hu, map_mul]
        exact dvd_mul_of_dvd_left hψg₂ _
      have hcoeff0 : (ψ h).coeff 1 = 0 := by
        obtain ⟨v, hv⟩ := hψh_dvd
        rw [hv, Polynomial.coeff_X_pow_mul']
        simp
      have hψh_eq : ψ h = Polynomial.C (h.coeff (Finsupp.single i 1)) * Polynomial.X := by
        conv_lhs => rw [h.as_sum, map_sum]
        have hterm : ∀ d ∈ h.support,
            ψ (MvPolynomial.monomial d (h.coeff d)) =
              if d = Finsupp.single i 1 then Polynomial.C (h.coeff d) * Polynomial.X else 0 := by
          intro d hd
          have hd_deg : d.degree = 1 := by
            rw [Finsupp.degree_eq_weight_one]
            exact hhom (MvPolynomial.mem_support_iff.mp hd)
          have hsum : d 0 + d 1 + d 2 = 1 := by
            have : d.degree = ∑ j : Fin 3, d j := by
              rw [Finsupp.degree_apply]
              exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by simpa using hj)
            rw [Fin.sum_univ_three] at this
            omega
          dsimp only [ψ]
          rw [MvPolynomial.aeval_monomial]
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
          by_cases heq : d = Finsupp.single i 1
          · rw [if_pos heq]
            subst heq
            fin_cases i <;> simp [Polynomial.algebraMap_eq]
          · rw [if_neg heq]
            fin_cases i
            · have : d 0 = 0 := by
                by_contra h0
                apply heq
                ext j
                fin_cases j <;> simp <;> omega
              by_cases h1 : d 1 = 0
              · have h2 : d 2 = 1 := by omega
                simp [this, h1, h2]
              · simp [this, h1]
            · have : d 1 = 0 := by
                by_contra h1
                apply heq
                ext j
                fin_cases j <;> simp <;> omega
              by_cases h0 : d 0 = 0
              · have h2 : d 2 = 1 := by omega
                simp [this, h0, h2]
              · simp [this, h0]
            · have : d 2 = 0 := by
                by_contra h2
                apply heq
                ext j
                fin_cases j <;> simp <;> omega
              by_cases h0 : d 0 = 0
              · have h1 : d 1 = 1 := by omega
                simp [this, h0, h1]
              · simp [this, h0]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        split_ifs with hm_mem
        · rfl
        · have : h.coeff (Finsupp.single i 1) = 0 := by
            simpa [MvPolynomial.mem_support_iff] using hm_mem
          simp [this]
      rw [hψh_eq, Polynomial.coeff_C_mul_X] at hcoeff0
      exact hcoeff0
    · by_contra hne
      exact hdeg (by rw [Finsupp.degree_eq_weight_one]; exact hhom hne)
  refine ⟨f, p, q, hf_hom, hf_ne, hp_min, hq_min, ?_⟩
  rw [hq_bot, finrank_bot]
  exact hdim_p.ne'

end OMA.P_mo_373893

theorem OMA.solution : type_of% @OMA.S_mo_373893.main :=
  ⟨OMA.P_mo_373893.part1, OMA.P_mo_373893.part2⟩
